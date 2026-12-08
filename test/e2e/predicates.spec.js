// The algebra blocks and predicates.
//
// A predicate applied to a term -- P(x) -- is something the algebra blocks can read, as well as
// equations and inequalities: Z3 knows nothing of P, but it knows that P(x) and P(y) are the same
// statement when x = y.  So an algebra block substitutes equals for equals inside a
// predicate, which is what "P(x) and x=y give P(y)" needs.
//
// Two things keep this from doing the logic's work.  A negated predicate is a goal for the algneq
// block only, as a disequality is, since the others want it proved by contradiction.  And Z3 is
// classical, so it would read ¬¬P(x) as P(x); in a hypothesis that is double-negation elimination,
// which a block that isn't classical refuses.

const { test, expect } = require('@playwright/test');
const { Olorin } = require('../helpers/olorin');

// State a level, wire every hypothesis into one algebra block and that block into the conclusion,
// and report whether Olorin accepts the result.
async function algebraProves(olorin, rule, { parameters = '', variables = '', hypotheses = [], conclusion }) {
    await olorin.buildCustom({
        parameters,
        variables,
        hypotheses: hypotheses.join('\n'),
        conclusion,
    });
    const alg = await olorin.dragRule(rule, 500, 200);
    const nodes = await olorin.nodes();
    for (const n of nodes.filter((n) => n.rule === 'hypothesis')) {
        await olorin.connect({ vertex: n.id, sort: 'output' }, { vertex: alg, sort: 'input' });
    }
    await olorin.connect({ vertex: alg, sort: 'output' },
                         { vertex: nodes.find((n) => n.rule === 'conclusion').id, sort: 'input' });
    await olorin.waitForTypecheck();
    return olorin.isComplete();
}

// What the block complained about, whether or not it complained at all.
async function complaint(olorin) {
    return (await olorin.diagnostics()).map((d) => d.explanation).join(' ').replace(/\s+/g, ' ');
}

const PRED = 'A : Type\nP : A → Type';

test.describe('An algebra block substitutes equals into a predicate', () => {
    for (const rule of ['alg', 'algplus', 'algneq']) {
        test(`P(x) and x=y give P(y), with "${rule}"`, async ({ page }) => {
            const olorin = new Olorin(page);
            await olorin.open();
            expect(await algebraProves(olorin, rule, {
                parameters: PRED,
                variables: 'x ∈ A\ny ∈ A',
                hypotheses: ['P(x)', 'x=y'],
                conclusion: 'P(y)',
            })).toBe(true);
        });
    }

    test('and only that: P(x) alone does not give P(y)', async ({ page }) => {
        const olorin = new Olorin(page);
        await olorin.open();
        expect(await algebraProves(olorin, 'alg', {
            parameters: PRED,
            variables: 'x ∈ A\ny ∈ A',
            hypotheses: ['P(x)'],
            conclusion: 'P(y)',
        })).toBe(false);
        expect(await complaint(olorin)).toContain("I couldn't prove this from the inputs");
    });

    test('through a function applied inside it', async ({ page }) => {
        const olorin = new Olorin(page);
        await olorin.open();
        expect(await algebraProves(olorin, 'alg', {
            parameters: `${PRED}\nf : A → A`,
            variables: 'x ∈ A\ny ∈ A',
            hypotheses: ['P(f(x))', 'x=y'],
            conclusion: 'P(f(y))',
        })).toBe(true);
    });

    test('where the equation takes algebra to see', async ({ page }) => {
        const olorin = new Olorin(page);
        await olorin.open();
        expect(await algebraProves(olorin, 'alg', {
            parameters: 'P : ℝ → Type',
            variables: 'x ∈ ℝ\ny ∈ ℝ',
            hypotheses: ['P(x+1)', '2·y=2·x+2'],
            conclusion: 'P(y)',
        })).toBe(true);
    });

    test('and finds a contradiction between a predicate and its negation', async ({ page }) => {
        const olorin = new Olorin(page);
        await olorin.open();
        expect(await algebraProves(olorin, 'alg', {
            parameters: PRED,
            variables: 'x ∈ A\ny ∈ A',
            hypotheses: ['¬P(x)', 'P(y)', 'x=y'],
            conclusion: '⊥',
        })).toBe(true);
    });

    test('and alg+ does the same with conjunctions', async ({ page }) => {
        const olorin = new Olorin(page);
        await olorin.open();
        expect(await algebraProves(olorin, 'algplus', {
            parameters: `${PRED}\nQ : A → Type`,
            variables: 'x ∈ A\ny ∈ A',
            hypotheses: ['P(x)∧Q(x)', 'x=y'],
            conclusion: 'Q(y)∧P(y)',
        })).toBe(true);
    });
});

test.describe('A negated predicate as a goal', () => {
    for (const rule of ['alg', 'algplus']) {
        test(`is not proved by "${rule}"`, async ({ page }) => {
            const olorin = new Olorin(page);
            await olorin.open();
            expect(await algebraProves(olorin, rule, {
                parameters: PRED,
                variables: 'x ∈ A\ny ∈ A',
                hypotheses: ['¬P(x)', 'x=y'],
                conclusion: '¬P(y)',
            })).toBe(false);
            expect(await complaint(olorin)).toContain("I won't prove the negation");
        });
    }

    test('is proved by "algneq"', async ({ page }) => {
        const olorin = new Olorin(page);
        await olorin.open();
        expect(await algebraProves(olorin, 'algneq', {
            parameters: PRED,
            variables: 'x ∈ A\ny ∈ A',
            hypotheses: ['¬P(x)', 'x=y'],
            conclusion: '¬P(y)',
        })).toBe(true);
    });

    // The excluded middle for a predicate, which alg+ would prove if it took ¬P(x) as a disjunct.
    test('is not proved by "algplus" as a side of a disjunction', async ({ page }) => {
        const olorin = new Olorin(page);
        await olorin.open();
        expect(await algebraProves(olorin, 'algplus', {
            parameters: PRED,
            variables: 'x ∈ A',
            hypotheses: [],
            conclusion: 'P(x)∨¬P(x)',
        })).toBe(false);
        expect(await complaint(olorin)).toContain("I won't prove the negation");
    });
});

test.describe('A double negation around a predicate', () => {
    for (const rule of ['alg', 'algplus', 'algneq']) {
        test(`is not taken off a hypothesis by "${rule}"`, async ({ page }) => {
            const olorin = new Olorin(page);
            await olorin.open();
            expect(await algebraProves(olorin, rule, {
                parameters: PRED,
                variables: 'x ∈ A',
                hypotheses: ['¬¬P(x)'],
                conclusion: 'P(x)',
            })).toBe(false);
            expect(await complaint(olorin)).toContain("won't take the double negation (¬¬) off");
        });
    }

    // ¬¬¬P is ¬P constructively, so an odd number of negations is no trouble.
    test('is no trouble under a third negation', async ({ page }) => {
        const olorin = new Olorin(page);
        await olorin.open();
        expect(await algebraProves(olorin, 'algneq', {
            parameters: PRED,
            variables: 'x ∈ A\ny ∈ A',
            hypotheses: ['¬¬¬P(x)', 'x=y'],
            conclusion: '¬P(y)',
        })).toBe(true);
    });

    // Proving ¬¬P by proving P is constructive, so a goal may have one.
    test('is no trouble in a goal', async ({ page }) => {
        const olorin = new Olorin(page);
        await olorin.open();
        expect(await algebraProves(olorin, 'alg', {
            parameters: PRED,
            variables: 'x ∈ A\ny ∈ A',
            hypotheses: ['P(x)', 'x=y'],
            conclusion: '¬¬P(y)',
        })).toBe(true);
    });
});
