// The game's levels, as worlds -> stages -> levels.
//
// A world is { name, previous, stages }: its title in the chooser, the worlds it follows, and the
// stages it holds.
//
//   previous: [ "name", ...]
//                       Which worlds this one follows, by name.  All three of the rules that open a
//                       world ask about every world named, and about the whole relation: this world
//                       opens at a difficulty once enough of every world it follows is complete
//                       at that difficulty, enough of every world THEY follow one difficulty
//                       higher, and enough of every world that follows THIS one one difficulty
//                       lower (how much is enough is set in unlock-rules.js).  Every world must have this list, even the first, whose is
//                       [] (it follows nothing); a name that isn't a world's is an error.
//
// It may also carry:
//
//   courses: [ "name", ...]
//                       This world belongs to those courses, and is shown only to their students:
//                       a player sees it when the code they hold (see COURSE_CODES) is for one of
//                       those courses, and otherwise doesn't see it at all -- it isn't in the
//                       chooser, and it may as well not be in this file.  A world without this
//                       property belongs to the game rather than to any course, and everyone has
//                       it.  The unlock rules never reach across that line: a course's worlds gate
//                       none of the game's own, and the game's own gate none of a course's, so a
//                       course starts at the first level of its own first world.  Its worlds do
//                       gate each other, as any worlds of the same kind do.  Its higher
//                       difficulties are earned by its own work rather than by the worlds behind
//                       it, which it hasn't got: a world of a course opens at a difficulty once
//                       enough of it is complete at the one below, and a level of it once that level has
//                       been solved at the one below.
//
// A stage is { name, rules, levels }: its label in the chooser, the palette rules its levels may
// use, and the levels themselves.  It may also carry:
//
//   previous: [ "name", ...]
//                       Which stages of this world this stage's "previous stage" unlock requirement
//                       asks about, by name, instead of the default (just the stage before it, and
//                       none for the first stage).  Enough of each stage named must be complete
//                       at a difficulty before this stage's levels unlock at it.  Name a stage further
//                       back when this one continues it rather than its immediate neighbour (two
//                       independent tracks side by side), name several to require them all, or use
//                       [] for no stage prerequisite at all.  Only this world's stages are looked
//                       at; a name that isn't exactly one of theirs is an error.
//
//   bonus: true         Extra credit: this stage's levels are left out of its world's totals, so
//                       the fractions that open worlds and difficulties (of the previous world, of
//                       the next one, ...) are of the non-bonus levels only.  But a bonus level
//                       solved counts towards them all the same, in place of a level that isn't:
//                       it is never needed to open anything, but can help to.  Its own stage
//                       still counts normally, so the stage rules (a stage needing its
//                       predecessors, a level needing the ones before it) treat it like any other.
//
// A level is { parameters, variables, hypotheses, conclusion }: the statement it asks you to prove.
// Among the optional fields it may carry:
//
//   extrarules: [ "id", ...]
//                       Palette rules this level offers on top of the ones its stage lists, for a
//                       level that needs a box the rest of its stage doesn't.  The stage's own
//                       rules always remain available, unless the level also lists them in
//                       `withoutrules`.
//
//   withoutrules: [ "id", ...]
//                       The opposite: palette rules this level withholds, even though its stage
//                       lists them, for a level that should be proved without a box the rest of
//                       its stage offers.
//
//   maxrules: N         A budget: at most N blocks may be used, not counting the variable,
//                       hypothesis and conclusion blocks the level starts with.  The running count
//                       stands at the top of the level, and turns red as soon as it goes over; a
//                       proof that is correct but over budget doesn't count as complete, so the
//                       player has to find a shorter one.
//
// The codes that let a student into a course's worlds, and which course each one is for.  A code
// goes in the URL as "?code=...", so a course hands out one link, and is then remembered until
// another code replaces it; anything else in that parameter, or none ever given, is a player who
// simply sees the game without the course worlds in it.
//
// Beyond opening its own worlds, a course changes how the rest of the game unlocks for its
// students, who come to it for a term's work rather than to play through: every world outside any
// course is theirs at novice from the start, and a world no longer waits on a difficulty *above*
// the one being opened anywhere behind it (rule 3, in main.js's worldGatesPass).
export const COURSE_CODES = {
    "math360fall2026": "analysis",
};

export const LEVELS = [
    { name: "Conjunction world",
      previous: [],
      stages: [
          { name: "",
            rules: [],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P" } ],
                    conclusion: { ty: "P" },
                    trivial: true,
                    autoComplete: true,
                    hint: "wiresHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P" }, { ty: "Q" } ],
                    conclusion: { ty: "Q" },
                    trivial: true,
                    autoComplete: true,
                    hint: "muxHint",
                },
            ],
          },
          { name: "∧",
            rules: [ "andI", "andE" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P" }, { ty: "Q" } ],
                    conclusion: { ty: "P∧Q" },
                    trivial: true,
                    autoComplete: true,
                    hint: "introHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P" } ],
                    conclusion: { ty: "P∧P" },
                    trivial: true,
                    autoComplete: true,
                    hint: "contractionHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧Q" } ],
                    conclusion: { ty: "P" },
                    trivial: true,
                    autoComplete: true,
                    hint: "elimHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧Q" } ],
                    conclusion: { ty: "Q" },
                    trivial: true,
                    autoComplete: true,
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧Q" } ],
                    conclusion: { ty: "Q∧P" },
                    hint: "multiHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P∧Q)∧R" } ],
                    conclusion: { ty: "P∧R" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P∧Q)∧R" } ],
                    conclusion: { ty: "P∧(Q∧R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧(Q∧R)" } ],
                    conclusion: { ty: "(P∧Q)∧R" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" }, { name: "S", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P∧Q)∧(R∧S)" } ],
                    conclusion: { ty: "R∧(S∧Q)" },
                },
            ]
          },
          { name: "=<",
            rules: [ "alg" ],
            levels: [
                {
                    parameters: [ { name: "x", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "x=x" },
                    trivial: true,
                    autoComplete: true,
                    hint: "algebraHint",
                },
                {
                    parameters: [ { name: "x", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(x+1)²=x²+2·x+1" },
                    trivial: true,
                    autoComplete: true,
                    hint: "multiplicationHint",
                    saveable: {
                        parameters: [ { name: "x", ty: "ℤ" } ],
                        variables: [ ],
                        hypotheses: [ ],
                        conclusion: { ty: "(x+1)²=x²+2*x+1" },
                    }
                },
                {
                    parameters: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "x=y"} ],
                    conclusion: { ty: "y=x" },
                    trivial: true,
                    autoComplete: true,
                    hint: "algebra2Hint",
                },
                {
                    parameters: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" }, { name: "z", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "x=y"}, { ty: "y=z"} ],
                    conclusion: { ty: "x=z" },
                    trivial: true,
                    autoComplete: true,
                    hint: "algebra3Hint",
                },
                {
                    parameters: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "d", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "a=b²+2·d" }, { ty: "c=d²−2·b" } ],
                    conclusion: { ty: "a·b+c·d=b³+d³" },
                    trivial: true,
                    autoComplete: true,
                    hint: "algebra4Hint",
                    saveable: {
                        parameters: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "d", ty: "ℤ" } ],
                        variables: [ ],
                        hypotheses: [ { ty: "a=b²+2*d" }, { ty: "c=d²−2*b" } ],
                        conclusion: { ty: "a*b+c*d=b³+d³" },
                    }
                },
                {
                    parameters: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "x≠0" }, { ty: "x·y=0" } ],
                    conclusion: { ty: "y=0" },
                    trivial: true,
                    autoComplete: true,
                    hint: "divisionHint",
                },
                {
                    parameters: [ { name: "x", ty: "ℝ" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "x<x+1" },
                    trivial: true,
                    autoComplete: true,
                    hint: "inequalityHint",
                },
                {
                    parameters: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "x≤y+1" } ],
                    conclusion: { ty: "x−1≤y" },
                    trivial: true,
                    autoComplete: true,
                },
            ],
          },
          { name: "∧=<",
            rules: [ "andI", "andE", "alg", "asc" ],
            levels: [
                {
                    parameters: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(x+y+2=x−y−2)∧(x+1=y+4)" } ],
                    conclusion: { ty: "(x=1)∧(y=−2)" },
                    hint: "labelHint",
                    saveable: {
                        parameters: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                        variables: [ ],
                        hypotheses: [ { ty: "(x+y+2=x−y−2)∧(x+1+y=y+2)" } ],
                        conclusion: { ty: "(x=1)∧(y=−2)" },
                    },
                },
                {
                    parameters: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(x=3·y)∧(1−x=4·y)" } ],
                    conclusion: { ty: "(x=3/7)∧(y=1/7)" },
                    saveable: {
                        parameters: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                        variables: [ ],
                        hypotheses: [ { ty: "(x=3*y)∧(1−x=4*y)" } ],
                        conclusion: { ty: "(x=3/7)∧(y=1/7)" },
                    }
                },
                {
                    parameters: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(x−y=3·x²)∧(y=x−x²)" } ],
                    conclusion: { ty: "(x=0)∧(y=0)" },
                    saveable: {
                        parameters: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                        variables: [ ],
                        hypotheses: [ { ty: "(x−y=3*x²)∧(y=x−x²)" } ],
                        conclusion: { ty: "(x=0)∧(y=0)" },
                    }
                },
                {
                    parameters: [ { name: "a", ty: "ℝ" }, { name: "b", ty: "ℝ" }, { name: "c", ty: "ℝ" }, { name: "d", ty: "ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "((a<b)∧(b<c))∧(c<d)" } ],
                    conclusion: { ty: "(a<c)∧(b<d)" },
                },
            ]
          },
      ],
    },
    { name: "Implication world",
      previous: ["Conjunction world"],
      stages: [
          { name: "⇒",
            rules: [ "impE", "impI" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" }, { ty: "P" } ],
                    conclusion: { ty: "Q" },
                    trivial: true,
                    autoComplete: true,
                    hint: "impHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "P⇒P" },
                    trivial: true,
                    hint: "impBracketHint",
                },
                // { // This one is too easy/redundant
                //                 parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                //                 variables: [ ],
                //                 hypotheses: [ { ty: "Q" } ],
                //                 conclusion: { ty: "P⇒Q" },
                // },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "P⇒(Q⇒P)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" }, { ty: "Q⇒R" } ],
                    conclusion: { ty: "P⇒R" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒(P⇒Q)" } ],
                    conclusion: { ty: "P⇒Q" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" }, { name: "S", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" }, { ty: "P⇒R" }, { ty: "Q⇒S" }, { ty: "R⇒S" }, ],
                    conclusion: { ty: "P⇒S" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒(Q⇒R)" }, ],
                    conclusion: { ty: "Q⇒(P⇒R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" }, ],
                    conclusion: { ty: "(Q⇒R)⇒(P⇒R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" }, ],
                    conclusion: { ty: "(R⇒P)⇒(R⇒Q)" },
                },
            ]
          },
          { name: "∧⇒",
            rules: [ "andE", "andI", "impE", "impI" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒R" }, { ty: "Q⇒R" } ],
                    conclusion: { ty: "(P∧Q)⇒R" },
                    hint: "headHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P⇒Q)∧(P⇒R)" }, ],
                    conclusion: { ty: "P⇒(Q∧R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒(Q∧R)" }, ],
                    conclusion: { ty: "(P⇒Q)∧(P⇒R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒(Q⇒R)" }, ],
                    conclusion: { ty: "(P∧Q)⇒R" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P∧Q)⇒R" }, ],
                    conclusion: { ty: "P⇒(Q⇒R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" }, { name: "S", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" }, { ty: "R⇒S" }, ],
                    conclusion: { ty: "(P∧R)⇒(Q∧S)" },
                },
            ],
          },
      ]
    },
    { name: "Disjunction world",
      previous: ["Conjunction world"],
      stages: [
          { name: "∨",
            rules: [ "orE", "orI1", "orI2" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P" } ],
                    conclusion: { ty: "P∨Q" },
                    trivial: true,
                    autoComplete: true,
                    hint: "orHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "Q" } ],
                    conclusion: { ty: "P∨Q" },
                    trivial: true,
                    autoComplete: true,
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P" } ],
                    conclusion: { ty: "P∨P" },
                    trivial: true,
                    autoComplete: true,
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∨P" } ],
                    conclusion: { ty: "P" },
                    hint: "casesHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∨Q" } ],
                    conclusion: { ty: "Q∨P" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P∨Q)∨R" } ],
                    conclusion: { ty: "P∨(Q∨R)" },
                    hint: "casesGoalHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∨(Q∨R)" } ],
                    conclusion: { ty: "(P∨Q)∨R" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" }, { name: "S", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "R∨(S∨Q)" } ],
                    conclusion: { ty: "(P∨Q)∨(R∨S)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∨P" } ],
                    conclusion: { ty: "P∨Q" },
                },
            ]
          },
          { name: "∧∨",
            rules: [ "andE", "andI", "orE", "orI1", "orI2" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧Q" } ],
                    conclusion: { ty: "P∨Q" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∨(Q∧P)" } ],
                    conclusion: { ty: "P" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧(Q∨R)" } ],
                    conclusion: { ty: "(P∧Q)∨R" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧(Q∨R)" } ],
                    conclusion: { ty: "(P∧Q)∨(P∧R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P∧Q)∨(P∧R)" } ],
                    conclusion: { ty: "P∧(Q∨R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∨(Q∧R)" } ],
                    conclusion: { ty: "(P∨Q)∧(P∨R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P∨Q)∧(P∨R)" } ],
                    conclusion: { ty: "P∨(Q∧R)" },
                },
            ]
          },
          { name: "∨=≠",
            rules: [ "orI1", "orI2", "orE", "algneq", "asc", "deceq", "expr" ],
            levels: [
                {
                    parameters: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(x=y+1)∨(2·x=3−y)" } ],
                    conclusion: { ty: "2·x²−x·y−y²=5·x−2·y−3" },
                    trivial: true,
                    saveable: {
                        parameters: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                        variables: [ ],
                        hypotheses: [ { ty: "(x=y+1)∨(2*x=3−y)" } ],
                        conclusion: { ty: "2*x²−x*y−y²=5*x−2*y−3" },
                    }
                },
                {
                    parameters: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(x+y=1)∨(x−y=1)" } ],
                    conclusion: { ty: "x²+1=y²+2·x" },
                    trivial: true,
                    hint: "paperAlgebraHint",
                    saveable: {
                        parameters: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                        variables: [ ],
                        hypotheses: [ { ty: "(x+y=1)∨(x−y=1)" } ],
                        conclusion: { ty: "x²+1=y²+2*x" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "(x−y=0)∨(y≠x)" },
                    hint: "deceqHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" }, { name: "z", ty: "ℤ" } ],
                    hypotheses: [ { ty: "x·z+y=x+y·z" } ],
                    conclusion: { ty: "(x=y)∨(z=1)" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "(y=x³)∨(x≠y^(1/3))" },
                    hint: "exprHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℤ" } ],
                    hypotheses: [ { ty: "x²=x" } ],
                    conclusion: { ty: "(x=0)∨(x=1)" },
                    hint: "expr2Hint",
                },
                { // This level can actually be proven by "algebra" alone, but let's not tell anyone.
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℤ" } ],
                    hypotheses: [ { ty: "x²=0" } ],
                    conclusion: { ty: "x=0" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a·b=0" } ],
                    conclusion: { ty: "(a=0)∨(b=0)" },
                },
            ],
          },
          { name: "∨=",
            rules: [ "orI1", "orI2", "orE", "algneq", "asc", "integral", "expr" ],
            levels: [
                { // We use different variable names for this one so that Olorin can tell it's different from the previous one.
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                    hypotheses: [ { ty: "x·y=0" } ],
                    conclusion: { ty: "(x=0)∨(y=0)" },
                    trivial: true,
                    autoComplete: true,
                    hint: "integralHint",
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                        hypotheses: [ { ty: "x*y=0" } ],
                        conclusion: { ty: "(x=0)∨(y=0)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" } ],
                    hypotheses: [ { ty: "x²=9" } ],
                    conclusion: { ty: "(x=3)∨(x=−3)" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" } ],
                    hypotheses: [ { ty: "x³−2·x²−x+2=0" } ],
                    conclusion: { ty: "((x=1)∨(x=−1))∨(x=2)" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℤ" } ],
                    hypotheses: [ { ty: "(x²−x−2=0)∨(x²−1=0)" } ],
                    conclusion: { ty: "(x=2)∨((x=1)∨(x=−1))" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "x", ty: "ℤ" } ],
                        hypotheses: [ { ty: "(x²−x−2=0)∨(x²−1=0)" } ],
                        conclusion: { ty: "(x=2)∨((x=1)∨(x=∸1))" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℤ" } ],
                    hypotheses: [ { ty: "(x²−2·x−3=0)∨(x²+3·x+2=0)" } ],
                    conclusion: { ty: "(x=3)∨((x=−1)∨(x=−2))" },
                    saveable: [
                        {
                            parameters: [ ],
                            variables: [ { name: "x", ty: "ℤ" } ],
                            hypotheses: [ { ty: "(x²−2*x−3=0)∨(x²+3*x+2=0)" } ],
                            conclusion: { ty: "(x=3)∨((x=∸1)∨(x=∸2))" },
                        },
                        {
                            parameters: [ ],
                            variables: [ { name: "x", ty: "ℤ" } ],
                            hypotheses: [ { ty: "(x²−2*x−3=0)∨(x²+3*x+2=0)" } ],
                            conclusion: { ty: "(x=3)∨((x=−1)∨(x=−2))" },
                        },
                    ]
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ { name: "x", ty: "ℝ" } ],
                    hypotheses: [ { ty: "(x=0)∨P" }, { ty: "x=1" } ],
                    conclusion: { ty: "P" },
                    hint: "contradictoryAlgebraHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ { name: "x", ty: "ℝ" } ],
                    hypotheses: [ { ty: "x²=5" }, { ty: "(x≠√5)∨P" }, { ty: "(x≠−√5)∨P" } ],
                    conclusion: { ty: "P" },
                },
            ],
          },
          { name: "∨<",
            rules: [ "orI1", "orI2", "orE", "expr", "algneq", "asc", "tord" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "(x≤y)∨(x>y)" },
                    hint: "totalOrderHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "(x<y)∨((x=y)∨(x>y))" },
                    hint: "leHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "∣3·x−2∣>x−1" },
                    hint: "absHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "∣x∣·∣y∣=∣x·y∣" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "∣x+y∣≤∣x∣+∣y∣" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "∣x−y∣≥∣x∣−∣y∣" },
                },
            ],
          },
      ]
    },
    { name: "Advanced proposition world",
      previous: ["Disjunction world", "Implication world"],
      stages: [
          { name: "∧∨⇒₁",
            rules: [ "andE", "andI", "impE", "impI", "orE", "orI1", "orI2" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P⇒R)∧(Q⇒R)" } ],
                    conclusion: { ty: "(P∨Q)⇒R" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P∨Q)⇒R" } ],
                    conclusion: { ty: "(P⇒R)∧(Q⇒R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P⇒R)∨(Q⇒R)" } ],
                    conclusion: { ty: "(P∧Q)⇒R" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P⇒Q)∨(P⇒R)" } ],
                    conclusion: { ty: "P⇒(Q∨R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" }, { name: "S", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" }, { ty: "R⇒S" } ],
                    conclusion: { ty: "(P∨R)⇒(Q∨S)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" }, { ty: "P⇒(Q⇒R)" }, ],
                    conclusion: { ty: "P⇒R" },
                },
            ],
          },
          { name: "∧∨⇒₂",
            rules: [ "andE", "andI", "impE", "impI", "orE", "orI1", "orI2", "asc" ],
            bonus: true,
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒(P⇒Q)" }, { ty: "(P⇒Q)⇒P" } ],
                    conclusion: { ty: "Q" },
                    hint: "multiUseHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" }, ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P⇒Q)⇒R" }, { ty: "(Q⇒R)⇒P" }, { ty: "(R⇒P)⇒Q" } ],
                    conclusion: { ty: "P∧(Q∧R)" },
                    blocks: 10,
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" }, { name: "S", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒(Q∧R)" }, { ty: "(P∧Q)⇒S" }, { ty: "(P⇒S)⇒(Q⇒P)" }  ],
                    conclusion: { ty: "Q⇒(R∧S)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "((P∨(P⇒Q))⇒Q)⇒Q" },
                },
            ]
          },
      ],
    },
    { name: "Equivalence world",
      previous: ["Disjunction world", "Implication world"],
      stages: [
          { name: "⇔∧",
            rules: [ "andE", "andI", "iffI", "iffE1", "iffE2" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "P⇔P" },
                    hint: "iffHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "P⇔(P∧P)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇔Q" } ],
                    conclusion: { ty: "Q⇔P" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇔Q" }, { ty: "Q⇔R" } ],
                    conclusion: { ty: "P⇔R" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(P∧Q)⇔(Q∧P)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇔Q" } ],
                    conclusion: { ty: "(P∧R)⇔(Q∧R)" },
                },
            ]
          },
          { name: "⇔∨⇒",
            rules: [ "impE", "impI", "orE", "orI1", "orI2", "iffI", "iffE1", "iffE2" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "P⇔(P∨P)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(P∨Q)⇔(Q∨P)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇔Q" } ],
                    conclusion: { ty: "(P∨R)⇔(Q∨R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇔Q" } ],
                    conclusion: { ty: "(P⇒R)⇔(Q⇒R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇔Q" } ],
                    conclusion: { ty: "(R⇒P)⇔(R⇒Q)" },
                },
            ]
          },
          { name: "⊤⇔∧∨⇒",
            rules: [ "topI", "andI", "andE", "orI1", "orI2", "orE", "impI", "impE", "iffI", "iffE1", "iffE2" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "⊤" },
                    trivial: true,
                    autoComplete: true,
                    hint: "topHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(P⇒P)⇔⊤" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(⊤∧P)⇔P" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(⊤∨P)⇔⊤" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(⊤⇒P)⇔P" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(P⇒⊤)⇔⊤" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(⊤⇔P)⇔P" },
                },
            ]
          },
          { name: "⊥⊤⇔∧∨",
            rules: [ "andI", "andE", "orI1", "orI2", "orE", "botE", "iffI", "iffE1", "iffE2", "topI" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "⊥" } ],
                    conclusion: { ty: "P" },
                    trivial: true,
                    autoComplete: true,
                    hint: "botHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(⊥∧P)⇔⊥" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(⊥∨P)⇔P" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(⊥⇒P)⇔⊤" },
                    extrarules: [ "impI", "impE" ],
                },
            ],
          },
      ]
    },
    { name: "Existential world",
      previous: ["Advanced proposition world"],
      stages: [
          { name: "∃⇒⊤⊥",
            rules: [ "impI", "impE", "exE", "exI", "topI", "botE" ],
            levels: [
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" } ],
                    variables: [ { name: "a", ty: "A" } ],
                    hypotheses: [ { ty: "P(a)" } ],
                    conclusion: { ty: "∃x∈A,P(x)" },
                    trivial: true,
                    autoComplete: true,
                    hint: "exHint",
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" } ],
                    variables: [ { name: "a", ty: "A" } ],
                    hypotheses: [ { ty: "P" } ],
                    conclusion: { ty: "∃x∈A,P" },
                    trivial: true,
                    autoComplete: true,
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,P" } ],
                    conclusion: { ty: "P" },
                    trivial: true,
                    autoComplete: true,
                    hint: "exElimHint",
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "P", ty: "A×B→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,∃y∈B,P(x,y)" } ],
                    conclusion: { ty: "∃y∈B,∃x∈A,P(x,y)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,(P⇒Q(x))" }, { ty: "P" } ],
                    conclusion: { ty: "∃x∈A,Q(x)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ { name: "a", ty: "A" } ],
                    hypotheses: [ { ty: "(∃x∈A,P(x))⇒Q" } ],
                    conclusion: { ty: "P(a)⇒Q" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,P(x)" } ],
                    conclusion: { ty: "∃x∈A,⊤" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,⊥" } ],
                    conclusion: { ty: "P" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A×A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,P(x,x)" } ],
                    conclusion: { ty: "∃x∈A,∃y∈A,P(x,y)" },
                },
            ]
          },
          { name: "∃∧∨",
            rules: [ "andI", "andE", "orE", "orI1", "orI2", "exE", "exI" ],
            levels: [
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,(P∧Q(x))" } ],
                    conclusion: { ty: "P∧(∃x∈A,Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧(∃x∈A,Q(x))" } ],
                    conclusion: { ty: "∃x∈A,(P∧Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,(P(x)∧Q(x))" } ],
                    conclusion: { ty: "(∃x∈A,P(x))∧(∃x∈A,Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,(P∨Q(x))" } ],
                    conclusion: { ty: "P∨(∃x∈A,Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,(P(x)∨Q(x))" } ],
                    conclusion: { ty: "(∃x∈A,P(x))∨(∃x∈A,Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "(∃x∈A,P(x))∨(∃x∈A,Q(x))" } ],
                    conclusion: { ty: "∃x∈A,(P(x)∨Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ { name: "a", ty: "A" } ],
                    hypotheses: [ { ty: "P∨(∃x∈A,Q(x))" } ],
                    conclusion: { ty: "∃x∈A,(P∨Q(x))" },
                },
            ]
          },
          { name: "∣∃=",
            rules: [ "exE", "exI", "expr", "alg", "asc" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "n", ty: "ℤ" } ],
                    hypotheses: [ { ty: "2 ∣ n" } ],
                    conclusion: { ty: "2 ∣ n²" },
                    hint: "dividesHint",
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "n", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,(n=2*k)" } ],
                        conclusion: { ty: "∃k∈ℤ,(n²=2*k)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ∣ b" } ],
                    conclusion: { ty: "a ∣ 2·b" },
                    saveable: [
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                            hypotheses: [ { ty: "∃k∈ℤ,(b=k*a)" } ],
                            conclusion: { ty: "∃k∈ℤ,(2*b=k*a)" },
                        },
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                            hypotheses: [ { ty: "a ∣ b" } ],
                            conclusion: { ty: "a ∣ 2*b" },
                        },
                    ]
                },
                {
                    parameters: [ ],
                    variables: [ { name: "b", ty: "ℤ" } ],
                    hypotheses: [  ],
                    conclusion: { ty: "1 ∣ b" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "b", ty: "ℤ" } ],
                        hypotheses: [  ],
                        conclusion: { ty: "∃k∈ℤ,(b=k*1)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "a ∣ 0" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "b", ty: "ℤ" } ],
                    hypotheses: [ { ty: "0 ∣ b" } ],
                    conclusion: { ty: "b=0" },
                },
                // {
                //     parameters: [ ],
                //     variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                //     hypotheses: [ { ty: "a ∣ b" } ],
                //     conclusion: { ty: "a ∣ b+a" },
                //     saveable: {
                //         parameters: [ ],
                //         variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                //         hypotheses: [ { ty: "∃k∈ℤ,(b=k*a)" } ],
                //         conclusion: { ty: "∃k∈ℤ,(b+a=k*a)" },
                //     }
                // },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ∣ b" } ],
                    conclusion: { ty: "a² ∣ b²" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,(b=k*a)" } ],
                        conclusion: { ty: "∃k∈ℤ,(b²=k*a²)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ∣ b" } ],
                    conclusion: { ty: "a·c ∣ b·c" },
                    saveable: [
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                            hypotheses: [ { ty: "∃k∈ℤ,(b=k*a)" } ],
                            conclusion: { ty: "∃k∈ℤ,(b*c=k*a*c)" },
                        },
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                            hypotheses: [ { ty: "a ∣ b" } ],
                            conclusion: { ty: "a*c ∣ b*c" },
                        },
                    ]
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ∣ b" } ],
                    conclusion: { ty: "a ∣ b·c" },
                    saveable: [
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                            hypotheses: [ { ty: "∃k∈ℤ,(b=k*a)" } ],
                            conclusion: { ty: "∃k∈ℤ,(b*c=k*a)" },
                        },
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                            hypotheses: [ { ty: "a ∣ b" } ],
                            conclusion: { ty: "a ∣ b*c" },
                        },
                    ]
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ∣ b" }, { ty: "a ∣ c" } ],
                    conclusion: { ty: "a ∣ b+c" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,(b=k*a)" }, { ty: "∃k∈ℤ,(c=k*a)" } ],
                        conclusion: { ty: "∃k∈ℤ,(b+c=k*a)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ∣ b" }, { ty: "b ∣ c" } ],
                    conclusion: { ty: "a ∣ c" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,(b=k*a)" }, { ty: "∃k∈ℤ,(c=k*b)" } ],
                        conclusion: { ty: "∃k∈ℤ,(c=k*a)" },
                    }
                },
            ],
          },
          { name: "≡∃=",
            rules: [ "exE", "exI", "expr", "alg", "asc" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                    hypotheses: [  ],
                    conclusion: { ty: "a ≡ a (mod n)" },
                    hint: "modHint",
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                        hypotheses: [  ],
                        conclusion: { ty: "∃k∈ℤ,(a−a=k*n)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ≡ b (mod n)" } ],
                    conclusion: { ty: "b ≡ a (mod n)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,(a−b=k*n)" } ],
                        conclusion: { ty: "∃k∈ℤ,(b−a=k*n)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ≡ b (mod n)" } ],
                    conclusion: { ty: "a ≡ b (mod (−n))" },
                    saveable: [
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                            hypotheses: [ { ty: "∃k∈ℤ,(a−b=k*n)" } ],
                            conclusion: { ty: "∃k∈ℤ,(a−b=k*(∸n))" },
                        },
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                            hypotheses: [ { ty: "∃k∈ℤ,(a−b=k*n)" } ],
                            conclusion: { ty: "∃k∈ℤ,(a−b=k*(−n))" },
                        },
                    ]
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ≡ b (mod n)" } ],
                    conclusion: { ty: "a·c ≡ b·c (mod n)" },
                    saveable: [
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                            hypotheses: [ { ty: "∃k∈ℤ,(a−b=k*n)" } ],
                            conclusion: { ty: "∃k∈ℤ,(a*c−b*c=k*n)" },
                        },
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                            hypotheses: [ { ty: "a ≡ b (mod n)" } ],
                            conclusion: { ty: "a*c ≡ b*c (mod n)" },
                        },
                    ]
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                    hypotheses: [  ],
                    conclusion: { ty: "a ≡ b (mod 1)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                        hypotheses: [  ],
                        conclusion: { ty: "∃k∈ℤ,(a−b=k*1)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ≡ b (mod 0)" } ],
                    conclusion: { ty: "a=b" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,(a−b=k*0)" } ],
                        conclusion: { ty: "a=b" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ≡ b (mod n)" } ],
                    conclusion: { ty: "a² ≡ b² (mod n)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,(a−b=k*n)" } ],
                        conclusion: { ty: "∃k∈ℤ,(a²−b²=k*n)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ≡ b (mod n)" }, { ty: "b ≡ c (mod n)" } ],
                    conclusion: { ty: "a ≡ c (mod n)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,(a−b=k*n)" }, { ty: "∃k∈ℤ,(b−c=k*n)" } ],
                        conclusion: { ty: "∃k∈ℤ,(a−c=k*n)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "d", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ≡ c (mod n)" }, { ty: "b ≡ d (mod n)" } ],
                    conclusion: { ty: "a+b ≡ c+d (mod n)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "d", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,(a−c=k*n)" }, { ty: "∃k∈ℤ,(b−d=k*n)" } ],
                        conclusion: { ty: "∃k∈ℤ,((a+b)−(c+d)=k*n)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "d", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a+b ≡ c+d (mod n)" }, { ty: "b ≡ d (mod n)" } ],
                    conclusion: { ty: "a ≡ c (mod n)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "d", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,((a+b)−(c+d)=k*n)" }, { ty: "∃k∈ℤ,(b−d=k*n)" } ],
                        conclusion: { ty: "∃k∈ℤ,(a−c=k*n)" },
                    }
                },
            ],
          },
          { name: "≡∣∃=",
            rules: [ "exE", "exI", "expr", "alg", "asc" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "m", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ≡ b (mod n)" }, { ty: "m ∣ n" } ],
                    conclusion: { ty: "a ≡ b (mod m)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "m", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∃k∈ℤ,(a−b=k*n)" }, { ty: "∃k∈ℤ,(n=k*m)" } ],
                        conclusion: { ty: "∃k∈ℤ,(a−b=k*m)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "m", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                    hypotheses: [ { ty: "a ≡ b (mod n)" }, { ty: "m ∣ c" } ],
                    conclusion: { ty: "a·c ≡ b·c (mod m·n)" },
                    saveable: [
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "m", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                            hypotheses: [ { ty: "∃k∈ℤ,(a−b=k*n)" }, { ty: "∃k∈ℤ,(c=k*m)" } ],
                            conclusion: { ty: "∃k∈ℤ,(a*c−b*c=k*(m*n))" },
                        },
                        {
                            parameters: [ ],
                            variables: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" }, { name: "m", ty: "ℤ" }, { name: "n", ty: "ℤ" } ],
                            hypotheses: [ { ty: "a ≡ b (mod n)" }, { ty: "m ∣ c" } ],
                            conclusion: { ty: "a*c ≡ b*c (mod m*n)" },
                        },
                    ]
                },
            ],
          },
      ]
    },
    { name: "Universal world",
      previous: ["Advanced proposition world"],
      stages: [
          { name: "∀⇒⊤",
            rules: [ "impI", "impE", "allE", "allI", "topI" ],
            levels: [
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" } ],
                    variables: [ { name: "a", ty: "A" } ],
                    hypotheses: [ { ty: "∀x∈A,P(x)" } ],
                    conclusion: { ty: "P(a)" },
                    trivial: true,
                    autoComplete: true,
                    hint: "faHint",
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P" } ],
                    conclusion: { ty: "∀x∈A,P" },
                    trivial: true,
                    autoComplete: true,
                    hint: "variableHint",
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,(P⇒Q(x))" } ],
                    conclusion: { ty: "P⇒(∀x∈A,Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [{ ty: "P⇒(∀x∈A,Q(x))" } ],
                    conclusion: { ty: "∀x∈A,(P⇒Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "P", ty: "A×B→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,∀y∈B,P(x,y)" } ],
                    conclusion: { ty: "∀y∈B,∀x∈A,P(x,y)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀x∈A,⊤" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A×A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,∀y∈A,P(x,y)" } ],
                    conclusion: { ty: "∀x∈A,P(x,x)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,(P(x)⇒Q(x))" } ],
                    conclusion: { ty: "(∀x∈A,P(x))⇒(∀x∈A,Q(x))" },
                },
            ]
          },
          { name: "∀∧∨",
            rules: [ "andI", "andE", "orI1", "orI2", "orE", "allE", "allI" ],
            levels: [
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" } ],
                    variables: [ { name: "a", ty: "A" }, { name: "b", ty: "A" } ],
                    hypotheses: [ { ty: "∀x∈A,P(x)" } ],
                    conclusion: { ty: "P(a)∧P(b)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧(∀x∈A,Q(x))" } ],
                    conclusion: { ty: "∀x∈A,(P∧Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∨(∀x∈A,Q(x))" } ],
                    conclusion: { ty: "∀x∈A,(P∨Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,(P(x)∧Q(x))" } ],
                    conclusion: { ty: "(∀x∈A,P(x))∧(∀x∈A,Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "(∀x∈A,P(x))∧(∀x∈A,Q(x))" } ],
                    conclusion: { ty: "∀x∈A,(P(x)∧Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "(∀x∈A,P(x))∨(∀x∈A,Q(x))" } ],
                    conclusion: { ty: "∀x∈A,(P(x)∨Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" } ],
                    variables: [ { name: "a", ty: "A" } ],
                    hypotheses: [ { ty: "∀x∈A,(P∧Q(x))" } ],
                    conclusion: { ty: "P∧(∀x∈A,Q(x))" },
                },
            ]
          },
          { name: "∀=⊥",
            rules: [ "allI", "allE", "expr", "alg", "asc", "botE" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" } ],
                    hypotheses: [ { ty: "∀x∈ℤ,(a·x=0)" } ],
                    conclusion: { ty: "a=0" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∀x∈ℤ,(a*x=0)" } ],
                        conclusion: { ty: "a=0" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℝ" } ],
                    hypotheses: [ { ty: "∀x∈ℝ,(a·x²+3·x=3·a·x²+6·a·x−x²)" } ],
                    conclusion: { ty: "a=1/2" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" } ],
                    hypotheses: [ { ty: "∀x∈ℤ,(a·x²+6·x=a)" } ],
                    conclusion: { ty: "⊥" },
                },
            ],
          },
          { name: "∀<₁",
            rules: [ "allI", "allE", "expr", "alg", "asc", "omega", "tord", "deceq" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "ω is positive infinite" },
                    hint: "posinfHint",
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "2·ω is positive infinite" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "−ω is negative infinite" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "ω−1 is positive infinite" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "ω/2 is positive infinite" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "√ω is positive infinite" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "ω² is positive infinite" },
                    hint: "algOmegaHint",
                },
            ],
          },
          { name: "∀<₂",
            rules: [ "allI", "allE", "expr", "alg", "asc", "omega", ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is positive infinite" } ],
                    conclusion: { ty: "x+1 is positive infinite" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "x", ty: "𝕊" } ],
                        hypotheses: [ { ty: "∀u∈ℝ,(u<x)" } ],
                        conclusion: { ty: "∀u∈ℝ,(u<x+1)" },
                    },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is positive infinite" } ],
                    conclusion: { ty: "x−1 is positive infinite" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "x", ty: "𝕊" } ],
                        hypotheses: [ { ty: "∀u∈ℝ,(u<x)" } ],
                        conclusion: { ty: "∀u∈ℝ,(u<x−1)" },
                    },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "q", ty: "ℝ" }, ],
                    hypotheses: [ { ty: "x is positive infinite" } ],
                    conclusion: { ty: "x+q is positive infinite" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "x", ty: "𝕊" }, { name: "q", ty: "ℝ" }, ],
                        hypotheses: [ { ty: "∀u∈ℝ,(u<x)" } ],
                        conclusion: { ty: "∀u∈ℝ,(u<x+q)" },
                    },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "q", ty: "ℝ" } ],
                    hypotheses: [ { ty: "x is positive infinite" }, { ty: "q>0" } ],
                    conclusion: { ty: "x·q is positive infinite" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is positive infinite" } ],
                    conclusion: { ty: "√x is positive infinite" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "q", ty: "ℝ" }, ],
                    hypotheses: [ { ty: "x is negative infinite" } ],
                    conclusion: { ty: "x+q is negative infinite" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "x", ty: "𝕊" }, { name: "q", ty: "ℝ" }, ],
                        hypotheses: [ { ty: "∀u∈ℝ,(x<u)" } ],
                        conclusion: { ty: "∀u∈ℝ,(x+q<u)" },
                    },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is positive infinite" }, { ty: "y is positive infinite" } ],
                    conclusion: { ty: "x+y is positive infinite" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                        hypotheses: [ { ty: "∀u∈ℝ,(u<x)" }, { ty: "∀u∈ℝ,(u<y)" } ],
                        conclusion: { ty: "∀u∈ℝ,(u<x+y)" },
                    },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is negative infinite" }, { ty: "y is negative infinite" } ],
                    conclusion: { ty: "x+y is negative infinite" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" }, ],
                        hypotheses: [ { ty: "∀u∈ℝ,(x<u)" }, { ty: "∀u∈ℝ,(y<u)" } ],
                        conclusion: { ty: "∀u∈ℝ,(x+y<u)" },
                    },
                },
            ],
          },
          { name: "∀∨<",
            rules: [ "allI", "allE", "orI1", "orI2", "orE", "expr", "alg", "asc", "tord", "omega" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is positive infinite" }, { ty: "y is positive infinite" } ],
                    conclusion: { ty: "x·y is positive infinite" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is negative infinite" }, { ty: "y is negative infinite" } ],
                    conclusion: { ty: "x·y is positive infinite" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is positive infinite" }, { ty: "y is negative infinite" } ],
                    conclusion: { ty: "x·y is negative infinite" },
                },
            ],
          },
      ],
    },
    { name: "Advanced quantifier world",
      previous: ["Universal world", "Existential world"],
      stages: [
          { name: "∃∀⇒",
            rules: [ "impI", "impE", "exE", "exI", "allI", "allE" ],
            levels: [
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "P", ty: "A×B→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,∀y∈B,P(x,y)" } ],
                    conclusion: { ty: "∀y∈B,∃x∈A,P(x,y)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(∃x∈A,P(x))⇒Q" } ],
                    conclusion: { ty: "∀x∈A,(P(x)⇒Q)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,(P(x)⇒Q)" } ],
                    conclusion: { ty: "(∃x∈A,P(x))⇒Q" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,P(x)" } ],
                    conclusion: { ty: "(∃x∈A,(P(x)⇒Q))⇒Q" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,P(x)" }, { ty: "∃x∈A,(P(x)⇒Q)"} ],
                    conclusion: { ty: "Q" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,(P(x)⇒Q(x))" }, { ty: "∃x∈A,P(x)"} ],
                    conclusion: { ty: "∃x∈A,Q(x)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,(P(x)⇒Q)" } ],
                    conclusion: { ty: "(∀x∈A,P(x))⇒Q" },
                },
            ]
          },
          { name: "∃∀∧⇒⊤⊥", // ∨ not yet used
            rules: [ "andI", "andE", "orE", "orI1", "orI2", "exE", "exI", "allI", "allE", "topI", "botE", "impI", "impE" ],
            levels: [
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,P(x)" }, { ty: "∃x∈A,Q(x)"} ],
                    conclusion: { ty: "∃x∈A,(P(x)∧Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,P(x)" }, { ty: "∃x∈A,⊤"} ],
                    conclusion: { ty: "∃x∈A,P(x)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒∀x∈A,⊥" }, { ty: "∃x∈A,⊤"} ],
                    conclusion: { ty: "P⇒Q" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "C", ty: "Type" }, { name: "P", ty: "A×B→Type" }, { name: "Q", ty: "B×C→Type" }, { name: "R", ty: "A×C→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,∃y∈B,P(x,y)" }, { ty: "∀y∈B,∃z∈C,Q(y,z)" }, { ty: "∀x∈A,∀y∈B,∀z∈C,((P(x,y)∧Q(y,z))⇒R(x,z))" }, ],
                    conclusion: { ty: "∀x∈A,∃z∈C,R(x,z)" },
                },
            ]
          },
          { name: "∃∀=",
            rules: [ "allE", "allI", "exI", "exE", "expr", "algplus", "asc" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀x∈ℝ,∃y∈ℝ,(x+y=0)" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀x∈ℝ,∃y∈ℝ,(x+y=x)" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∃y∈ℝ,∀x∈ℝ,(x+y=x)" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∃y∈ℝ,∀x∈ℝ,(x·y=x)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ ],
                        hypotheses: [ ],
                        conclusion: { ty: "∃y∈ℝ,∀x∈ℝ,(x*y=x)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∃y∈ℝ,∀x∈ℝ,(x·y=y)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ ],
                        hypotheses: [ ],
                        conclusion: { ty: "∃y∈ℝ,∀x∈ℝ,(x*y=y)" },
                    }
                },
            ],
          },
          { name: "∃∀∧⇒<",
            rules: [ "allE", "allI", "exI", "exE", "andI", "andE", "impI", "impE", "expr", "algplus", "asc" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀x∈ℝ,∃y∈ℝ,(x<y)" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀x∈ℝ,∃y∈ℝ,(y<x)" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                    hypotheses: [ { ty: "x<y" } ],
                    conclusion: { ty: "∃z∈ℝ,((x<z)∧(z<y))" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" }, { name: "y", ty: "ℝ" } ],
                    hypotheses: [ { ty: "x<y" } ],
                    conclusion: { ty: "∃z∈ℝ,∃w∈ℝ,(((x<z)∧(z<w))∧(w<y))" },
                },
            ],
          },
      ],
    },
    { name: "Surreal world",
      previous: ["Advanced quantifier world"],
      stages: [
          { name: "∃₊<",
            rules: [ "exE", "exI", "expr", "algplus", "asc" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" }, ],
                    hypotheses: [ { ty: "x>0" } ],
                    conclusion: { ty: "∃y∈ℝ₊,(y<x)" },
                    hint: "posrealHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, ],
                    hypotheses: [ { ty: "x is finite" } ],
                    conclusion: { ty: "x+1 is finite" },
                    hint: "finiteHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" }, ],
                    hypotheses: [ ],
                    conclusion: { ty: "x is finite" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is finite" }, { ty: "y is finite" } ],
                    conclusion: { ty: "x+y is finite" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is finite" }, { ty: "y is finite" } ],
                    conclusion: { ty: "x·y is finite" },
                },
            ],
          },
          { name: "∀₊∨<",
            rules: [ "allI", "allE", "orI1", "orI2", "orE", "expr", "algplus", "asc", "tord", "deceq", "omega" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is infinitesimal" }, { ty: "y is infinitesimal" } ],
                    conclusion: { ty: "x+y is infinitesimal" },
                    hint: "infinitesimalHint",
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "1/ω is infinitesimal" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is infinitesimal" }, { ty: "y is infinitesimal" } ],
                    conclusion: { ty: "x−y is infinitesimal" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "0 is infinitesimal" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" } ],
                    hypotheses: [ { ty: "x is infinitesimal" } ],
                    conclusion: { ty: "x=0" },
                    hint: "infinitesimalZeroHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x>0"}, { ty: "x is infinitesimal" }, ],
                    conclusion: { ty: "2·x is infinitesimal" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is infinitesimal" }, { ty: "y is infinitesimal" } ],
                    conclusion: { ty: "x·y is infinitesimal" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "ℝ" }, ],
                    hypotheses: [ { ty: "x is infinitesimal" }, ],
                    conclusion: { ty: "x·y is infinitesimal" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, ],
                    hypotheses: [ { ty: "x is infinite" } ],
                    conclusion: { ty: "1/x is infinitesimal" },
                    hint: "infiniteHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, ],
                    hypotheses: [ { ty: "x is infinitesimal" }, { ty: "x≠0" }, ],
                    conclusion: { ty: "1/x is infinite" },
                },
            ],
          },
          { name: "∃₊∼",
            rules: [ "exE", "exI", "expr", "algplus", "asc" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, ],
                    hypotheses: [ ],
                    conclusion: { ty: "x∼x" },
                    hint: "comparableHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x∼y" } ],
                    conclusion: { ty: "y∼x" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" }, { name: "z", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x∼y" }, { ty: "y∼z" } ],
                    conclusion: { ty: "x∼z" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" }, { name: "z", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x∼y" } ],
                    conclusion: { ty: "x+z∼y+z" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" }, { name: "z", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x∼y" }, { ty: "z is finite" } ],
                    conclusion: { ty: "x·z∼y·z" },
                },
            ],
          },
          { name: "∀₊∨≈",
            rules: [ "allI", "allE", "orI1", "orI2", "orE", "expr", "algplus", "asc", "tord", "omega" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, ],
                    hypotheses: [ ],
                    conclusion: { ty: "x≈x" },
                    hint: "infcloseHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" }, ],
                    hypotheses: [ { ty: "x≈y" }, ],
                    conclusion: { ty: "y≈x" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" }, { name: "z", ty: "𝕊" }, ],
                    hypotheses: [ { ty: "x≈y" }, { ty: "y≈z" }, ],
                    conclusion: { ty: "x≈z" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" }, { name: "z", ty: "𝕊" }, ],
                    hypotheses: [ { ty: "x≈y" }, ],
                    conclusion: { ty: "x+z≈y+z" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x≈y" }, ],
                    conclusion: { ty: "2·x≈2·y" },
                },
            ],
          },
          { name: "∃₊∀₊<",
            rules: [ "allE", "allI", "orI1", "orI2", "orE", "exI", "exE", "expr", "algplus", "asc", "tord" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, ],
                    hypotheses: [ { ty: "x is infinitesimal" } ],
                    conclusion: { ty: "x is finite" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" }, ],
                    hypotheses: [ { ty: "x is finite" }, { ty: "y is infinitesimal" }, ],
                    conclusion: { ty: "x·y is infinitesimal" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is finite" }, { ty: "y is infinitesimal" }, ],
                    conclusion: { ty: "x+y is finite" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x is infinite" }, { ty: "y is finite" }, ],
                    conclusion: { ty: "x+y is infinite" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "𝕊" }, { name: "y", ty: "𝕊" }, { name: "z", ty: "𝕊" } ],
                    hypotheses: [ { ty: "x≈y" }, { ty: "z is finite" }, ],
                    conclusion: { ty: "x·z≈y·z" },
                },
            ],
          },
      ],
    },
    { name: "Uniqueness world",
      previous: ["Advanced quantifier world"],
      stages: [
          { name: "∃!",
            rules: [ "andI", "andE", "orE", "orI1", "orI2", "impI", "impE", "topI", "botE", "allE", "allI", "exI", "exE", "uexI", "uexE", "algplus" ],
            levels: [
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A → Type" } ],
                    variables: [ { name: "a", ty: "A" } ],
                    hypotheses: [ { ty: "P(a)" }, { ty: "∀y∈A,(P(y)⇒(y=a))" } ],
                    conclusion: { ty: "∃!x∈A,P(x)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A → Type" } ],
                    variables: [ { name: "a", ty: "A" }, { name: "b", ty: "A" } ],
                    hypotheses: [ { ty: "∃!x∈A,P(x)" }, { ty: "P(a)" }, { ty: "P(b)" } ],
                    conclusion: { ty: "a=b" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧(∃!x∈A,Q(x))" } ],
                    conclusion: { ty: "∃!x∈A,(P∧Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃!x∈A,(P∧Q(x))" } ],
                    conclusion: { ty: "P∧(∃!x∈A,Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧∃!x∈A,⊤" } ],
                    conclusion: { ty: "∃!x∈A,P" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃!x∈A,P" } ],
                    conclusion: { ty: "P∧∃!x∈A,⊤" },
                },
                // FALSE!
                // {
                //     parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "P", ty: "A×B → Type" } ],
                //     variables: [ ],
                //     hypotheses: [ { ty: "∃!y∈B,∃!x∈A,P(x,y)" } ],
                //     conclusion: { ty: "∃!x∈A,∃!y∈B,P(x,y)" },
                // },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" }  ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃!x∈A,(P∨Q(x))" } ],
                    conclusion: { ty: "(P∧∃!x∈A,⊤)∨(∃!x∈A,Q(x))" },
                },
            ],
          },
          { name: "∃!=",
            rules: [ "impI", "impE", "andE", "andI", "orE", "orI1", "orI2", "allE", "allI", "exI", "exE", "uexI", "uexE", "expr", "algplus", "asc", "deceq", "tord" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "u", ty: "ℝ" } ],
                    hypotheses: [ { ty: "u≠0" } ],
                    conclusion: { ty: "∃!x∈ℝ,(u·x=1)" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∃!x∈ℝ,∀y∈ℝ,(x+y=y)" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀x∈ℝ,((x>3)⇒∃!y∈ℝ,((y>2)∧(3·y/(y−2)=x)))" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∃!x∈ℝ,∀y∈ℝ,(x·y+3=x+3·y)" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℝ" } ],
                    hypotheses: [ { ty: "∃!y∈ℝ,(x=y²)" } ],
                    conclusion: { ty: "x=0" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℝ" }, { name: "b", ty: "ℝ" }, { name: "c", ty: "ℝ" } ],
                    hypotheses: [ { ty: "a≠0" }, { ty: "b²−4·a·c=0" } ],
                    conclusion: { ty: "∃!x∈ℝ,(a·x²+b·x+c=0)" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℝ" }, { name: "b", ty: "ℝ" }, { name: "c", ty: "ℝ" } ],
                    hypotheses: [ { ty: "a>0" }, { ty: "c<0" } ],
                    conclusion: { ty: "∃!x∈ℝ,((a·x²+b·x+c=0)∧(x>0))" },
                },
            ],
          },
      ]
    },
    { name: "Negation world",
      previous: ["Advanced proposition world"],
      stages: [
          { name: "¬⇒⊥",
            rules: [ "impI", "impE", "negI", "negE", "botE" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "¬P" }, { ty: "P" } ],
                    conclusion: { ty: "Q" },
                    trivial: true,
                    autoComplete: true,
                    hint: "negationHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒⊥" } ],
                    conclusion: { ty: "¬P" },
                    trivial: true,
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "¬P" } ],
                    conclusion: { ty: "P⇒⊥" },
                    trivial: true,
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P" } ],
                    conclusion: { ty: "¬¬P" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" } ],
                    conclusion: { ty: "¬Q⇒¬P" },
                },
            ]
          },
          { name: "¬⇒∧∨",
            rules: [ "negI", "negE", "impE", "impI", "andI", "andE", "orI1", "orI2", "orE" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "Q∨¬P" } ],
                    conclusion: { ty: "P⇒Q" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "¬(P∨Q)" } ],
                    conclusion: { ty: "¬P∧¬Q" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "¬P∧¬Q" } ],
                    conclusion: { ty: "¬(P∨Q)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "¬P∨¬Q" } ],
                    conclusion: { ty: "¬(P∧Q)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∧¬Q" } ],
                    conclusion: { ty: "¬(P⇒Q)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P∨Q" }, { ty: "¬P" } ],
                    conclusion: { ty: "Q" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P∨Q)∧(P∨¬Q)" } ],
                    conclusion: { ty: "P" },
                },
            ]
          },
          { name: "=≠∧",
            rules: [ "andE", "andI", "negE", "cnegI", "alg", "asc" ],
            levels: [
                {
                    parameters: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "y≠5"}, { ty: "x²+y=14"} ],
                    conclusion: { ty: "x≠3" },
                    hint: "neqHint",
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "0≠1" },
                    hint: "neq2Hint",
                },
                {
                    parameters: [ { name: "x", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "x²≠1"} ],
                    conclusion: { ty: "(x≠1)∧(x≠−1)" },
                    saveable: {
                        parameters: [ { name: "x", ty: "ℤ" } ],
                        variables: [ ],
                        hypotheses: [ { ty: "x²≠1"} ],
                        conclusion: { ty: "(x≠1)∧(x≠∸1)" },
                    }
                },
                {
                    parameters: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "y+x=2·y−x"}, { ty: "¬((x=0)∧(y=0))" } ],
                    conclusion: { ty: "y≠0" },
                    saveable: {
                        parameters: [ { name: "x", ty: "ℤ" }, { name: "y", ty: "ℤ" } ],
                        variables: [ ],
                        hypotheses: [ { ty: "y+x=2*y−x"}, { ty: "¬((x=0)∧(y=0))" } ],
                        conclusion: { ty: "y≠0" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "p", ty: "ℝ" }, { name: "q", ty: "ℝ" } ],
                    hypotheses: [ { ty: "p>0" }, { ty: "q>0" }, { ty: "√(p·q)≠(p+q)/2" } ],
                    conclusion: { ty: "p≠q" },
                },
            ],
          },
          { name: "¬¬₁",
            rules: [ "impI", "impE", "cnegI", "negE", "andI", "andE", "orI1", "orI2", "orE" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty : "¬¬P" } ],
                    conclusion: { ty: "P" },
                    hint: "contradictionHint",
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "¬Q⇒¬P" } ],
                    conclusion: { ty: "P⇒Q" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "¬(P⇒Q)" } ],
                    conclusion: { ty: "P∧¬Q" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "¬(P∧Q)" } ],
                    conclusion: { ty: "¬P∨¬Q" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" } ],
                    conclusion: { ty: "Q∨¬P" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "P∨¬P" },
                },
            ]
          },
          { name: "LEM",
            rules: [ "impI", "impE", "cnegI", "negE", "andE", "andI", "orI1", "orI2", "orE", "lem" ],
            levels: [
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "((P⇒Q)⇒P)⇒P" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(P⇒Q)∨(Q⇒P)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" }, { name: "S", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" }, { ty: "R⇒S" } ],
                    conclusion: { ty: "(P⇒S)∨(R⇒Q)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(P∧Q)⇒R" } ],
                    conclusion: { ty: "(P⇒R)∨(Q⇒R)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(¬P⇒P)⇒P" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(P⇒Q)∨(Q⇒R)" },
                },
            ]
          },
          { name: "¬¬₂",
            bonus: true,
            rules: [ "impI", "impE", "cnegI", "negE", "andE", "andI", "orI1", "orI2", "orE" ],
            levels: [
                // These are the same levels as the previous stage, but this time without LEM.  We use different letters or orderings for them so that they're saved as different completions.
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "((Q⇒P)⇒Q)⇒Q" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(Q⇒P)∨(P⇒Q)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" }, { name: "S", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "P⇒Q" }, { ty: "R⇒S" } ],
                    conclusion: { ty: "(R⇒Q)∨(P⇒S)" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(Q∧P)⇒R" } ],
                    conclusion: { ty: "(P⇒R)∨(Q⇒R)" },
                },
                {
                    parameters: [ { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(¬Q⇒Q)⇒Q" },
                },
                {
                    parameters: [ { name: "P", ty: "Type" }, { name: "Q", ty: "Type" }, { name: "R", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(Q⇒P)∨(P⇒R)" },
                },
            ],
          },
      ],
    },
    { name: "Negated quantifier world",
      previous: ["Negation world", "Universal world", "Existential world"],
      stages: [
          { name: "¬∀∃∨⊤⇒",
            rules: [ "cnegI", "negE", "allI", "allE", "exI", "exE", "andE", "andI", "orE", "orI1", "orI2", "orE", "topI", "impE", "impI", "lem" ],
            levels: [
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "¬∃x∈A,P(x)" } ],
                    conclusion: { ty: "∀x∈A,¬P(x)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,¬P(x)" } ],
                    conclusion: { ty: "¬∃x∈A,P(x)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,¬P(x)" } ],
                    conclusion: { ty: "¬∀x∈A,P(x)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "¬∀x∈A,P(x)" } ],
                    conclusion: { ty: "∃x∈A,¬P(x)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,(P∧Q(x))" }, { ty : "∃x∈A,⊤" } ],
                    conclusion: { ty: "P∧(∀x∈A,Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "Type" }, { name: "Q", ty: "A→Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,(P∨Q(x))" } ],
                    conclusion: { ty: "P∨(∀x∈A,Q(x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(∃x∈A,¬P(x))∨Q" } ],
                    conclusion: { ty: "(∀x∈A,P(x))⇒Q" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" }, { name: "Q", ty: "Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(∃x∈A,¬P(x))∨Q" }, { ty: "∃x∈A,⊤" } ],
                    conclusion: { ty: "∃x∈A,(P(x)⇒Q)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A→Type" } ],
                    variables: [ ],
                    extrarules: [ "asc" ],
                    hypotheses: [ { ty : "∃x∈A,⊤" } ],
                    conclusion: { ty: "∃x∈A,(P(x)⇒∀y∈A,P(y))" },
                },
            ]
          },
          { name: "¬∀∃=",
            rules: [ "allE", "allI", "exE", "exI", "cnegI", "negE", "expr", "alg", "asc", "lem" ], // alg not algplus
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "¬∃y∈ℝ,∀x∈ℝ,(x+y=0)" },
                    hint: "ascHint",
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "¬∀x∈ℝ,∃y∈ℝ,(x·y=1)" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" } ],
                    hypotheses: [ { ty: "∀x∈ℤ,(a·x≠0)" } ],
                    conclusion: { ty: "a≠0" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∀x∈ℤ,(a*x≠0)" } ],
                        conclusion: { ty: "a≠0" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "a", ty: "ℤ" } ],
                    hypotheses: [ { ty: "∀k∈ℤ,(a≠3·k)" } ],
                    conclusion: { ty: "∀k∈ℤ,(a≠6·k)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "a", ty: "ℤ" } ],
                        hypotheses: [ { ty: "∀k∈ℤ,(a≠3*k)" } ],
                        conclusion: { ty: "∀k∈ℤ,(a≠6*k)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈ℤ,(x²≠18)" } ],
                    conclusion: { ty: "∀x∈ℤ,(x²≠2)" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈ℤ,(x²≠−4)" } ],
                    conclusion: { ty: "∀x∈ℤ,(x²≠−1)" },
                    saveable: {
                        parameters: [ ],
                        variables: [ ],
                        hypotheses: [ { ty: "∀x∈ℤ,(x²≠∸4)" } ],
                        conclusion: { ty: "∀x∈ℤ,(x²≠∸1)" },
                    }
                },
                {
                    parameters: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀k∈ℤ,(a·k≠3·b−a)" } ],
                    conclusion: { ty: "∀k∈ℤ,(a·k≠b)" },
                    saveable: {
                        parameters: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" } ],
                        variables: [ ],
                        hypotheses: [ { ty: "∀k∈ℤ,(a*k≠3*b−a)" } ],
                        conclusion: { ty: "∀k∈ℤ,(a*k≠b)" },
                    }
                },
                {
                    parameters: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀k∈ℤ,(a·k·c≠b·c)" } ],
                    conclusion: { ty: "∀k∈ℤ,(a·k≠b)" },
                    saveable: {
                        parameters: [ { name: "a", ty: "ℤ" }, { name: "b", ty: "ℤ" }, { name: "c", ty: "ℤ" } ],
                        variables: [ ],
                        hypotheses: [ { ty: "∀k∈ℤ,(a*k*c≠b*c)" } ],
                        conclusion: { ty: "∀k∈ℤ,(a*k≠b)" },
                    }
                },
            ],
          },
      ],
    },
    { name: "Induction world",
      previous: ["Universal world", "Existential world"],
      stages: [
          { name: "ℕ",
            rules: [ "andE", "andI", "orE", "orI1", "orI2", "exE", "exI", "allE", "allI", "expr", "algplus", "asc", "zton" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ { name: "n", ty: "ℕ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "∃x∈ℤ,((x≥0)∧(x=n))" },
                    hint: "ntozHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℤ" } ],
                    hypotheses: [ { ty: "x≥0" } ],
                    conclusion: { ty: "∃n∈ℕ,(x=n)" },
                    hint: "ztonHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "n", ty: "ℕ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀k<n,(k²<n²)" },
                    hint: "belowHint",
                    saveable: {
                        parameters: [ ],
                        variables: [ { name: "n", ty: "ℕ" } ],
                        hypotheses: [ ],
                        conclusion: { ty: "∀k∈[n],(k²<n²)" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀k<0,⊥" },
                    hint: "belowHint2",
                    saveable: {
                        parameters: [ ],
                        variables: [ ],
                        hypotheses: [ ],
                        conclusion: { ty: "∀k∈[0],⊥" },
                    }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "n", ty: "ℕ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "(n=0)∨(n≥1)" },
                    extrarules: [ "natE" ],
                    hint: "natCasesHint",
                },
                {
                    parameters: [ ],
                    variables: [ { name: "x", ty: "ℤ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "(x≤−1)∨((x=0)∨(x≥1))" },
                    extrarules: [ "natE", "tord" ],
                },
            ],
          },
          { name: "ind₁",
            rules: [ "orE", "orI1", "orI2", "impE", "impI", "allE", "allI", "exE", "exI", "expr", "algplus", "deceq", "tord", "zton", "asc", "natE", "natInd" ],
            levels: [
                {
                    parameters: [ { name: "f", ty: "ℕ→ℕ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f(0)=0" }, { ty: "∀n∈ℕ,(f(n+1)=f(n))" } ],
                    conclusion: { ty: "∀n∈ℕ,(f(n)=0)" },
                    hint: "inductionHint",
                },
                {
                    parameters: [ { name: "g", ty: "ℕ→ℕ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "g(0)=0" }, { ty: "∀n∈ℕ,(g(n+1)=g(n)+2·n+1)" } ],
                    conclusion: { ty: "∀n∈ℕ,(g(n)=n²)" },
                },
                {
                    parameters: [ { name: "h", ty: "ℕ→ℕ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "h(0)=1" }, { ty: "∀n∈ℕ,(h(n+1)=h(n)·(n+1)/(n+2))" } ],
                    conclusion: { ty: "∀n∈ℕ,(h(n)=1/(n+1))" },
                },
                {
                    parameters: [ { name: "f", ty: "ℕ→ℕ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f(0)=2" }, { ty: "∀n∈ℕ,(f(n+1)=2·f(n)−1)" } ],
                    conclusion: { ty: "∀n∈ℕ,(f(n)=2^n+1)" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀n∈ℕ,((2∣n)∨(2∣(n+1)))" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀n∈ℕ,(n² ≡ n (mod 2))" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀n∈ℕ,(n³ ≡ n (mod 3))" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀n∈ℕ,((n≡0(mod 3))∨((n≡1(mod 3))∨(n≡2(mod 3))))" },
                },
            ],
          },
          { name: "ind₂",
            rules: [ "orE", "orI1", "orI2", "impE", "impI", "allE", "allI", "exE", "exI", "expr", "algplus", "deceq", "tord", "zton", "asc", "natE", "natInd" ],
            levels: [
                {
                    parameters: [ { name: "f", ty: "ℕ→ℕ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f(0)=2" }, { ty: "f(1)=1" }, { ty: "∀n∈ℕ,(f(n+2)=2·f(n)+f(n+1))" } ],
                    conclusion: { ty: "∀n∈ℕ,(f(n)=2^n+(−1)^n)" },
                    hint: "strongInductionHint",
                },
                {
                    parameters: [ { name: "f", ty: "ℕ→ℕ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f(0)=1" }, { ty: "f(1)=7" }, { ty: "∀n∈ℕ,(f(n+2)=5·f(n+1)−4·f(n))" } ],
                    conclusion: { ty: "∀n∈ℕ,(f(n)=2·4^n−1)" }
                },
                // Z3 seems to sometimes have an easier time with the algebra for the Fibonacci level if we give
                // it the golden ratio numbers and their properties abstractly, rather than writing out (1+√5)/2.
                {
                    parameters: [ { name: "F", ty: "ℕ→ℕ" } ],
                    variables: [ { name: "ϕ₁", ty: "ℝ" }, { name: "ϕ₂", ty: "ℝ" } ],
                    hypotheses: [ { ty: "F(0)=1" }, { ty: "F(1)=1" }, { ty: "∀n∈ℕ,(F(n+2)=F(n)+F(n+1))" }, { ty: "((ϕ₁²=ϕ₁+1)∧(ϕ₁>0))∧((ϕ₂²=ϕ₂+1)∧(ϕ₂<0))" } ],
                    conclusion: { ty: "∀n∈ℕ,(F(n)=(ϕ₁^(n+1)−ϕ₂^(n+1))/√5)" }
                },
                {
                    parameters: [ ],
                    variables: [ { name: "n", ty: "ℕ" } ],
                    hypotheses: [ { ty: "∀a∈ℕ,((a<n)⇒(a mod n = a))" }, { ty: "∀a∈ℕ,((a≥n)⇒(a mod n = a−n mod n))" }, { ty: "n>0" } ],
                    conclusion: { ty: "∀a∈ℕ,(a mod n < n)" },
                },
                {
                    parameters: [ ],
                    variables: [ { name: "n", ty: "ℕ" } ],
                    hypotheses: [ { ty: "∀a∈ℕ,((a<n)⇒(a mod n = a))" }, { ty: "∀a∈ℕ,((a≥n)⇒(a mod n = a−n mod n))" }, { ty: "n>0" } ],
                    conclusion: { ty: "∀a∈ℕ,(a ≡ a mod n (mod n))" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "∀n∈ℕ,(n³ ≡ n (mod 6))" },
                },
            ],
          },
      ],
    },
    { name: "Advanced uniqueness world",
      previous: ["Uniqueness world", "Equivalence world", "Negated quantifier world"],
      stages: [
          { name: "∃!⇔",
            rules: [ "andI", "andE", "orE", "orI1", "orI2", "impI", "impE", "iffI", "iffE1", "iffE2", "topI", "botE", "allE", "allI", "exI", "exE", "uexI", "uexE", "algplus", "negE", "cnegI" ],
            levels: [
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A → Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃!x∈A,P(x)"} ],
                    conclusion: { ty: "(∃x∈A,P(x))∧∀x∈A,∀y∈A,((P(x)∧P(y))⇒(x=y))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A → Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(∃x∈A,P(x))∧∀x∈A,∀y∈A,((P(x)∧P(y))⇒(x=y))" } ],
                    conclusion: { ty: "∃!x∈A,P(x)"},
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A → Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃!x∈A,P(x)" } ],
                    conclusion: { ty: "∃x∈A,∀y∈A,(P(y)⇔(y=x))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A → Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,∀y∈A,(P(y)⇔(y=x))" } ],
                    conclusion: { ty: "∃!x∈A,P(x)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A → Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃!x∈A,P(x)"} ],
                    conclusion: { ty: "∃x∈A,(P(x)∧¬∃y∈A,(P(y)∧(y≠x)))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A → Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃x∈A,(P(x)∧¬∃y∈A,(P(x)∧(y≠x)))" } ],
                    conclusion: { ty: "∃!x∈A,P(x)"},
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A → Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃!x∈A,P(x)"} ],
                    conclusion: { ty: "(∃x∈A,P(x))∧¬∃x∈A,∃y∈A,((P(x)∧P(y))∧(x≠y))" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "P", ty: "A → Type" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(∃x∈A,P(x))∧¬∃x∈A,∃y∈A,((P(x)∧P(y))∧(x≠y))" } ],
                    conclusion: { ty: "∃!x∈A,P(x)"},
                },
            ],
          }
      ],
    },
    { name: "Function world",
      previous: ["Advanced quantifier world"],
      stages: [
          { name: "inj",
            rules: [ "impE", "impI", "allE", "allI", "expr", "algplus" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(x ↦ 2·x+1) injects ℝ into ℝ" },
                },
                {
                    parameters: [ { name: "f", ty: "ℝ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f injects ℝ into ℝ" } ],
                    conclusion: { ty: "(x ↦ f(x)+3) injects ℝ into ℝ" },
                },
                {
                    parameters: [ { name: "f", ty: "ℝ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f injects ℝ into ℝ" } ],
                    conclusion: { ty: "(x ↦ f(x+3)) injects ℝ into ℝ" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → A" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,(g(f(x))=x)" }, ],
                    conclusion: { ty: "f injects A into B" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "C", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → C" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f injects A into B" }, { ty: "g injects B into C" }, ],
                    conclusion: { ty: "(x ↦ g(f(x))) injects A into C" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "C", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → C" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(x ↦ g(f(x))) injects A into C" }, ],
                    conclusion: { ty: "f injects A into B" },
                },
            ],
          },
          { name: "surj",
            rules: [ "impE", "impI", "allE", "allI", "exE", "exI", "expr", "algplus" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(x ↦ 2·x³+1) surjects ℝ onto ℝ" },
                },
                {
                    parameters: [ { name: "f", ty: "ℝ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f surjects ℝ onto ℝ" } ],
                    conclusion: { ty: "(x ↦ f(x)³+3) surjects ℝ onto ℝ" },
                },
                {
                    parameters: [ { name: "f", ty: "ℝ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f surjects ℝ onto ℝ" } ],
                    conclusion: { ty: "(x ↦ f(x³+3)) surjects ℝ onto ℝ" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → A" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,(g(f(x))=x)" }, ],
                    conclusion: { ty: "g surjects B onto A" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "C", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → C" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f surjects A onto B" }, { ty: "g surjects B onto C" }, ],
                    conclusion: { ty: "(x ↦ g(f(x))) surjects A onto C" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "C", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → C" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(x ↦ g(f(x))) surjects A onto C" }, ],
                    conclusion: { ty: "g surjects B onto C" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "C", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → C" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f surjects A onto B" }, { ty: "(x ↦ g(f(x))) injects A into C" }, ],
                    conclusion: { ty: "g injects B into C" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "C", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → C" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "g injects B into C" }, { ty: "(x ↦ g(f(x))) surjects A onto C" }, ],
                    conclusion: { ty: "f surjects A onto B" },
                },
            ],
          },
      ],
    },
    { name: "Bijection world",
      previous: ["Function world", "Uniqueness world"],
      stages: [
          { name: "bij",
            rules: [ "andI", "andE", "orE", "orI1", "orI2", "impI", "impE", "topI", "botE", "iffI", "iffE1", "iffE2", "allE", "allI", "exI", "exE", "uexI", "uexE", "expr", "algplus" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(x ↦ 3·x−7) bijects ℝ to ℝ" },
                },
                {
                    parameters: [ { name: "f", ty: "ℝ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f bijects ℝ to ℝ" } ],
                    conclusion: { ty: "(x ↦ f(x)+7) bijects ℝ to ℝ" },
                },
                {
                    parameters: [ { name: "f", ty: "ℝ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f bijects ℝ to ℝ" } ],
                    conclusion: { ty: "(x ↦ f(x+7)) bijects ℝ to ℝ" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "f", ty: "A → B" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f injects A into B" }, { ty: "f surjects A onto B" }, ],
                    conclusion: { ty: "f bijects A to B" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "f", ty: "A → B" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f bijects A to B" } ],
                    conclusion: { ty: "(f injects A into B)∧(f surjects A onto B)" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → A" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀x∈A,(g(f(x))=x)" }, { ty: "∀y∈B,(f(g(y))=y)" } ],
                    conclusion: { ty: "f bijects A to B" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "C", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → C" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "f bijects A to B" }, { ty: "g bijects B to C" }, ],
                    conclusion: { ty: "(x ↦ g(f(x))) bijects A to C" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "C", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → C" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(x ↦ g(f(x))) bijects A to C" }, { ty: "g bijects B to C" }, ],
                    conclusion: { ty: "f bijects A to B" },
                },
                {
                    parameters: [ { name: "A", ty: "Type" }, { name: "B", ty: "Type" }, { name: "C", ty: "Type" }, { name: "f", ty: "A → B" }, { name: "g", ty: "B → C" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(x ↦ g(f(x))) bijects A to C" }, { ty: "f bijects A to B" } ],
                    conclusion: { ty: "g bijects B to C" },
                },
            ],
          },
      ],
    },
    { name: "Sequence world",
      previous: ["Advanced quantifier world", "Equivalence world"],
      courses: [ "analysis" ],
      stages: [
          { name: "lim₁",
            rules: [ "impE", "impI", "allE", "allI", "exE", "exI", "expr", "algplus", "asc", "arch" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "lim (n ↦ 3) = 3" },
                    hint: "convergenceHint",
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "lim (n ↦ 1/(n+1)) = 0" },
                    hint: "archimedeanHint",
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "lim (n ↦ 1/(n+1)²) = 0" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "lim (n ↦ 1/√(n+1)) = 0" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "lim (n ↦ (2·n+1)/(5·n+1)) = 2/5" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "lim (n ↦ n²/(3·n²+1)) = 1/3" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "lim (n ↦ (3·n+2)/(n²+5)) = 0" },
                },
            ],
          },
          { name: "lim₂",
            rules: [ "impE", "impI", "allE", "allI", "exE", "exI", "expr", "algplus", "arch", "asc" ],
            levels: [
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" } ],
                    hypotheses: [ ],
                    conclusion: { ty: "(lim (n ↦ s(n)) = L) ⇔ (lim (n ↦ s(n)−L) = 0)" },
                    extrarules: [ "iffI", "iffE1", "iffE2" ],
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" } ],
                    conclusion: { ty: "lim (n ↦ −s(n)) = −L" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" }, { name: "M", ty: "ℕ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" } ],
                    conclusion: { ty: "lim (n ↦ s(M+n)) = L" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" } ],
                    conclusion: { ty: "∃M∈ℝ, lim (n ↦ 2·s(n)) = M" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" }, { ty: "∀n∈ℕ,(0≤s(n))"} ],
                    conclusion: { ty: "lim (n ↦ √(s(n))) = √L" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" }, { name: "M", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" }, { ty: "lim (n ↦ s(n)) = M" } ],
                    conclusion: { ty: "L=M" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∃M∈ℝ,∀n∈ℕ,(∣s(n)∣≤M)" } ],
                    conclusion: { ty: "∃L∈ℝ,(lim (n ↦ s(n)/n) = L)" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" }, { name: "t", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" }, { ty: "∃N∈ℕ,∀n∈ℕ,((n≥N)⇒(s(n)=t(n)))" } ],
                    conclusion: { ty: "lim (n ↦ t(n)) = L" },
                },
                { // This is not exactly a subsequence, but it's the hypothesis we need directly, and it's weaker.
                    parameters: [ { name: "s", ty: "ℕ → ℝ" }, { name: "r", ty: "ℕ → ℕ" } ],
                    variables: [ { name: "L", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" }, { ty: "∀n∈ℕ,(n<r(n))" } ],
                    conclusion: { ty: "lim (n ↦ s(r(n))) = L" },
                },
            ],
          },
          { name: "lim↗",
            rules: [ "impE", "impI", "allE", "allI", "exE", "exI", "expr", "algplus", "asc", "arch" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "lim (n ↦ n) ↗∞" },
                    hint: "divergenceHint",
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "lim (n ↦ √n) ↗∞" },
                },
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "lim (n ↦ (n²−1)/(n+2)) ↗∞" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) ↗∞" } ],
                    conclusion: { ty: "lim (n ↦ s(n)²) ↗∞" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀n∈ℕ,(0<s(n))" }, { ty: "lim (n ↦ s(n)) = 0" } ],
                    conclusion: { ty: "lim (n ↦ 1/s(n)) ↗∞" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "∀n∈ℕ,(0<s(n))" }, { ty: "lim (n ↦ s(n)) ↗∞" } ],
                    conclusion: { ty: "lim (n ↦ 1/s(n)) = 0" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) ↗∞" } ],
                    conclusion: { ty: "∃L∈ℝ,(lim (n ↦ s(n)/(s(n)+1)) = L)" },
                },
                { // This is not exactly a subsequence, but it's the hypothesis we need directly, and it's weaker.
                    parameters: [ { name: "s", ty: "ℕ → ℝ" }, { name: "r", ty: "ℕ → ℕ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) ↗∞" }, { ty: "∀n∈ℕ,(n<r(n))" } ],
                    conclusion: { ty: "lim (n ↦ s(r(n))) ↗∞" },
                },
            ],
          },
          { name: "lim=<",
            rules: [ "impE", "impI", "allE", "allI", "exE", "exI", "expr", "algplus", "asc", "arch" ],
            levels: [
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" }, { name: "C", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" } ],
                    conclusion: { ty: "lim (n ↦ C·s(n)) = C·L" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" } ],
                    conclusion: { ty: "lim (n ↦ ∣s(n)∣) = ∣L∣" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" }, { name: "t", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" }, { name: "M", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" }, { ty: "lim (n ↦ t(n)) = M" } ],
                    conclusion: { ty: "lim (n ↦ s(n)+t(n)) = L+M" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" }, { name: "t", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" }, { name: "M", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" }, { ty: "lim (n ↦ t(n)) = M" }, { ty: "∀n∈ℕ,(s(n)≤t(n))" } ],
                    conclusion: { ty: "L≤M" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" }, { name: "t", ty: "ℕ → ℝ" }, { name: "u", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" }, { ty: "lim (n ↦ t(n)) = L" }, { ty: "∀n∈ℕ,(s(n)≤u(n))" }, { ty: "∀n∈ℕ,(u(n)≤t(n))" } ],
                    conclusion: { ty: "lim (n ↦ u(n)) = L" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" }, { name: "t", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" }, { name: "M", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" }, { ty: "lim (n ↦ t(n)) = M" } ],
                    conclusion: { ty: "lim (n ↦ s(n)·t(n)) = L·M" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" }, { ty: "∀n∈ℕ,(s(n)>0)" }, { ty: "L>0" } ],
                    conclusion: { ty: "lim (n ↦ 1/s(n)) = 1/L" },
                },
            ],
          },
          { name: "Cauchy",
            rules: [ "andE", "andI", "impE", "impI", "allE", "allI", "exE", "exI", "expr", "algplus", "asc", "arch" ],
            levels: [
                {
                    parameters: [ ],
                    variables: [ ],
                    hypotheses: [ ],
                    conclusion: { ty: "(n ↦ 1/(n+1)) is Cauchy" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "L", ty: "ℝ" } ],
                    hypotheses: [ { ty: "lim (n ↦ s(n)) = L" } ],
                    conclusion: { ty: "(n ↦ s(n)) is Cauchy" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" } ],
                    variables: [ { name: "C", ty: "ℝ" } ],
                    hypotheses: [ { ty: "(n ↦ s(n)) is Cauchy" } ],
                    conclusion: { ty: "(n ↦ C·s(n)) is Cauchy" },
                },
                {
                    parameters: [ { name: "s", ty: "ℕ → ℝ" }, { name: "t", ty: "ℕ → ℝ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(n ↦ s(n)) is Cauchy" }, { ty: "(n ↦ t(n)) is Cauchy" } ],
                    conclusion: { ty: "(n ↦ s(n)+t(n)) is Cauchy" },
                },
                { // This is not exactly a subsequence, but it's the hypothesis we need directly, and it's weaker.
                    parameters: [ { name: "s", ty: "ℕ → ℝ" }, { name: "r", ty: "ℕ → ℕ" } ],
                    variables: [ ],
                    hypotheses: [ { ty: "(n ↦ s(n)) is Cauchy" }, { ty: "∀n∈ℕ,(n<r(n))" } ],
                    conclusion: { ty: "(n ↦ s(r(n))) is Cauchy" },
                },
            ],
          },
      ],
    },
]

// Take an object that may have extra fields and strip out everything but the intrinsic properties of a level, so that we can JSON.stringify it and use it as a key into localStorage or CouchDB.
// What a level is stored under: the statement it asks you to prove, and nothing about where it sits
// in the game.  Completions, saved proofs, grade records and test fixtures are all keyed by this, so
// levels can be added, moved or renumbered without anybody losing progress.
export function saveable(level) {
    return {
        parameters: level.parameters,
        variables: level.variables,
        hypotheses: level.hypotheses,
        conclusion: level.conclusion,
    };
}

// DEPRECATED.  What a level was stored under before its statement was written differently -- the
// prefix minus went from ∸ to − in April 2025, the divisibility and congruence levels were
// restated with the ∣ and ≡ notations in September 2026, multiplication went from * to · the
// same month, and quantifying over the naturals below n went from ∀k∈[n] to ∀k<n in November
// 2026 -- for the levels that carry a `saveable` block above.  Records written before a
// change are still filed under the statement it replaced, so the client copies them to the current
// key when it finds them (migrateLegacyRecords in main.js); nothing else consults them.
//
// A level restated twice lists both of its old statements, so give `saveable` an array in that
// case; a single statement (the common case) may be written on its own.
//
// Once every student has opened the game since a change shipped, that change's `saveable` entries
// can be deleted -- and once none are left, so can this function and the migration.
export function legacySaveables(level) {
    if(!level.saveable) { return []; }
    const old = Array.isArray(level.saveable) ? level.saveable : [ level.saveable ];
    return old.map(function (s) {
        return {
            parameters: s.parameters,
            variables: s.variables,
            hypotheses: s.hypotheses,
            conclusion: s.conclusion,
        };
    });
}
