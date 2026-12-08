open Bwd
open Util
open Core
open Reporter
open Parser
open Notation
open Postprocess
open Raw
open Print
open PPrint

let locate_opt = Asai.Range.locate_opt

open Js_of_ocaml
open Objects

let carp str = Js_of_ocaml.Console.console##log (Js.string str)

(* Olorin is designed to look to the user like first-order logic.  This file sets up the definitions and notations to maintain that illusion.  Here is Narya code that defines the basic operations of first-order logic, using untruncated propositions-as-types.  This will be the startup code.  We define implication, negation, and universal quantification to be records rather than simple function-types so that we can distinguish them (e.g. so that the prove-if-then rule can't also be used to prove-forall) and given them distinct notations.  Every quantifier carries a condition on the variable it binds, alongside the variable itself: the one defining the set it quantifies over, for the sets that aren't types of their own (see forallpos below), and the trivial ⊤ for a plain ∀ or ∃, which ranges over a whole type.  That way all the quantifiers have the same shape, with the same field or constructor, so one block works for all of them.  Definitions that can't be checked here, because they depend on something that install_notations sets up (such as the subtyping relations between the number types), go in secondary_startup at the bottom of this file instead.  *)

let startup =
  "def land (P Q : Type) : Type ≔ sig ( fst : P, snd : Q )
def lor (P Q : Type) : Type ≔ data [ left. (_ : P) | right. (_ : Q) ]
def imp (P Q : Type) : Type ≔ sig ( implies : P → Q )
def iff (P Q : Type) : Type ≔ sig ( ltor : P → Q, rtol : Q → P )
def ⊤ : Type ≔ sig ( )
def ⊥ : Type ≔ data [ ]
def neg (P : Type) : Type ≔ sig ( negation : P → ⊥ )
def contradict (P : Type) (p : P) (np : neg P) : ⊥ ≔ np .negation p
def forall (A : Type) (P : A → Type) : Type ≔ sig ( forall : (x : A) → ⊤ → P x )
def exists (A : Type) (P : A → Type) : Type ≔ data [ exists. (element : A) (condition : ⊤) (property : P element) ]
def prod (A B : Type) : Type ≔ sig ( fst : A, snd : B )
def coprod (A B : Type) : Type ≔ data [ left. (_:A) | right. (_:B) ]
axiom negneg (P : Type) : neg (neg P) → P
axiom lem (P : Type) : lor P (neg P)

axiom eq (A : Type) (x y : A) : Type
def neq (A : Type) (x y : A) : Type ≔ sig ( negation : eq A x y → ⊥ )
axiom Nil_eqs : Type
axiom nil_eqs : Nil_eqs
{` The type of a list of hypotheses records their statements and nothing else, which is all the
algebra oracle reads from it.  It mustn't mention the proofs or the rest of the list itself: the
type of the rest mentions the rest of *that*, and so on, so a type with both the rest and its type
in it doubles in size with each hypothesis. `}
axiom Cons_eqs (x_eq_y : Type) (rest : Type) : Type
axiom cons_eqs (x_eq_y : Type) (H : x_eq_y) (rest : Type) (r : rest) : Cons_eqs x_eq_y rest
axiom oracle (A : Type) (x : A) (C : Type) : C
axiom oracle_plus (A : Type) (x : A) (C : Type) : C
axiom oracle_neq (A : Type) (x : A) (C : Type) : C
{` The same three blocks as classical ones, which read ¬¬P(x) in a hypothesis as P(x) (see
oracle_constant in oracle.ml). `}
axiom oracle_classical (A : Type) (x : A) (C : Type) : C
axiom oracle_plus_classical (A : Type) (x : A) (C : Type) : C
axiom oracle_neq_classical (A : Type) (x : A) (C : Type) : C

def existsunique (A : Type) (P : A → Type) : Type ≔ data [
| existsunique. (element : A) (property : P element) (unique : forall A (x ↦ imp (P x) (eq A x element))) ]

{` The ordering is asserted separately on each number system, rather than once for every type at
all.  A < that made sense at any type would be an axiom with no laws of its own, and reading one as
an order -- which is what an algebra block does -- would then credit a proof with a transitivity
that nothing gives it.  Equality is different: = is genuine equality wherever it is written, so it
stays a single relation on every type. `}

{` The naturals have every operation that doesn't take one outside them: what they lack is
subtraction and negation, which are what make a ring, and division and square roots, which they
lack for the same reasons ℤ does.  A difference of naturals is an integer and reads as one, since
ℕ ≤ ℤ. `}
def ℕ : Type ≔ data [ zero. | suc. (_:ℕ) ]
axiom ℕ.plus : ℕ → ℕ → ℕ
axiom ℕ.times : ℕ → ℕ → ℕ
axiom ℕ.pow : ℕ → ℕ → ℕ
axiom ℕ.square : ℕ → ℕ
axiom ℕ.cube : ℕ → ℕ
axiom ℕ.fourth : ℕ → ℕ
axiom ℕ.integral (x y : ℕ) : eq ℕ (ℕ.times x y) 0 → lor (eq ℕ x 0) (eq ℕ y 0)
axiom ℕ.abs : ℕ → ℕ
axiom ℕ.min : ℕ → ℕ → ℕ
axiom ℕ.max : ℕ → ℕ → ℕ
axiom ℕ.lt : ℕ → ℕ → Type
def ℕ.le (x y : ℕ) : Type ≔ data [ left. (_ : ℕ.lt x y) | right. (_ : eq ℕ x y) ]
def ℕ.gt (x y : ℕ) : Type ≔ ℕ.lt y x
def ℕ.ge (x y : ℕ) : Type ≔ ℕ.le y x
axiom ℕ.deceq (x y : ℕ) : lor (eq ℕ x y) (neq ℕ x y)
axiom ℕ.tord (x y : ℕ) : lor (ℕ.le x y) (ℕ.gt x y)
axiom ℕ.cases (P : Type) (n : ℕ) (pz : eq ℕ n 0 → P) (ps : (k : ℕ) → eq ℕ n (ℕ.plus k 1) → P) : P

def ℤ : Type ≔ data [ zero. | suc. (_:ℤ) ]
axiom ℤ.plus : ℤ → ℤ → ℤ
axiom ℤ.minus : ℤ → ℤ → ℤ
axiom ℤ.times : ℤ → ℤ → ℤ
axiom ℤ.pow : ℤ → ℕ → ℤ
axiom ℤ.negate : ℤ → ℤ
axiom ℤ.square : ℤ → ℤ
axiom ℤ.cube : ℤ → ℤ
axiom ℤ.fourth : ℤ → ℤ

axiom ℤ.integral (x y : ℤ) : eq ℤ (ℤ.times x y) 0 → lor (eq ℤ x 0) (eq ℤ y 0)
axiom ℤ.abs : ℤ → ℤ
axiom ℤ.min : ℤ → ℤ → ℤ
axiom ℤ.max : ℤ → ℤ → ℤ
axiom ℤ.lt : ℤ → ℤ → Type
def ℤ.le (x y : ℤ) : Type ≔ data [ left. (_ : ℤ.lt x y) | right. (_ : eq ℤ x y) ]
def ℤ.gt (x y : ℤ) : Type ≔ ℤ.lt y x
def ℤ.ge (x y : ℤ) : Type ≔ ℤ.le y x
axiom ℤ.deceq (x y : ℤ) : lor (eq ℤ x y) (neq ℤ x y)
axiom ℤ.tord (x y : ℤ) : lor (ℤ.le x y) (ℤ.gt x y)

axiom mod : ℤ → ℕ → ℤ
notation(1) a \"mod\" n ≔ mod a n

def ℚ : Type ≔ data [ zero. | suc. (_:ℚ) ]
axiom ℚ.plus : ℚ → ℚ → ℚ
axiom ℚ.minus : ℚ → ℚ → ℚ
axiom ℚ.times : ℚ → ℚ → ℚ
axiom ℚ.divide : ℚ → ℚ → ℚ
axiom ℚ.pow : ℚ → ℤ → ℚ
axiom ℚ.negate : ℚ → ℚ
axiom ℚ.square : ℚ → ℚ
axiom ℚ.cube : ℚ → ℚ
axiom ℚ.fourth : ℚ → ℚ

axiom ℚ.integral (x y : ℚ) : eq ℚ (ℚ.times x y) 0 → lor (eq ℚ x 0) (eq ℚ y 0)
axiom ℚ.abs : ℚ → ℚ
axiom ℚ.min : ℚ → ℚ → ℚ
axiom ℚ.max : ℚ → ℚ → ℚ
axiom ℚ.lt : ℚ → ℚ → Type
def ℚ.le (x y : ℚ) : Type ≔ data [ left. (_ : ℚ.lt x y) | right. (_ : eq ℚ x y) ]
def ℚ.gt (x y : ℚ) : Type ≔ ℚ.lt y x
def ℚ.ge (x y : ℚ) : Type ≔ ℚ.le y x
axiom ℚ.deceq (x y : ℚ) : lor (eq ℚ x y) (neq ℚ x y)
axiom ℚ.tord (x y : ℚ) : lor (ℚ.le x y) (ℚ.gt x y)

def ℝ : Type ≔ data [ zero. | suc. (_:ℝ) ]
axiom ℝ.plus : ℝ → ℝ → ℝ
axiom ℝ.minus : ℝ → ℝ → ℝ
axiom ℝ.times : ℝ → ℝ → ℝ
axiom ℝ.divide : ℝ → ℝ → ℝ
axiom ℝ.pow : ℝ → ℚ → ℝ
axiom ℝ.negate : ℝ → ℝ
axiom ℝ.square : ℝ → ℝ
axiom ℝ.cube : ℝ → ℝ
axiom ℝ.fourth : ℝ → ℝ

axiom ℝ.integral (x y : ℝ) : eq ℝ (ℝ.times x y) 0 → lor (eq ℝ x 0) (eq ℝ y 0)
axiom ℝ.abs : ℝ → ℝ
axiom ℝ.min : ℝ → ℝ → ℝ
axiom ℝ.max : ℝ → ℝ → ℝ
axiom ℝ.lt : ℝ → ℝ → Type
def ℝ.le (x y : ℝ) : Type ≔ data [ left. (_ : ℝ.lt x y) | right. (_ : eq ℝ x y) ]
def ℝ.gt (x y : ℝ) : Type ≔ ℝ.lt y x
def ℝ.ge (x y : ℝ) : Type ≔ ℝ.le y x
axiom ℝ.deceq (x y : ℝ) : lor (eq ℝ x y) (neq ℝ x y)
axiom ℝ.tord (x y : ℝ) : lor (ℝ.le x y) (ℝ.gt x y)
axiom ℝ.sqrt : ℝ → ℝ

def 𝕊 : Type ≔ data [ zero. | suc. (_:𝕊) | omega. ]
axiom 𝕊.plus : 𝕊 → 𝕊 → 𝕊
axiom 𝕊.minus : 𝕊 → 𝕊 → 𝕊
axiom 𝕊.times : 𝕊 → 𝕊 → 𝕊
axiom 𝕊.divide : 𝕊 → 𝕊 → 𝕊
axiom 𝕊.pow : 𝕊 → ℚ → 𝕊
axiom 𝕊.negate : 𝕊 → 𝕊
axiom 𝕊.square : 𝕊 → 𝕊
axiom 𝕊.cube : 𝕊 → 𝕊
axiom 𝕊.fourth : 𝕊 → 𝕊

notation \"ω\" ≔ omega.

axiom 𝕊.integral (x y : 𝕊) : eq 𝕊 (𝕊.times x y) 0 → lor (eq 𝕊 x 0) (eq 𝕊 y 0)
axiom 𝕊.abs : 𝕊 → 𝕊
axiom 𝕊.min : 𝕊 → 𝕊 → 𝕊
axiom 𝕊.max : 𝕊 → 𝕊 → 𝕊
axiom 𝕊.lt : 𝕊 → 𝕊 → Type
def 𝕊.le (x y : 𝕊) : Type ≔ data [ left. (_ : 𝕊.lt x y) | right. (_ : eq 𝕊 x y) ]
def 𝕊.gt (x y : 𝕊) : Type ≔ 𝕊.lt y x
def 𝕊.ge (x y : 𝕊) : Type ≔ 𝕊.le y x
axiom 𝕊.deceq (x y : 𝕊) : lor (eq 𝕊 x y) (neq 𝕊 x y)
axiom 𝕊.tord (x y : 𝕊) : lor (𝕊.le x y) (𝕊.gt x y)
axiom 𝕊.sqrt : 𝕊 → 𝕊

{` Quantification over the positive reals.  R+ is not a type of its own -- it is a token of the
notations for its quantifiers -- so these get constants of their own, taking only the predicate.
Their field and constructor are those of the plain quantifiers, with the defining condition 0<x in
place of the trivial one, so the quantifier blocks work on them unchanged and put it on their
condition port. `}
def forallpos (P : ℝ → Type) : Type ≔ sig ( forall : (x : ℝ) → ℝ.lt 0 x → P x )
def existspos (P : ℝ → Type) : Type ≔ data [ exists. (element : ℝ) (condition : ℝ.lt 0 element) (property : P element) ]

{` Likewise quantification over the whole numbers below some n, written ∀x<n, which n is written
out of and so is a parameter of these definitions as well as of their notations.  Their elements
are naturals, cut down by (x<n) alone: being a natural is already being at least 0, and says so to
an algebra block without being carried around as half of the condition. `}
def forallbelow (n : ℕ) (P : ℕ → Type) : Type ≔ sig ( forall : (x : ℕ) → ℕ.lt x n → P x )
def existsbelow (n : ℕ) (P : ℕ → Type) : Type ≔ data [ exists. (element : ℕ) (condition : ℕ.lt element n) (property : P element) ]

axiom ℕ.induction (P : ℕ → Type) (step : (n : ℕ) (IH : forallbelow n (k ↦ P k)) → P n) : forall ℕ P

def divisible (a b : ℤ) : Type ≔ exists ℤ (k ↦ eq ℤ b (ℤ.times k a))
def congruent (a b n : ℤ) : Type ≔ exists ℤ (k ↦ eq ℤ (ℤ.minus a b) (ℤ.times k n))

def seqconv (s : ℕ → ℝ) (L : ℝ) : Type ≔
  forallpos (ε ↦ exists ℕ (N ↦ forall ℕ (n ↦ imp (ℕ.le N n) (ℝ.lt (ℝ.abs (ℝ.minus (s n) L)) ε))))
notation(0) \"lim\" s \"=\" L ≔ seqconv s L

def seqcauchy (s : ℕ → ℝ) : Type ≔
  forallpos (ε ↦ exists ℕ (N ↦ forall ℕ (m ↦ forall ℕ (n ↦ imp (land (ℕ.le N m) (ℕ.le N n)) (ℝ.lt (ℝ.abs (ℝ.minus (s m) (s n))) ε)))))
notation(0) s \"is\" \"Cauchy\" ≔ seqcauchy s

def seqdiv_posinf (s : ℕ → ℝ) : Type ≔
  forall ℝ (M ↦ exists ℕ (N ↦ forall ℕ (n ↦ imp (ℕ.le N n) (ℝ.ge (s n) M))))
notation \"lim\" s \"↗∞\" ≔ seqdiv_posinf s

def injective (A B : Type) (f : A → B) : Type ≔ forall A (x₁ ↦ forall A (x₂ ↦ imp (eq B (f(x₁)) (f(x₂))) (eq A x₁ x₂)))
def surjective (A B : Type) (f : A → B) : Type ≔ forall B (y ↦ exists A (x ↦ eq B (f(x)) y))
def bijective (A B : Type) (f : A → B) : Type ≔ forall B (y ↦ existsunique A (x ↦ eq B (f(x)) y))

notation(0) f \"injects\" A \"into\" B ≔ injective A B f
notation(0) f \"surjects\" A \"onto\" B ≔ surjective A B f
notation(0) f \"bijects\" A \"to\" B ≔ bijective A B f
"

(* Raw.App now takes a *check* function and an *optional* check argument; these helpers build an
   explicit application of a synthesizing head to a list of explicit (always-present) arguments. *)
let some_arg (c : 'a Raw.check located) : 'a Raw.check option located =
  locate_opt c.loc (Some c.value)

let rec apps (fn : 'a Raw.check located) (args : 'a Raw.check located list) : 'a Raw.check located =
  match args with
  | [] -> fn
  | a :: args ->
      apps (locate_opt fn.loc (Synth (App (fn, some_arg a, locate_opt None `Explicit)))) args

(* Apply a synthesizing head to one explicit check argument, yielding a synth (for SFirst lists). *)
let sapp (fn : 'a Raw.synth located) (arg : 'a Raw.check located) : 'a Raw.synth =
  App (locate_opt fn.loc (Synth fn.value), some_arg arg, locate_opt None `Explicit)

(* A normal, explicit, non-cube lambda over a single variable. *)
let normal_lam name body =
  Lam { name; cube = locate_opt None `Normal; implicit = `Explicit; dom = None; body }

let get_const parts = Scope.lookup parts <||> String.concat "." parts ^ " not found"

let get_root c =
  match Bwd.of_list (Scope.name_of c) with
  | Snoc (_, root) -> root
  | Emp -> raise (Jserror "no name parts")

(* Now we define notations for them.  The propositional connectives could be defined with Narya's built-in notation command, except that we want to have no space around the operator symbols, so we define them custom here.  The quantifiers have to be defined custom because Narya's built-in notation command doesn't yet handle variable-binding notations.  Since we don't have the corresponding constants at compile-time, we hack by looking them up in the Scope at run-time; this depends on using the same names below and above in the startup code.  *)

let onechar_ops =
  let open Token in
  [|
    (0xAC, Ident [ "¬" ]);
    (0x2227, Ident [ "∧" ]);
    (0x2228, Ident [ "∨" ]);
    (0x21D2, Ident [ "⇒" ]);
    (0x21D4, Ident [ "⇔" ]);
    (0x2200, Ident [ "∀" ]);
    (0x2203, Ident [ "∃" ]);
    (0x2208, Ident [ "∈" ]);
    (0xD7, Ident [ "×" ]);
    (0x2294, Ident [ "⊔" ]);
    (0x22A5, Ident [ "⊥" ]);
    (0x22A4, Ident [ "⊤" ]);
    (0x2212, Ident [ "−" ]);
    (0xB7, Ident [ "·" ]);
    (0x221A, Ident [ "√" ]);
    (0x2260, Ident [ "≠" ]);
    (0xB2, Ident [ "²" ]);
    (0xB3, Ident [ "³" ]);
    (0x2074, Ident [ "⁴" ]);
    (0x2223, Ident [ "∣" ]);
    (0x2261, Ident [ "≡" ]);
    (0x2264, Ident [ "≤" ]);
    (0x2265, Ident [ "≥" ]);
    (0x223C, Ident [ "∼" ]);
    (0x2248, Ident [ "≈" ]);
  |]

type (_, _, _) identity +=
  | Forall : (closed, No.zero, No.strict opn) identity
  | Exists : (closed, No.zero, No.strict opn) identity
  | ExistsUnique : (closed, No.zero, No.strict opn) identity
  | ForallPos : (closed, No.zero, No.strict opn) identity
  | ExistsPos : (closed, No.zero, No.strict opn) identity
  | ForallBelow : (closed, No.zero, No.strict opn) identity
  | ExistsBelow : (closed, No.zero, No.strict opn) identity
  | And : (No.strict opn, No.zero, No.strict opn) identity
  | Or : (No.strict opn, No.zero, No.strict opn) identity
  | Imp : (No.strict opn, No.zero, No.strict opn) identity
  | Iff : (No.strict opn, No.zero, No.strict opn) identity
  | (* We want these to bind tighter than → which is 0 *)
      Prod :
      (No.strict opn, No.one_half, No.strict opn) identity
  | Coprod : (No.strict opn, No.one_half, No.strict opn) identity
  | Neg : (closed, No.one, No.strict opn) identity
  | Equals : (No.strict opn, No.zero, No.strict opn) identity
  | Lt : (No.strict opn, No.zero, No.strict opn) identity
  | Gt : (No.strict opn, No.zero, No.strict opn) identity
  | Le : (No.strict opn, No.zero, No.strict opn) identity
  | Ge : (No.strict opn, No.zero, No.strict opn) identity
  | Neq : (No.strict opn, No.zero, No.strict opn) identity
  | Plus : (No.nonstrict opn, No.two, No.strict opn) identity
  | Minus : (No.nonstrict opn, No.two, No.strict opn) identity
  | Times : (No.nonstrict opn, No.three, No.strict opn) identity
  | Div : (No.nonstrict opn, No.three, No.strict opn) identity
  | Negate : (closed, No.three, No.nonstrict opn) identity
  | Sqrt : (closed, No.four, No.nonstrict opn) identity
  | Abs : (closed, No.plus_omega, closed) identity
  | Min : (closed, No.plus_omega, closed) identity
  | Max : (closed, No.plus_omega, closed) identity
  | Pow : (No.nonstrict opn, No.four, No.strict opn) identity
  | Square : (No.strict opn, No.four, closed) identity
  | Cube : (No.strict opn, No.four, closed) identity
  | Fourth : (No.strict opn, No.four, closed) identity
  | Divisible : (No.strict opn, No.zero, No.strict opn) identity
  | Congruent : (No.strict opn, No.zero, closed) identity

let forall : (closed, No.zero, No.strict opn) notation = (Forall, Prefix No.zero)
let exists : (closed, No.zero, No.strict opn) notation = (Exists, Prefix No.zero)
let existsunique : (closed, No.zero, No.strict opn) notation = (ExistsUnique, Prefix No.zero)
let andn : (No.strict opn, No.zero, No.strict opn) notation = (And, Infix No.zero)
let orn : (No.strict opn, No.zero, No.strict opn) notation = (Or, Infix No.zero)
let imp : (No.strict opn, No.zero, No.strict opn) notation = (Imp, Infix No.zero)
let iff : (No.strict opn, No.zero, No.strict opn) notation = (Iff, Infix No.zero)
let neg : (closed, No.one, No.strict opn) notation = (Neg, Prefix No.one)
let prod : (No.strict opn, No.one_half, No.strict opn) notation = (Prod, Infix No.one_half)
let coprod : (No.strict opn, No.one_half, No.strict opn) notation = (Coprod, Infix No.one_half)
let forallpos : (closed, No.zero, No.strict opn) notation = (ForallPos, Prefix No.zero)
let existspos : (closed, No.zero, No.strict opn) notation = (ExistsPos, Prefix No.zero)
let forallbelow : (closed, No.zero, No.strict opn) notation = (ForallBelow, Prefix No.zero)
let existsbelow : (closed, No.zero, No.strict opn) notation = (ExistsBelow, Prefix No.zero)

let quantifiers =
  [
    ("∀", [ Token.Ident [ "∀" ] ], forall, "forall");
    ("∃", [ Ident [ "∃" ] ], exists, "exists");
    ("∃!", [ Ident [ "∃" ]; Op "!" ], existsunique, "existsunique");
  ]

(* The set a quantifier ranges over is normally written out after ∈ as a term.  But some sets that
   are worth quantifying over aren't types of their own: the positive reals, and the whole numbers
   below n.  These are written as part of the notation instead, and each has a constant of its own
   whose field or constructor -- the same one as the plain quantifier's -- carries the condition
   defining the set, 0<x or x<n, where the plain quantifier's carries the trivial ⊤.

   The positive reals are a bare token after ∈, as in ∀x∈ℝ₊.  The whole numbers below n are a
   bound on the variable in place of the ∈, as in ∀x<n -- the bounded quantifiers of arithmetic,
   with the naturals they range over left implicit -- and the bound is handed to the constant as a
   first argument.

   DEPRECATED: ∀x∈[n] is how the whole numbers below n used to be written, and it still parses (to
   the same thing, printed the new way), so that a proof saved with it in a typed box or a wire
   label still reads.  Once every student has opened the game since the change, `legacy` can go. *)
type special_set =
  | Bare of Token.t
  | Bounded of { rel : Token.t; legacy : (Token.t * Token.t) option }

let posreals = Bare (Token.Ident [ "ℝ₊" ])
let below = Bounded { rel = Token.Op "<"; legacy = Some (Token.LBracket, Token.RBracket) }

let specialquantifiers =
  [
    ("∀", forallpos, "forallpos", posreals);
    ("∃", existspos, "existspos", posreals);
    ("∀", forallbelow, "forallbelow", below);
    ("∃", existsbelow, "existsbelow", below);
  ]

(* The identifier-like tokens those notations reserve, which therefore can't be variable names.
   Bounds are written with relation symbols, which are never identifiers to begin with. *)
let special_set_idents =
  List.filter_map
    (fun (_, _, _, set) ->
      match set with
      | Bare tok -> Some tok
      | Bounded _ -> None)
    specialquantifiers

let equals : (No.strict opn, No.zero, No.strict opn) notation = (Equals, Infix No.zero)
let lt : (No.strict opn, No.zero, No.strict opn) notation = (Lt, Infix No.zero)
let gt : (No.strict opn, No.zero, No.strict opn) notation = (Gt, Infix No.zero)
let le : (No.strict opn, No.zero, No.strict opn) notation = (Le, Infix No.zero)
let ge : (No.strict opn, No.zero, No.strict opn) notation = (Ge, Infix No.zero)
let neq : (No.strict opn, No.zero, No.strict opn) notation = (Neq, Infix No.zero)
let plus : (No.nonstrict opn, No.two, No.strict opn) notation = (Plus, Infixl No.two)
let minus : (No.nonstrict opn, No.two, No.strict opn) notation = (Minus, Infixl No.two)
let times : (No.nonstrict opn, No.three, No.strict opn) notation = (Times, Infixl No.three)
let div : (No.nonstrict opn, No.three, No.strict opn) notation = (Div, Infixl No.three)
let pow : (No.nonstrict opn, No.four, No.strict opn) notation = (Pow, Infixl No.four)
let negate : (closed, No.three, No.nonstrict opn) notation = (Negate, Prefixr No.three)

(* Tighter than · and −, so "√x·y" is (√x)·y, but loose enough to reach over a power or a
   superscript, so "√x²" is √(x²) as the radical sign's bar would have it. *)
let sqrtn : (closed, No.four, No.nonstrict opn) notation = (Sqrt, Prefixr No.four)

(* All three are outfix -- closed at both ends -- so they need no tightness of their own.  ∣x∣
   borrows the ∣ of divisibility: an infix notation that is a prefix of an outfix one is allowed to
   be ambiguous with it, and parsing resolves in favour of the infix, which is the reading that
   can't be recovered with parentheses. *)
let absn : (closed, No.plus_omega, closed) notation = (Abs, Outfix)
let minn : (closed, No.plus_omega, closed) notation = (Min, Outfix)
let maxn : (closed, No.plus_omega, closed) notation = (Max, Outfix)
let square : (No.strict opn, No.four, closed) notation = (Square, Postfix No.four)
let cube : (No.strict opn, No.four, closed) notation = (Cube, Postfix No.four)
let fourth : (No.strict opn, No.four, closed) notation = (Fourth, Postfix No.four)
let divisible : (No.strict opn, No.zero, No.strict opn) notation = (Divisible, Infix No.zero)
let congruent : (No.strict opn, No.zero, closed) notation = (Congruent, Postfix No.zero)

type infix = Wrap_infix : (No.strict opn, 'tight, No.strict opn) notation -> infix

let binops =
  [
    ("∧", Wrap_infix andn, [ "land" ]);
    ("∨", Wrap_infix orn, [ "lor" ]);
    ("⇒", Wrap_infix imp, [ "imp" ]);
    ("⇔", Wrap_infix iff, [ "iff" ]);
    ("×", Wrap_infix prod, [ "prod" ]);
    ("⊔", Wrap_infix coprod, [ "coprod" ]);
  ]

type infixl = Wrap_infixl : (No.nonstrict opn, 'tight, No.strict opn) notation -> infixl

(* The number systems an operation can be asked for, smallest first, since that is the order the
   notations try them in.  Each list is the systems the operation doesn't take you out of:
   subtraction and negation start at ℤ, where there is a ring; division at ℚ, where there is a
   field; square roots at ℝ.  Everything else -- addition, multiplication, powers, sizes, the
   smaller and larger of two, the ordering -- goes all the way down to the naturals. *)
let numbers = [ "ℕ"; "ℤ"; "ℚ"; "ℝ"; "𝕊" ]
let rings = [ "ℤ"; "ℚ"; "ℝ"; "𝕊" ]
let fields = [ "ℚ"; "ℝ"; "𝕊" ]

(* ℤ and ℚ aren't closed under square roots, so √ lands in the reals however it starts out. *)
let reals = [ "ℝ"; "𝕊" ]

let algebra =
  [
    ("+", [ Token.Op "+" ], Token.Op "+", Token.Op "+", Wrap_infixl plus, [ "plus" ], numbers);
    ("−", [ Ident [ "−" ]; Op "-" ], Ident [ "−" ], Op "-", Wrap_infixl minus, [ "minus" ], rings);
    ("·", [ Ident [ "·" ]; Op "*" ], Ident [ "·" ], Op "*", Wrap_infixl times, [ "times" ], numbers);
    ("/", [ Op "/" ], Op "/", Op "/", Wrap_infixl div, [ "divide" ], fields);
    ("^", [ Op "**"; Op "^" ], Op "^", Op "^", Wrap_infixl pow, [ "pow" ], numbers);
  ]

let powers =
  [
    ("²", Token.Ident [ "²" ], Token.Ident [ "^2" ], square, [ "square" ]);
    ("³", Token.Ident [ "³" ], Token.Ident [ "^3" ], cube, [ "cube" ]);
    ("⁴", Token.Ident [ "⁴" ], Token.Ident [ "^4" ], fourth, [ "fourth" ]);
  ]

let rec get_abs quant (body : wrapped_parse) : string option * wrapped_parse =
  match body with
  | Wrap { value = Notn ((Parens, _), n); _ } -> (
      match args n with
      | [ Token (LParen, _); Term body; Token (RParen, _) ] -> get_abs quant (Wrap body)
      | _ -> Builtins.invalid quant)
  | Wrap { value = Notn ((Builtins.Abs, _), n); _ } -> (
      match args n with
      | [ Term { value = Ident ([ x ], _); _ }; Token (Mapsto, _); Term body ] -> (
          match body.value with
          | Notn ((Exists, _), _)
          | Notn ((Forall, _), _)
          | Notn ((ExistsPos, _), _)
          | Notn ((ForallPos, _), _)
          | Notn ((ExistsBelow, _), _)
          | Notn ((ForallBelow, _), _)
          | Notn ((Neg, _), _) -> (Some x, Wrap body)
          | Notn _ -> (Some x, Wrap (Unparse.parenthesize body))
          | _ -> (Some x, Wrap body))
      | _ -> Builtins.invalid quant)
  | _ -> fatal (Anomaly ("unexpected eta-contracted argument for quantifier " ^ quant))

let pp_op opname obs =
  match obs with
  | [ Term x; Token (op, (wsop, _)); Term y ] ->
      let px, wsx = pp_term x in
      let py, wsy = pp_term y in
      (px ^^ pp_ws `None wsx ^^ Token.pp op ^^ pp_ws `None wsop ^^ py, wsy)
  | _ -> Builtins.invalid opname

(* This is a little tricky because the unparser doesn't know about binding notations (yet), so it sees only two arguments and produces (a parse tree representation of) something like "∃ A (x ↦ P x)" rather than the desired "∃x∈A,P x".  But we also try to support reformatting parse trees produced by parsing the latter. *)
let pp_quant qname obs =
  let rec getstarts = function
    | Token (tok, (wstok, _)) :: obs ->
        let start, obs = getstarts obs in
        (Token.pp tok ^^ pp_ws `None wstok ^^ start, obs)
    | obs -> (empty, obs) in
  let start, obs = getstarts obs in
  let x, wsin, ty, wscomma, Wrap body =
    match obs with
    | [ Term ty; Token (Op ",", (wscomma, _)); Term body ] ->
        let x, body = get_abs qname (Wrap body) in
        (x, [], Wrap ty, wscomma, body)
    | [ Term x; Token (Ident [ "∈" ], (wsin, _)); Term ty; Token (Op ",", (wscomma, _)); Term body ]
      -> (Builtins.get_var x, wsin, Wrap ty, wscomma, Wrap body)
    | _ -> Builtins.invalid qname in
  let pbody, wsbody = pp_term body in
  ( start
    ^^ pp_var x
    ^^ Token.pp (Ident [ "∈" ])
    ^^ pp_ws `None wsin
    ^^ pp_complete_term ty `None
    ^^ Token.pp (Op ",")
    ^^ pp_ws `None wscomma
    ^^ pbody,
    wsbody )

(* A quantifier over a special set prints the same way, except for how that set is written.  As for
   pp_quant, the unparser doesn't know about binding notations and hands us "∀,(x ↦ P x)" -- the
   bound variable still inside a lambda, and any bound the set has as an argument in front --
   while parsing produces the notation's own tokens; we accept both shapes.  A bounded quantifier
   parsed from the deprecated ∀x∈[n] prints as ∀x<n, like any other. *)
let pp_specialquant qname set obs =
  let quant, wsquant, x, pset, wscomma, Wrap body =
    (* What comes between the variable and the comma: ∈ and the set, or the bound. *)
    let bare wsin wsset =
      match set with
      | Bare tok ->
          Token.pp (Ident [ "∈" ]) ^^ pp_ws `None wsin ^^ Token.pp tok ^^ pp_ws `None wsset
      | Bounded _ -> Builtins.invalid qname in
    let bounded wsrel bound wsbound =
      match set with
      | Bounded { rel; _ } ->
          Token.pp rel ^^ pp_ws `None wsrel ^^ pp_complete_term bound `None ^^ pp_ws `None wsbound
      | Bare _ -> Builtins.invalid qname in
    match (set, obs) with
    (* Unparsed: a bare set has no argument in front of the predicate, a bounded one has its
       bound there. *)
    | Bare _, [ Token (quant, (wsquant, _)); Token (Op ",", (wscomma, _)); Term body ] ->
        let x, body = get_abs qname (Wrap body) in
        (quant, wsquant, x, bare [] [], wscomma, body)
    | ( Bounded _,
        [ Token (quant, (wsquant, _)); Term bound; Token (Op ",", (wscomma, _)); Term body ] ) ->
        let x, body = get_abs qname (Wrap body) in
        (quant, wsquant, x, bounded [] (Wrap bound) [], wscomma, body)
    (* Parsed *)
    | ( Bare _,
        [
          Token (quant, (wsquant, _));
          Term x;
          Token (Ident [ "∈" ], (wsin, _));
          Token (_, (wsset, _));
          Token (Op ",", (wscomma, _));
          Term body;
        ] ) -> (quant, wsquant, Builtins.get_var x, bare wsin wsset, wscomma, Wrap body)
    | ( Bounded _,
        [
          Token (quant, (wsquant, _));
          Term x;
          Token (_, (wsrel, _));
          Term bound;
          Token (Op ",", (wscomma, _));
          Term body;
        ] ) ->
        (quant, wsquant, Builtins.get_var x, bounded wsrel (Wrap bound) [], wscomma, Wrap body)
    (* DEPRECATED: ∀x∈[n]. *)
    | ( Bounded _,
        [
          Token (quant, (wsquant, _));
          Term x;
          Token (Ident [ "∈" ], (wsin, _));
          Token (_, _);
          Term bound;
          Token (_, (wsrb, _));
          Token (Op ",", (wscomma, _));
          Term body;
        ] ) ->
        (quant, wsquant, Builtins.get_var x, bounded wsin (Wrap bound) wsrb, wscomma, Wrap body)
    | _ -> Builtins.invalid qname in
  let pbody, wsbody = pp_term body in
  ( Token.pp quant
    ^^ pp_ws `None wsquant
    ^^ pp_var x
    ^^ pset
    ^^ Token.pp (Op ",")
    ^^ pp_ws `None wscomma
    ^^ pbody,
    wsbody )

let () =
  List.iter
    (fun (name, Wrap_infix onotn, ostr) ->
      make onotn
        {
          name;
          tree = Open_entry (eop (Ident [ name ]) (done_open onotn));
          processor =
            (fun ctx obs loc ->
              match obs with
              | [ Term x; Token _; Term y ] ->
                  let x, y = (process ctx x, process ctx y) in
                  let oconst = get_const ostr in
                  apps (locate_opt loc (Synth (Const oconst))) [ x; y ]
              | _ -> Builtins.invalid name);
          print_term = Some (pp_op name);
          print_case = None;
          pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern name));
          is_case = (fun _ -> false);
        })
    binops;
  make neg
    {
      name = "¬";
      tree = Closed_entry (eop (Ident [ "¬" ]) (Done_closed neg));
      processor =
        (fun ctx obs loc ->
          match obs with
          | [ Token _; Term x ] ->
              let x = process ctx x in
              let nconst = get_const [ "neg" ] in
              apps (locate_opt loc (Synth (Const nconst))) [ x ]
          | _ -> Builtins.invalid "¬");
      print_term =
        Some
          (fun obs ->
            match obs with
            | [ Token (neg, (wsneg, _)); Term x ] ->
                let px, wsx = pp_term x in
                (Token.pp neg ^^ pp_ws `None wsneg ^^ px, wsx)
            | _ -> Builtins.invalid "¬");
      print_case = None;
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern "¬"));
      is_case = (fun _ -> false);
    };
  List.iter
    (fun (name, tokens, qnotn, qstr) ->
      make qnotn
        {
          name;
          tree =
            Closed_entry
              (eop (List.hd tokens)
                 (List.fold_right
                    (fun tok tree -> op tok tree)
                    (List.tl tokens)
                    (term (Ident [ "∈" ]) (term (Op ",") (Done_closed qnotn)))));
          processor =
            (fun ctx obs loc ->
              let obs = List.fold_right (fun _ obs -> List.tl obs) tokens obs in
              match obs with
              | [ Term x; Token _; Term ty; Token _; Term body ] ->
                  let x = Builtins.get_var x in
                  let ty = process ctx ty in
                  let body = process (Bwv.snoc ctx x) body in
                  let qconst = get_const [ qstr ] in
                  apps
                    (locate_opt loc (Synth (Const qconst)))
                    [ ty; locate_opt loc (normal_lam (locate_opt loc x) body) ]
              | _ -> Builtins.invalid qstr);
          print_term = Some (pp_quant name);
          print_case = None;
          pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern name));
          is_case = (fun _ -> false);
        })
    quantifiers;
  (* ∀x∈ℝ₊, ∃x∈ℝ₊, ∀x<n and ∃x<n.  These merge with the ordinary quantifiers after the variable.
     A bare set goes on as far as ∈, where the tree branches on whether the next token is the set
     or starts a term; a bound branches already at the token ending the variable, its relation
     rather than ∈.  (That relation is an infix notation too, but a token that can end an inner
     term always does.) *)
  List.iter
    (fun (name, qnotn, qstr, set) ->
      let finish = op (Op ",") (Done_closed qnotn) in
      let setname, vartree =
        match set with
        | Bare tok -> (Token.to_string tok, term (Ident [ "∈" ]) (op tok finish))
        | Bounded { rel; legacy } ->
            ( Token.to_string rel,
              terms
                ((rel, term (Op ",") (Done_closed qnotn))
                :: Option.fold ~none:[]
                     ~some:(fun (lb, rb) -> [ (Token.Ident [ "∈" ], op lb (term rb finish)) ])
                     legacy) ) in
      (* A bounded quantifier hands its bound to the constant, in front of the predicate. *)
      let quantify ctx loc x inner body =
        let x = Builtins.get_var x in
        let inner = List.map (process ctx) inner in
        let body = process (Bwv.snoc ctx x) body in
        apps
          (locate_opt loc (Synth (Const (get_const [ qstr ]))))
          (inner @ [ locate_opt loc (normal_lam (locate_opt loc x) body) ]) in
      make qnotn
        {
          name = name ^ setname;
          tree = Closed_entry (eop (Ident [ name ]) vartree);
          processor =
            (fun ctx obs loc ->
              match obs with
              | [ Token _; Term x; Token _; Token _; Token _; Term body ] ->
                  quantify ctx loc x [] body
              | [ Token _; Term x; Token _; Term bound; Token _; Term body ] ->
                  quantify ctx loc x [ bound ] body
              (* DEPRECATED: ∀x∈[n]. *)
              | [ Token _; Term x; Token _; Token _; Term bound; Token _; Token _; Term body ] ->
                  quantify ctx loc x [ bound ] body
              | _ -> Builtins.invalid qstr);
          print_term = Some (pp_specialquant name set);
          print_case = None;
          pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern name));
          is_case = (fun _ -> false);
        })
    specialquantifiers

(* We don't need separate unicode/ascii versions of these because we detect and print relations specially in the Oracle. *)
(* Equality holds of any two things of any one type, so its constant takes that type as an implicit
   argument, read off whichever side of the relation synthesizes one.  The last component is the
   relation to state instead when the two sides have to be swapped -- see yterm below, where only
   the right-hand side synthesizes and so has to come first.  That is the relation *reversed*, not
   negated: "x = y" is "y = x". *)
let equalities =
  [ ("=", Token.Op "=", equals, "eq", "eq"); ("≠", Ident [ "≠" ], neq, "neq", "neq") ]

(* The orderings, on the other hand, are relations on the number systems and nowhere else, so each
   number system has its own and there is no type argument to infer.  We pick between them the way
   the arithmetic operations do: try the smallest system first and take the first that typechecks
   for both sides. *)
let orderings =
  [
    ("<", Token.Op "<", lt, "lt");
    (">", Op ">", gt, "gt");
    ("≤", Ident [ "≤" ], le, "le");
    ("≥", Ident [ "≥" ], ge, "ge");
  ]

let () =
  List.iter
    (fun (name, tok, notn, str, opp_str) ->
      make notn
        {
          name;
          tree = Open_entry (eop tok (done_open notn));
          processor =
            (fun ctx obs loc ->
              match obs with
              | Term x :: Token _ :: Term y :: _ ->
                  let x, y = (process ctx x, process ctx y) in
                  let xterm =
                    match x.value with
                    | Synth sx ->
                        [
                          ( `Any,
                            sapp
                              (locate_opt loc
                                 (ImplicitSApp
                                    ( locate_opt loc (Const (get_const [ str ])),
                                      loc,
                                      locate_opt x.loc sx )))
                              y,
                            true );
                        ]
                    | _ -> [] in
                  let yterm =
                    match y.value with
                    | Synth sy ->
                        [
                          ( `Any,
                            sapp
                              (locate_opt loc
                                 (ImplicitSApp
                                    ( locate_opt loc (Const (get_const [ opp_str ])),
                                      loc,
                                      locate_opt y.loc sy )))
                              x,
                            true );
                        ]
                    | _ -> [] in
                  (* Naming the number system outright, which is what keeps the sides in the order
                     they were written.  It is needed when neither side synthesizes -- "0≠1", where
                     both sides are numerals -- and also when the left side synthesizes a system too
                     narrow for the right one, "a=2·b−1" with a and b naturals: there the relation
                     does hold, at ℤ, and without this the only alternative left would be the
                     reversed one.  We try them in order, as the arithmetic operations do, and take
                     the first (smallest) one that works. *)
                  let numterms =
                    List.map
                      (fun ty ->
                        ( `Any,
                          sapp
                            (locate_opt loc
                               (sapp
                                  (locate_opt loc
                                     (sapp
                                        (locate_opt loc (Const (get_const [ str ])))
                                        (locate_opt loc (Synth (Const (get_const [ ty ]))))))
                                  x))
                            y,
                          true ))
                      numbers in
                  (* The reversed relation is the last resort, for sides that aren't numbers at
                     all: it states "y = x" where "x = y" was written, which reads differently even
                     though it says the same thing.  Naming the system comes first so that a
                     relation between numbers keeps the sides in the order the player wrote them --
                     including "0=x", which used to come out "x=0" for want of anywhere else to
                     read the implicit type from. *)
                  locate_opt loc (Synth (SFirst (xterm @ numterms @ yterm, None)))
              | _ -> Builtins.invalid name);
          print_term =
            Some
              (fun obs ->
                match obs with
                | Term x :: Token (_, (wseq, _)) :: Term y :: _ ->
                    let px, wsx = pp_term x in
                    let py, wsy = pp_term y in
                    (px ^^ pp_ws `None wsx ^^ Token.pp tok ^^ pp_ws `None wseq ^^ py, wsy)
                | _ -> Builtins.invalid name);
          print_case = None;
          pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern name));
          is_case = (fun _ -> false);
        })
    equalities;
  (* An ordering names its number system in the constant itself, so both sides are simply checked
     against it and neither has to synthesize anything. *)
  List.iter
    (fun (name, tok, notn, str) ->
      make notn
        {
          name;
          tree = Open_entry (eop tok (done_open notn));
          processor =
            (fun ctx obs loc ->
              match obs with
              | Term x :: Token _ :: Term y :: _ ->
                  let x, y = (process ctx x, process ctx y) in
                  locate_opt loc
                    (Synth
                       (SFirst
                          ( List.map
                              (fun ty ->
                                ( `Any,
                                  sapp
                                    (locate_opt None
                                       (sapp (locate_opt loc (Const (get_const [ ty; str ]))) x))
                                    y,
                                  true ))
                              numbers,
                            None )))
              | _ -> Builtins.invalid name);
          print_term =
            Some
              (fun obs ->
                match obs with
                | Term x :: Token (_, (wsop, _)) :: Term y :: _ ->
                    let px, wsx = pp_term x in
                    let py, wsy = pp_term y in
                    (px ^^ pp_ws `None wsx ^^ Token.pp tok ^^ pp_ws `None wsop ^^ py, wsy)
                | _ -> Builtins.invalid name);
          print_case = None;
          pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern name));
          is_case = (fun _ -> false);
        })
    orderings

let () =
  List.iter
    (fun (name, syms, usym, asym, Wrap_infixl onotn, ostr, tys) ->
      make onotn
        {
          name;
          tree = Open_entry (eops (List.map (fun sym -> (sym, done_open onotn)) syms));
          processor =
            (fun ctx obs loc ->
              match obs with
              | [ Term x; Token _; Term y ] ->
                  let x, y = (process ctx x, process ctx y) in
                  locate_opt loc
                    (Synth
                       (* Try the first (smallest) number system that works for both arguments. *)
                       (SFirst
                          ( List.map
                              (fun ty ->
                                ( `Any,
                                  sapp
                                    (locate_opt None
                                       (sapp (locate_opt loc (Const (get_const (ty :: ostr)))) x))
                                    y,
                                  true ))
                              tys,
                            None )))
              | _ -> Builtins.invalid name);
          print_term =
            Some
              (fun obs ->
                let op = if Display.chars () = `Unicode then usym else asym in
                match obs with
                | [ Term x; Token (_, (wsop, _)); Term y ] ->
                    let px, wsx = pp_term x in
                    let py, wsy = pp_term y in
                    (px ^^ pp_ws `None wsx ^^ Token.pp op ^^ pp_ws `None wsop ^^ py, wsy)
                | _ -> Builtins.invalid name);
          print_case = None;
          pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern name));
          is_case = (fun _ -> false);
        })
    algebra;
  make negate
    {
      name = "−";
      tree =
        Closed_entry (eops [ (Op "-", Done_closed negate); (Ident [ "−" ], Done_closed negate) ]);
      processor =
        (fun ctx obs loc ->
          match obs with
          | [ Token _; Term x ] ->
              let x = process ctx x in
              locate_opt loc
                (Synth
                   (SFirst
                      ( List.map
                          (fun ty ->
                            ( `Any,
                              sapp (locate_opt loc (Const (get_const [ ty; "negate" ]))) x,
                              true ))
                          rings,
                        None )))
          | _ -> Builtins.invalid "negate");
      print_term =
        Some
          (function
          | [ Token (_, (wsop, _)); Term x ] ->
              let px, wsx = pp_term x in
              ( Token.pp (if Display.chars () = `Unicode then Ident [ "−" ] else Op "-")
                ^^ pp_ws `None wsop
                ^^ px,
                wsx )
          | _ -> Builtins.invalid "negate");
      print_case = None;
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern "−"));
      is_case = (fun _ -> false);
    };
  make sqrtn
    {
      name = "√";
      tree = Closed_entry (eop (Ident [ "√" ]) (Done_closed sqrtn));
      processor =
        (fun ctx obs loc ->
          match obs with
          | [ Token _; Term x ] ->
              let x = process ctx x in
              locate_opt loc
                (Synth
                   (SFirst
                      ( List.map
                          (fun ty ->
                            (`Any, sapp (locate_opt loc (Const (get_const [ ty; "sqrt" ]))) x, true))
                          reals,
                        None )))
          | _ -> Builtins.invalid "√");
      print_term =
        Some
          (function
          | [ Token (_, (wsop, _)); Term x ] ->
              let px, wsx = pp_term x in
              (Token.pp (Ident [ "√" ]) ^^ pp_ws `None wsop ^^ px, wsx)
          | _ -> Builtins.invalid "√");
      print_case = None;
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern "√"));
      is_case = (fun _ -> false);
    };
  make absn
    {
      name = "∣∣";
      tree = Closed_entry (eop (Ident [ "∣" ]) (term (Ident [ "∣" ]) (Done_closed absn)));
      processor =
        (fun ctx obs loc ->
          match obs with
          | [ Token _; Term x; Token _ ] ->
              let x = process ctx x in
              locate_opt loc
                (Synth
                   (SFirst
                      ( List.map
                          (fun ty ->
                            (`Any, sapp (locate_opt loc (Const (get_const [ ty; "abs" ]))) x, true))
                          numbers,
                        None )))
          | _ -> Builtins.invalid "∣∣");
      print_term =
        Some
          (function
          | [ Token (_, (wsbar, _)); Term x; Token (_, (wsend, _)) ] ->
              let px, wsx = pp_term x in
              ( Token.pp (Ident [ "∣" ])
                ^^ pp_ws `None wsbar
                ^^ px
                ^^ pp_ws `None wsx
                ^^ Token.pp (Ident [ "∣" ]),
                wsend )
          | _ -> Builtins.invalid "∣∣");
      print_case = None;
      pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern "∣∣"));
      is_case = (fun _ -> false);
    };
  List.iter
    (fun (name, onotn, ostr) ->
      make onotn
        {
          name;
          tree =
            Closed_entry
              (eop (Ident [ name ]) (op LParen (term (Op ",") (term RParen (Done_closed onotn)))));
          processor =
            (fun ctx obs loc ->
              match obs with
              | [ Token _; Token _; Term x; Token _; Term y; Token _ ] ->
                  let x, y = (process ctx x, process ctx y) in
                  locate_opt loc
                    (Synth
                       (SFirst
                          ( List.map
                              (fun ty ->
                                ( `Any,
                                  sapp
                                    (locate_opt None
                                       (sapp (locate_opt loc (Const (get_const [ ty; ostr ]))) x))
                                    y,
                                  true ))
                              numbers,
                            None )))
              | _ -> Builtins.invalid name);
          print_term =
            Some
              (function
              | [
                  Token (_, (wsname, _));
                  Token (_, (wslp, _));
                  Term x;
                  Token (_, (wscomma, _));
                  Term y;
                  Token (_, (wsrp, _));
                ] ->
                  let px, wsx = pp_term x in
                  let py, wsy = pp_term y in
                  ( Token.pp (Ident [ name ])
                    ^^ pp_ws `None wsname
                    ^^ Token.pp LParen
                    ^^ pp_ws `None wslp
                    ^^ px
                    ^^ pp_ws `None wsx
                    ^^ Token.pp (Op ",")
                    ^^ pp_ws `None wscomma
                    ^^ py
                    ^^ pp_ws `None wsy
                    ^^ Token.pp RParen,
                    wsrp )
              | _ -> Builtins.invalid name);
          print_case = None;
          pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern name));
          is_case = (fun _ -> false);
        })
    [ ("min", minn, "min"); ("max", maxn, "max") ];
  List.iter
    (fun (name, sym, asym, onotn, ostr) ->
      make onotn
        {
          name;
          tree = Open_entry (eop sym (done_open onotn));
          processor =
            (fun ctx obs loc ->
              match obs with
              | [ Term x; Token _ ] ->
                  let x = process ctx x in
                  locate_opt loc
                    (Synth
                       (SFirst
                          ( List.map
                              (fun ty ->
                                ( `Any,
                                  sapp (locate_opt loc (Const (get_const (ty :: ostr)))) x,
                                  true ))
                              numbers,
                            None )))
              | _ -> Builtins.invalid name);
          print_term =
            Some
              (fun obs ->
                let op = if Display.chars () = `Unicode then sym else asym in
                match obs with
                | [ Term x; Token (_, (wsop, _)) ] ->
                    let px, wsx = pp_term x in
                    (px ^^ pp_ws `None wsx ^^ Token.pp op, wsop)
                | _ -> Builtins.invalid name);
          print_case = None;
          pattern = (fun _ loc -> fatal ?loc (Invalid_notation_pattern name));
          is_case = (fun _ -> false);
        })
    powers

let rec add_subtypes = function
  | [] | [ _ ] -> ()
  | subtype :: supertypes ->
      List.iter (Subtype.add subtype) supertypes;
      add_subtypes supertypes

(* Finally, here is a function that installs these notations into the current Situation.  This must be run inside the Pauser. *)

let install_notations () =
  List.iter
    (fun (oname, Wrap_infix onotn, ostr) ->
      Scope.Situation.add_with_print
        {
          keys = [ `Constant (get_const ostr) ];
          notn = Wrap onotn;
          pat_vars = [ "P"; "Q" ];
          val_vars = [ "P"; "Q" ];
          inner_symbols = `Single (Ident [ oname ]);
        })
    binops;
  List.iter
    (fun (_qname, tokens, qnotn, qstr) ->
      Scope.Situation.add_with_print
        {
          keys = [ `Constant (get_const [ qstr ]) ];
          notn = Wrap qnotn;
          pat_vars = [ "A"; "P" ];
          val_vars = [ "A"; "P" ];
          inner_symbols =
            `Multiple (List.hd tokens, List.map Option.some (List.tl tokens) @ [ None ], Op ",");
        })
    quantifiers;
  (* pp_specialquant supplies the bound variable and the set's own tokens, so the only argument left
     to intersperse is a bounded quantifier's bound -- and a bare set hasn't even got that. *)
  List.iter
    (fun (qname, qnotn, qstr, set) ->
      let vars =
        match set with
        | Bare _ -> [ "P" ]
        | Bounded _ -> [ "n"; "P" ] in
      let inner =
        match set with
        | Bare _ -> []
        | Bounded _ -> [ None ] in
      Scope.Situation.add_with_print
        {
          keys = [ `Constant (get_const [ qstr ]) ];
          notn = Wrap qnotn;
          pat_vars = vars;
          val_vars = vars;
          inner_symbols = `Multiple (Op qname, inner, Op ",");
        })
    specialquantifiers;
  Scope.Situation.add_with_print
    {
      keys = [ `Constant (get_const [ "neg" ]) ];
      notn = Wrap neg;
      pat_vars = [ "P" ];
      val_vars = [ "P" ];
      inner_symbols = `Single (Op "¬");
    };
  List.iter
    (fun (_, tok, notn, str, _) ->
      Scope.Situation.add_with_print
        {
          keys = [ `Constant (get_const [ str ]) ];
          notn = Wrap notn;
          pat_vars = [ "x"; "y"; "A" ];
          val_vars = [ "A"; "x"; "y" ];
          inner_symbols = `Multiple (tok, [ None ], Op ":>");
        })
    equalities;
  List.iter
    (fun (_, tok, notn, str) ->
      Scope.Situation.add_with_print
        {
          keys = List.map (fun ty -> `Constant (get_const [ ty; str ])) numbers;
          notn = Wrap notn;
          pat_vars = [ "x"; "y" ];
          val_vars = [ "x"; "y" ];
          inner_symbols = `Single tok;
        })
    orderings;
  List.iter
    (fun (_, _, usym, asym, Wrap_infixl onotn, ostr, tys) ->
      let notn : User.notation =
        {
          keys = List.map (fun ty -> `Constant (get_const (ty :: ostr))) tys;
          notn = Wrap onotn;
          pat_vars = [ "x"; "y" ];
          val_vars = [ "x"; "y" ];
          inner_symbols = `Single (if Display.chars () = `Unicode then usym else asym);
        } in
      Scope.Situation.add_with_print notn;
      (* Iterated successors of something that isn't a numeral are written with +, so that "suc. k"
         is k+1 and "suc. (suc. k)" is k+2.  A match on a natural refines each of its branches to
         talk about successors, which is arithmetic and should read as arithmetic rather than as the
         constructor it is.  This says only how to print them: "k+1" parses as ℕ.plus as ever. *)
      if ostr = [ "plus" ] then Scope.Situation.set_successor notn)
    algebra;
  List.iter
    (fun (_, sym, _, onotn, ostr) ->
      Scope.Situation.add_with_print
        {
          keys = List.map (fun ty -> `Constant (get_const (ty :: ostr))) numbers;
          notn = Wrap onotn;
          pat_vars = [ "x" ];
          val_vars = [ "x" ];
          inner_symbols = `Single sym;
        })
    powers;
  Scope.Situation.add_with_print
    {
      keys = List.map (fun ty -> `Constant (get_const [ ty; "negate" ])) rings;
      notn = Wrap negate;
      pat_vars = [ "x" ];
      val_vars = [ "x" ];
      inner_symbols = `Single (Ident [ "−" ]);
    };
  Scope.Situation.add_with_print
    {
      keys = List.map (fun ty -> `Constant (get_const [ ty; "sqrt" ])) reals;
      notn = Wrap sqrtn;
      pat_vars = [ "x" ];
      val_vars = [ "x" ];
      inner_symbols = `Single (Ident [ "√" ]);
    };
  Scope.Situation.add_with_print
    {
      keys = List.map (fun ty -> `Constant (get_const [ ty; "abs" ])) numbers;
      notn = Wrap absn;
      pat_vars = [ "x" ];
      val_vars = [ "x" ];
      inner_symbols = `Multiple (Ident [ "∣" ], [ None ], Ident [ "∣" ]);
    };
  List.iter
    (fun (name, onotn, ostr) ->
      Scope.Situation.add_with_print
        {
          keys = List.map (fun ty -> `Constant (get_const [ ty; ostr ])) numbers;
          notn = Wrap onotn;
          pat_vars = [ "x"; "y" ];
          val_vars = [ "x"; "y" ];
          inner_symbols =
            `Multiple (Ident [ name ], [ Some LParen; None; Some (Op ","); None ], RParen);
        })
    [ ("min", minn, "min"); ("max", maxn, "max") ];
  let _ =
    Scope.Situation.add_user
      (User
         {
           id = User.Id.make ();
           name = "divisible";
           fixity = Infix No.zero;
           pattern = Var (("a", `Nobreak, []), Var_nil ((Ident [ "∣" ], `Nobreak, []), ("b", [])));
           key = `Constant (get_const [ "divisible" ]);
           val_vars = [ "a"; "b" ];
         }) in
  let _ =
    Scope.Situation.add_user
      (User
         {
           id = User.Id.make ();
           name = "congruent";
           fixity = Postfix No.zero;
           pattern =
             Var
               ( ("a", `None, []),
                 Op
                   ( (Ident [ "≡" ], `None, []),
                     Var
                       ( ("b", `Nobreak, []),
                         Op
                           ( (LParen, `None, []),
                             Op
                               ( (Ident [ "mod" ], `Nobreak, []),
                                 Var (("n", `None, []), Op_nil (RParen, [])) ) ) ) ) );
           key = `Constant (get_const [ "congruent" ]);
           val_vars = [ "a"; "b"; "n" ];
         }) in
  add_subtypes (List.map (fun x -> get_const [ x ]) numbers)

(* Some definitions can't be typechecked as part of the startup code above, because they depend on
   things that install_notations sets up: notably the subtyping relations between the number types,
   which add_subtypes only installs at the very end.  (For instance, 𝕊.finite below bounds the
   absolute value of a surreal by a *real* u, which typechecks only once ℝ≤𝕊 exists, and
   ℝ.archimedean compares a real to a *natural* number n, which needs ℕ≤ℝ.  The axioms behind the
   number blocks are nearly all of this kind: each relates one number system to another.  ℕ.cases,
   behind the natE block, doesn't, but it sits here with the others.)  Those
   definitions go here instead, in secondary startup code that gets loaded after install_notations
   by load_secondary_startup.  Like the primary startup code, this is executed with a fresh file
   origin, whose notation situation is inherited from the toplevel rather than from the interactive
   instant where install_notations put Olorin's notations; so it has to be written in plain Narya
   syntax, using the constants by name. *)

let secondary_startup =
  "def 𝕊.finite (x : 𝕊) : Type ≔ existspos (u ↦ 𝕊.le (𝕊.abs x) u)
notation(0) x \"is\" \"finite\" ≔ 𝕊.finite x
def 𝕊.comparable (x y : 𝕊) : Type ≔ 𝕊.finite (𝕊.minus x y)
notation(0) x \"∼\" y ≔ 𝕊.comparable x y
def 𝕊.posinf (x : 𝕊) : Type ≔ forall ℝ (u ↦ 𝕊.lt u x)
notation(0) x \"is\" \"positive\" \"infinite\" ≔ 𝕊.posinf x
def 𝕊.neginf (x : 𝕊) : Type ≔ forall ℝ (u ↦ 𝕊.lt x u)
notation(0) x \"is\" \"negative\" \"infinite\" ≔ 𝕊.neginf x
def 𝕊.infinite (x : 𝕊) : Type ≔ lor (𝕊.posinf x) (𝕊.neginf x)
notation(0) x \"is\" \"infinite\" ≔ 𝕊.infinite x
def 𝕊.infinitesimal (x : 𝕊) : Type ≔ forallpos (u ↦ 𝕊.lt (𝕊.abs x) u)
notation(0) x \"is\" \"infinitesimal\" ≔ 𝕊.infinitesimal x
def 𝕊.infclose (x y : 𝕊) : Type ≔ 𝕊.infinitesimal (𝕊.minus x y)
notation(0) x \"≈\" y ≔ 𝕊.infclose x y

axiom ℝ.archimedean (x : ℝ) : exists ℕ (n ↦ ℝ.lt x n)
axiom ℤ.tonat (x : ℤ) : ℤ.ge x 0 → exists ℕ (n ↦ eq ℤ x n)
axiom ℝ.ltomega (x : ℝ) : 𝕊.lt x ω
axiom ℚ.frac (x : ℚ) : exists ℤ (a ↦ exists ℤ (b ↦ land (ℤ.ge b 1) (land (eq ℚ x (ℚ.divide a b)) (forall ℕ (c ↦ imp (land (divisible c a) (divisible c b)) (eq ℕ c 1))))))
"

(* Load that code, in the same way that run_top loads its non-interactive inputs: the string sees
   everything loaded so far, and afterwards everything it defines becomes visible in the current
   (interactive) origin.  Scope.set_visible keeps the notation situation, so the notations that
   install_notations added are undisturbed.  This must be run inside the Pauser, after
   install_notations. *)

let load_secondary_startup () =
  let _ =
    Top.Execute.load_string ~init_visible:(Top.Execute.Loaded.get_scope ()) "secondary startup code"
      secondary_startup in
  Scope.set_visible (Top.Execute.Loaded.get_scope ())
