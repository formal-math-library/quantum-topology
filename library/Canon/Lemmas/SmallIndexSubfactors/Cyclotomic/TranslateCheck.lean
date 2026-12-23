import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.Interlacing
import Canon.Lemmas.SmallIndexSubfactors.Cyclotomic.UnityRoots
import Mathlib.RingTheory.Polynomial.Dickson

/-!
# The translates of one family of moduli: data and their evaluation

The moduli `d` of the translates of a finite graph satisfy `x ^ m * g x = g' x` for `x = q ^ 2`,
`d = q + q⁻¹`, where `g'` has the coefficients of `g` in the reverse order and `m` grows by `2`
from one translate to the next. After division by `x ^ s - 1` this is an equation `P j` in
`y = x + x⁻¹`, and these satisfy a three-term recurrence. This file defines the data of such a
family, its decidable check, and the meaning of the parts of the check that concern one `j`.

## Main definitions

* `SmallIndexSubfactors.Translates.Family`: the data of a family with its certificates.
* `SmallIndexSubfactors.Translates.Family.check`: the check.

## Main results

* `SmallIndexSubfactors.Translates.Family.equation`: the equation of a translate in `y`.
-/

open Polynomial

namespace SmallIndexSubfactors.Translates

/-- The value at `k / den` of the polynomial with coefficient list `l`, times `den` to the power
of its length less one. -/
def homEval (k den : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: l => c * den ^ l.length + k * homEval k den l

/-- The coefficient list of `x ^ (l.length - 1) * P (x + x⁻¹)` for the polynomial `P` of `l`. -/
def symCoeffs : List ℤ → List ℤ
  | [] => []
  | c :: l => addCoeffs (List.replicate l.length 0 ++ [c]) (mulCoeffs [1, 0, 1] (symCoeffs l))

/-- The data of a family of translates and of their certificates: the equation `g`, the exponent
`m₀` of the first translate, the order `s` of the trivial factor, the first two equations `a`,
`b` in `y`, intervals `pts` (times `den`) around the roots of `b`, the possible orders `S` of
roots of unity with primitive roots modulo primes, certificates `C` against other orders, primes
`ps` for the small translates and the translates `exc` left open. -/
structure Family where
  /-- The equation, the constant coefficient first. -/
  g : List ℤ
  /-- The exponent of the translate number `0`. -/
  m₀ : ℕ
  /-- The order of the trivial roots. -/
  s : ℕ
  /-- The equation in `y` of the translate number `0`. -/
  a : List ℤ
  /-- The equation in `y` of the translate number `1`. -/
  b : List ℤ
  /-- The denominator of the points. -/
  den : ℤ
  /-- The intervals around the roots of `b`. -/
  pts : List (ℤ × ℤ)
  /-- The possible orders `N`, with a prime and a primitive `N`th root of unity modulo it. -/
  S : List (ℕ × ℕ × ℤ)
  /-- The certificates against the other orders. -/
  C : List (ℕ × ℕ × ℤ)
  /-- The prime for each translate up to the bound. -/
  ps : List ℕ
  /-- The translates left open. -/
  exc : List ℕ

namespace Family

variable (F : Family)

/-- The degree of the first equation. -/
def n : ℕ := F.a.length - 1

/-- The equations in `y` of the translates. -/
noncomputable def P : ℕ → ℤ[X]
  | 0 => coeffPoly F.a
  | 1 => coeffPoly F.b
  | j + 2 => X * P (j + 1) - P j

/-- The values modulo `p` of two consecutive equations and of their derivatives. -/
def values (p : ℕ) (y : ℤ) : ℕ → (ℤ × ℤ) × (ℤ × ℤ)
  | 0 => ((evalMod p y F.a, evalDerivMod p y F.a), (evalMod p y F.b, evalDerivMod p y F.b))
  | j + 1 =>
    let v := values p y j
    (v.2, ((y * v.2.1 - v.1.1) % p, (v.2.1 + y * v.2.2 - v.1.2) % p))

/-- The values modulo `p` of two consecutive Dickson polynomials. -/
def dicksonValues (p : ℕ) (y : ℤ) : ℕ → ℤ × ℤ
  | 0 => (2, y)
  | k + 1 => let v := dicksonValues p y k; (v.2, (y * v.2 - v.1) % p)

/-- The orders not excluded at the exponent `m`. -/
def orders (m : ℕ) : List ℕ :=
  (F.S.filter fun e =>
    (e.2.2 ^ m * evalMod e.2.1 e.2.2 F.g - evalMod e.2.1 e.2.2 F.g.reverse) % e.2.1 == 0).map
      Prod.fst

/-- The largest number of conjugates `z + z⁻¹` of roots of unity of the given orders. -/
def bound (L : List ℕ) : ℕ := (L.map fun N => N.totient / 2).sum

/-- The value modulo `p` at `t` of a polynomial with natural coefficients, the recursor written
out for the kernel. -/
noncomputable def natEvalMod (p t : ℕ) : List ℕ → ℕ :=
  List.rec 0 fun c _ ih => Nat.mod (Nat.add c (Nat.mul t ih)) p

/-- The values modulo `p` at `t` of the equations number `j` and `j + 1`, by the recurrence on
natural numbers from the reduced coefficient lists `a` and `b` of the first two. -/
noncomputable def natValues (p t : ℕ) (a b : List ℕ) (j : ℕ) : ℕ × ℕ :=
  Nat.rec (natEvalMod p t a, natEvalMod p t b)
    (fun _ v => (v.2, Nat.mod (Nat.add (Nat.mul t v.2) (Nat.mul (Nat.sub p 1) v.1)) p)) j

/-- The coefficients reduced modulo `p`. -/
def natCoeffs (p : ℕ) (l : List ℤ) : List ℕ := l.map fun c => (c % (p : ℤ)).toNat

/-- The roots modulo `p` of the equation number `j + 1`. Kernel checks of the families spend
their time here, so the values are computed on natural numbers. -/
noncomputable def rootsMod (p j : ℕ) : List ℕ :=
  let a := natCoeffs p F.a
  let b := natCoeffs p F.b
  (List.range p).filter fun t => Nat.beq (Nat.mod (natValues p t a b j).2 p) 0

/-- The roots among `-1`, `0`, `1` of the equation number `j + 1`: the values `z + z⁻¹` of the
roots of unity of orders `3`, `4` and `6`. -/
def integralRoots (j : ℕ) : List ℤ :=
  [-1, 0, 1].filter fun k => (F.values 0 k j).2.1 == 0

/-- The check of the certificate `p` of the translate number `j + 1`. -/
noncomputable def smallCheck (p j : ℕ) : Bool :=
  let L := F.orders (F.m₀ + 2 * (j + 1))
  let R := F.rootsMod p j
  let E := F.integralRoots j
  primeCheck p && R.all (fun t => (F.values p t j).2.2 % p != 0) &&
    R.any (fun t => L.all fun N => ((dicksonValues p t N).1 - 2) % p != 0) &&
    decide ((R.filter fun t : ℕ => E.all fun k => ((t : ℤ) - k) % p != 0).length + bound L <
      F.n + j + 1)

/-- The sum of the squares of the roots of `b`. -/
def squareSum : ℤ := F.b.getD F.n 0 ^ 2 - 2 * F.b.getD (F.n - 1) 0

/-- The check of the equations of the first two translates. -/
def shapeCheck : Bool :=
  decide (1 ≤ F.n) && decide (F.b.length = F.n + 2) && (F.s == 1 || F.s == 2) &&
    F.a.getLast? == some 1 && F.b.getLast? == some 1 &&
    (addCoeffs (mulCoeffs ((-1) :: (List.replicate (F.s - 1) 0 ++ [1])) (symCoeffs F.a))
      ((addCoeffs (List.replicate F.m₀ 0 ++ F.g) (F.g.reverse.map Neg.neg)).map Neg.neg)).all
        (· == 0) &&
    (addCoeffs (mulCoeffs ((-1) :: (List.replicate (F.s - 1) 0 ++ [1])) (symCoeffs F.b))
      ((addCoeffs (List.replicate (F.m₀ + 2) 0 ++ F.g) (F.g.reverse.map Neg.neg)).map Neg.neg)).all
        (· == 0)

/-- The check of the roots of the first two equations. -/
def rootsCheck : Bool :=
  decide (0 < F.den) && decide (F.pts.length = F.n + 1) &&
    decide (homEval 2 1 F.b < 0) && decide (homEval 2 1 F.b ≤ homEval 2 1 F.a) &&
    decide (0 < (-1) ^ (F.n + 1) * homEval (-2) 1 F.b) &&
    decide (0 ≤ (-1) ^ (F.n + 1) * (homEval (-2) 1 F.b + homEval (-2) 1 F.a)) &&
    (List.range (F.n + 1)).all fun i =>
      let l := (F.pts.getD i (0, 0)).1
      let r := (F.pts.getD i (0, 0)).2
      decide (l ≤ r ∧ homEval l F.den F.b * homEval r F.den F.b < 0 ∧
        0 < (-1) ^ (F.n - i) * homEval l F.den F.a ∧ 0 < (-1) ^ (F.n - i) * homEval r F.den F.a ∧
        (i < F.n → -2 * F.den ≤ l ∧ r ≤ 2 * F.den ∧ r ≤ (F.pts.getD (i + 1) (0, 0)).1) ∧
        (i = F.n → 2 * F.den ≤ l))

/-- The check of a family. -/
noncomputable def check : Bool :=
  F.shapeCheck && F.rootsCheck &&
    ordersCheck F.g ((-1) ^ F.m₀) (F.S.map Prod.fst) F.C &&
    F.S.all (fun e => primitiveCheck e.1 e.2.1 e.2.2) &&
    (List.range F.ps.length).all (fun j => F.exc.contains j || F.smallCheck (F.ps.getD j 0) j) &&
    decide (48 + bound (F.S.map Prod.fst) < F.n + F.ps.length + 1) &&
    decide (4 * (F.squareSum + 2 * F.ps.length) <
      9 * ((F.n : ℤ) + F.ps.length + 1 - bound (F.S.map Prod.fst)))

end Family

/-- `homEval` is the homogenised value. -/
theorem homEval_eq (k den : ℤ) (hden : (den : ℝ) ≠ 0) : ∀ l : List ℤ,
    (den : ℝ) * homEval k den l = (den : ℝ) ^ l.length * aeval ((k : ℝ) / den) (coeffPoly l)
  | [] => by simp [homEval, coeffPoly]
  | c :: l => by
    have ih := homEval_eq k den hden l
    simp only [homEval, coeffPoly, List.length_cons, map_add, map_mul, aeval_X,
      eq_intCast, map_intCast, Int.cast_add, Int.cast_mul, Int.cast_pow,
      pow_succ]
    field_simp
    linear_combination (k : ℝ) * ih

/-- The polynomial of a list of zeros is zero. -/
theorem coeffPoly_eq_zero : ∀ l : List ℤ, (∀ c ∈ l, c = 0) → coeffPoly l = 0
  | [], _ => rfl
  | c :: l, h => by
    simp [coeffPoly, h c (by simp), coeffPoly_eq_zero l fun d hd => h d (List.mem_cons_of_mem _ hd)]

/-- The polynomial of a shifted list. -/
theorem coeffPoly_replicate_append : ∀ (k : ℕ) (l : List ℤ),
    coeffPoly (List.replicate k 0 ++ l) = X ^ k * coeffPoly l
  | 0, l => by simp
  | k + 1, l => by
    simp [List.replicate_succ, coeffPoly, coeffPoly_replicate_append k l, pow_succ']
    ring

/-- `symCoeffs` is the symmetrised polynomial. -/
theorem aeval_symCoeffs {K : Type*} [Field K] {x : K} (hx : x ≠ 0) : ∀ l : List ℤ,
    x * aeval x (coeffPoly (symCoeffs l)) = x ^ l.length * aeval (x + x⁻¹) (coeffPoly l)
  | [] => by simp [symCoeffs, coeffPoly]
  | c :: l => by
    have ih := aeval_symCoeffs hx l
    simp only [symCoeffs, coeffPoly_addCoeffs, coeffPoly_mulCoeffs, coeffPoly_replicate_append,
      coeffPoly, map_add, map_mul, map_pow, aeval_X, eq_intCast,
      map_intCast, List.length_cons, pow_succ, map_zero, map_one]
    have h : x * (x + x⁻¹) = x * x + 1 := by rw [mul_add, mul_inv_cancel₀ hx]
    linear_combination (x * x + 1) * ih - x ^ l.length * aeval (x + x⁻¹) (coeffPoly l) * h

namespace Family

variable {F : Family}

/-- The recurrence of the equations. -/
theorem P_add_two (j : ℕ) : F.P (j + 2) = X * F.P (j + 1) - F.P j := rfl

/-- `values` computes modulo `p`. -/
theorem intCast_values (p : ℕ) (y : ℤ) : ∀ j,
    (((F.values p y j).1.1 : ℤ) : ZMod p) = aeval (y : ZMod p) (F.P j) ∧
    (((F.values p y j).1.2 : ℤ) : ZMod p) = aeval (y : ZMod p) (derivative (F.P j)) ∧
    (((F.values p y j).2.1 : ℤ) : ZMod p) = aeval (y : ZMod p) (F.P (j + 1)) ∧
    (((F.values p y j).2.2 : ℤ) : ZMod p) = aeval (y : ZMod p) (derivative (F.P (j + 1)))
  | 0 => by simp [values, P, intCast_evalMod, intCast_evalDerivMod]
  | j + 1 => by
    obtain ⟨h1, h2, h3, h4⟩ := intCast_values p y j
    refine ⟨h3, h4, ?_, ?_⟩ <;>
      simp [values, P_add_two, ZMod.intCast_mod, h1, h2, h3, h4]

/-- `natEvalMod` computes modulo `p`. -/
theorem natCast_natEvalMod {p : ℕ} (hp : 0 < p) (t : ℕ) : ∀ l : List ℤ,
    (natEvalMod p t (natCoeffs p l) : ZMod p) = aeval (t : ZMod p) (coeffPoly l)
  | [] => by simp [natEvalMod, natCoeffs, coeffPoly]
  | c :: l => by
    have hc : (((c % (p : ℤ)).toNat : ℕ) : ZMod p) = (c : ZMod p) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg c (by omega)), ZMod.intCast_mod]
    show (((((c % (p : ℤ)).toNat + t * natEvalMod p t (natCoeffs p l)) % p : ℕ)) : ZMod p) = _
    simp [coeffPoly, hc, natCast_natEvalMod hp t l]

/-- `natValues` computes modulo `p`. -/
theorem natCast_natValues {p : ℕ} (hp : 0 < p) (t : ℕ) : ∀ j,
    ((natValues p t (natCoeffs p F.a) (natCoeffs p F.b) j).1 : ZMod p) =
        aeval (t : ZMod p) (F.P j) ∧
      ((natValues p t (natCoeffs p F.a) (natCoeffs p F.b) j).2 : ZMod p) =
        aeval (t : ZMod p) (F.P (j + 1))
  | 0 => ⟨natCast_natEvalMod hp t _, natCast_natEvalMod hp t _⟩
  | j + 1 => by
    obtain ⟨h1, h2⟩ := natCast_natValues hp t j
    refine ⟨h2, ?_⟩
    set v := natValues p t (natCoeffs p F.a) (natCoeffs p F.b) j with hv
    show ((((t * v.2 + (p - 1) * v.1) % p : ℕ)) : ZMod p) = _
    simp [P_add_two, h1, h2, Nat.cast_sub (show 1 ≤ p by omega), sub_eq_add_neg]

/-- The members of `rootsMod` are the roots modulo `p`. -/
theorem mem_rootsMod {p t : ℕ} (hp : 0 < p) (j : ℕ) :
    t ∈ F.rootsMod p j ↔ t < p ∧ aeval (t : ZMod p) (F.P (j + 1)) = 0 := by
  rw [rootsMod, List.mem_filter, List.mem_range, ← (natCast_natValues hp t j).2,
    ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero, Nat.beq_eq]
  rfl

/-- `dicksonValues` computes modulo `p`. -/
theorem intCast_dicksonValues (p : ℕ) (y : ℤ) : ∀ k,
    (((dicksonValues p y k).1 : ℤ) : ZMod p) = aeval (y : ZMod p) (dickson 1 (1 : ℤ) k) ∧
    (((dicksonValues p y k).2 : ℤ) : ZMod p) = aeval (y : ZMod p) (dickson 1 (1 : ℤ) (k + 1))
  | 0 => by simp [dicksonValues, dickson_zero, dickson_one, map_ofNat]; norm_num
  | k + 1 => by
    obtain ⟨h1, h2⟩ := intCast_dicksonValues p y k
    refine ⟨h2, ?_⟩
    simp [dicksonValues, dickson_add_two, ZMod.intCast_mod, h1, h2]

/-- The first two equations are monic of degrees `n` and `n + 1`. -/
theorem monic (h : F.shapeCheck = true) : ((F.P 0).Monic ∧ (F.P 0).natDegree = F.n) ∧
    ((F.P 1).Monic ∧ (F.P 1).natDegree = F.n + 1) := by
  simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hb⟩, -⟩, ha1⟩, hb1⟩, -⟩, -⟩ := h
  obtain ⟨hma, hda⟩ := monic_coeffPoly _ ha1
  obtain ⟨hmb, hdb⟩ := monic_coeffPoly _ hb1
  refine ⟨⟨hma, ?_⟩, ⟨hmb, ?_⟩⟩
  · change (coeffPoly F.a).natDegree = _
    simp only [n]
    omega
  · change (coeffPoly F.b).natDegree = _
    omega

/-- **The equation of a translate**: `x ^ m * g x - g' x` is `x ^ s - 1` times the equation in
`y = x + x⁻¹`, times a power of `x`. -/
theorem equation (h : F.shapeCheck = true) {x : ℂ} (hx : x ≠ 0) (j : ℕ) :
    (x ^ F.s - 1) * (x ^ (F.n + j) * aeval (x + x⁻¹) (F.P j)) =
      x ^ (F.m₀ + 2 * j) * aeval x (coeffPoly F.g) - aeval x (coeffPoly F.g.reverse) := by
  simp only [shapeCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hn, hb⟩, hs⟩, -⟩, -⟩, ha0⟩, hb0⟩ := h
  have hs1 : 1 ≤ F.s := by omega
  have base : ∀ (l : List ℤ) (d e : ℕ), l.length = d + 1 →
      (∀ c ∈ addCoeffs (mulCoeffs ((-1) :: (List.replicate (F.s - 1) 0 ++ [1])) (symCoeffs l))
        ((addCoeffs (List.replicate e 0 ++ F.g) (F.g.reverse.map Neg.neg)).map Neg.neg), c = 0) →
      (x ^ F.s - 1) * (x ^ d * aeval (x + x⁻¹) (coeffPoly l)) =
        x ^ e * aeval x (coeffPoly F.g) - aeval x (coeffPoly F.g.reverse) := by
    intro l d e hl hz
    have h0 := congrArg (aeval x) (coeffPoly_eq_zero _ hz)
    simp only [coeffPoly_addCoeffs, coeffPoly_mulCoeffs, coeffPoly_map_neg, coeffPoly,
      coeffPoly_replicate_append, map_add, map_mul, map_neg, map_pow, map_zero, map_one,
      aeval_X] at h0
    have hsym : aeval x (coeffPoly (symCoeffs l)) = x ^ d * aeval (x + x⁻¹) (coeffPoly l) :=
      mul_left_cancel₀ hx (by rw [aeval_symCoeffs hx, hl, pow_succ]; ring)
    have hpow : x ^ F.s = x * x ^ (F.s - 1) := by rw [← pow_succ', Nat.sub_add_cancel hs1]
    rw [← hsym, hpow]
    linear_combination h0
  suffices (x ^ F.s - 1) * (x ^ (F.n + j) * aeval (x + x⁻¹) (F.P j)) =
      x ^ (F.m₀ + 2 * j) * aeval x (coeffPoly F.g) - aeval x (coeffPoly F.g.reverse) ∧
    (x ^ F.s - 1) * (x ^ (F.n + (j + 1)) * aeval (x + x⁻¹) (F.P (j + 1))) =
      x ^ (F.m₀ + 2 * (j + 1)) * aeval x (coeffPoly F.g) - aeval x (coeffPoly F.g.reverse)
    from this.1
  induction j with
  | zero =>
    exact ⟨base F.a F.n F.m₀ (by simp only [n] at hn ⊢; omega) ha0,
      base F.b (F.n + 1) (F.m₀ + 2) hb hb0⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have hxx : x * (x + x⁻¹) = x * x + 1 := by rw [mul_add, mul_inv_cancel₀ hx]
    rw [P_add_two, map_sub, map_mul, aeval_X]
    simp only [Nat.mul_add, ← Nat.add_assoc, pow_add, pow_one] at h1 h2 ⊢
    linear_combination (x * x + 1) * h2 - x * x * h1 +
      (x ^ F.s - 1) * (x ^ F.n * x ^ j * x) * aeval (x + x⁻¹) (F.P (j + 1)) * hxx

/-- The roots of the equation number `j + 1`. -/
theorem exists_roots_P (h : F.shapeCheck = true) (h' : F.rootsCheck = true) (j : ℕ) :
    ∃ r : Fin (F.n + j + 1) → ℝ, StrictMono r ∧
      (F.P (j + 1)).map (Int.castRingHom ℝ) = ∏ i, (X - Polynomial.C (r i)) ∧
      2 < r (Fin.last _) ∧ ∀ i : Fin (F.n + j), -2 < r i.castSucc ∧ r i.castSucc < 2 := by
  obtain ⟨h0, h1⟩ := monic h
  simp only [rootsCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h'
  obtain ⟨⟨⟨⟨⟨⟨hden, hlen⟩, h2⟩, h2'⟩, hm2⟩, hm2'⟩, hpts⟩ := h'
  have hR : (0 : ℝ) < F.den := by exact_mod_cast hden
  have hint : ∀ (l : List ℤ) (k : ℤ), homEval k 1 l = (coeffPoly l).eval k := fun l k => by
    have := homEval_eq k 1 (by norm_num) l
    simp only [Int.cast_one, one_mul, one_pow, div_one] at this
    have h2 : aeval ((k : ℝ)) (coeffPoly l) = (((coeffPoly l).eval k : ℤ) : ℝ) := by
      rw [show ((k : ℤ) : ℝ) = algebraMap ℤ ℝ k from rfl, aeval_algebraMap_apply]
      simp
    exact_mod_cast this.trans h2
  rw [hint, hint] at hm2' h2'
  rw [hint] at h2 hm2
  let lo : Fin (F.n + 1) → ℝ := fun i => ((F.pts.getD i (0, 0)).1 : ℝ) / F.den
  let hi : Fin (F.n + 1) → ℝ := fun i => ((F.pts.getD i (0, 0)).2 : ℝ) / F.den
  -- the signs at the points
  have hev : ∀ (l : List ℤ) (k : ℤ), ∃ c : ℝ, 0 < c ∧
      ((coeffPoly l).map (Int.castRingHom ℝ)).eval ((k : ℝ) / F.den) = c * homEval k F.den l :=
    fun l k => by
      refine ⟨F.den / (F.den : ℝ) ^ l.length, by positivity, ?_⟩
      rw [eval_map, ← algebraMap_int_eq, ← aeval_def, div_mul_eq_mul_div,
        homEval_eq k F.den hR.ne', mul_div_cancel_left₀ _ (pow_ne_zero _ hR.ne')]
  have hb_root : ∀ i : Fin (F.n + 1), ∃ x, lo i < x ∧ x < hi i ∧
      ((F.P 1).map (Int.castRingHom ℝ)).eval x = 0 := by
    intro i
    obtain ⟨hlr, hneg, -⟩ := hpts i i.2
    refine exists_root_of_mul_neg ?_ ?_
    · exact (div_le_div_iff_of_pos_right hR).2 (by exact_mod_cast hlr)
    · obtain ⟨c, hc, hc'⟩ := hev F.b (F.pts.getD i (0, 0)).1
      obtain ⟨d, hd, hd'⟩ := hev F.b (F.pts.getD i (0, 0)).2
      change ((coeffPoly F.b).map _).eval _ * ((coeffPoly F.b).map _).eval _ < 0
      rw [hc', hd', mul_mul_mul_comm]
      exact mul_neg_of_pos_of_neg (mul_pos hc hd) (by exact_mod_cast hneg)
  choose r hr1 hr2 hr0 using hb_root
  have hstep : ∀ i : Fin F.n, hi i.castSucc ≤ lo i.succ := fun i =>
    (div_le_div_iff_of_pos_right hR).2 (by
      exact_mod_cast ((hpts i.castSucc i.castSucc.2).2.2.2.2.1 i.2).2.2)
  have hrm : StrictMono r := Fin.strictMono_iff_lt_succ.2 fun i =>
    (hr2 _).trans_le ((hstep i).trans (hr1 _).le)
  have ha_root : ∀ i : Fin F.n, ∃ x, hi i.castSucc < x ∧ x < lo i.succ ∧
      ((F.P 0).map (Int.castRingHom ℝ)).eval x = 0 := by
    intro i
    refine exists_root_of_mul_neg (hstep i) ?_
    obtain ⟨c, hc, hc'⟩ := hev F.a (F.pts.getD i (0, 0)).2
    obtain ⟨d, hd, hd'⟩ := hev F.a (F.pts.getD (i + 1 : ℕ) (0, 0)).1
    change ((coeffPoly F.a).map _).eval _ * ((coeffPoly F.a).map _).eval _ < 0
    simp only [hi, lo, Fin.val_succ, Fin.val_castSucc]
    rw [hc', hd', mul_mul_mul_comm]
    refine mul_neg_of_pos_of_neg (mul_pos hc hd) ?_
    have hp := (hpts i (by omega)).2.2.2.1
    have hq := (hpts (i + 1) (by omega)).2.2.1
    rw [show F.n - (i : ℕ) = F.n - (i + 1) + 1 by omega, pow_succ] at hp
    suffices homEval (F.pts.getD i (0, 0)).2 F.den F.a *
        homEval (F.pts.getD (i + 1 : ℕ) (0, 0)).1 F.den F.a < 0 by exact_mod_cast this
    rcases neg_one_pow_eq_or ℤ (F.n - ((i : ℕ) + 1)) with h | h <;> rw [h] at hp hq <;> nlinarith
  choose u hu1 hu2 hu0 using ha_root
  have hum : StrictMono u := by
    intro i k hik
    calc u i < lo i.succ := hu2 i
      _ ≤ r i.succ := (hr1 _).le
      _ ≤ r k.castSucc := hrm.monotone (Fin.le_def.2 (by simpa using hik))
      _ ≤ hi k.castSucc := (hr2 _).le
      _ < u k := hu1 k
  refine exists_roots (P := F.P) (fun _ => P_add_two _) h0 h1 h2 h2' hm2 hm2' hrm
    (eq_prod_of_roots (h1.1.map _) (by rw [h1.1.natDegree_map, h1.2]) hrm.injective hr0)
    (fun i => ?_) ?_ (fun i => ?_) j
  · rw [eq_prod_of_roots (h0.1.map _) (by rw [h0.1.natDegree_map, h0.2]) hum.injective hu0]
    refine sign_prod_pos (k := (i : ℕ)) (Nat.le_of_lt_succ i.2) (fun t ht => ?_) fun t ht => ?_
    · calc u t < lo t.succ := hu2 t
        _ ≤ r t.succ := (hr1 _).le
        _ ≤ r i := hrm.monotone (Fin.le_def.2 (by simpa using ht))
    · calc r i ≤ r t.castSucc := hrm.monotone (Fin.le_def.2 (by simpa using ht))
        _ ≤ hi t.castSucc := (hr2 _).le
        _ < u t := hu1 t
  · refine lt_of_le_of_lt ?_ (hr1 _)
    rw [le_div_iff₀ hR]
    exact_mod_cast (hpts F.n (by omega)).2.2.2.2.2 rfl
  · obtain ⟨hl, hh, -⟩ := (hpts i (by omega)).2.2.2.2.1 i.2
    refine ⟨lt_of_le_of_lt ?_ (hr1 _), lt_of_lt_of_le (hr2 _) ?_⟩
    · rw [le_div_iff₀ hR]; exact_mod_cast hl
    · rw [div_le_iff₀ hR]; exact_mod_cast hh

end Family

end SmallIndexSubfactors.Translates
