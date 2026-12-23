/-
Exponential series and their difference quotients in complete algebras over `ℚ⟦h⟧`.
-/
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.QuantumSl2.TensorPowerLift
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# `exp (s h a)` and `(exp (h a / 2) - exp (-h a / 2)) / h` in a complete algebra

For an element `a` of a separated and complete `ℚ⟦h⟧`-algebra `B` we form the sums
`QuantumSl2.CartanSeries.expElt s a = ∑ hᵏ sᵏ aᵏ / k!` and
`QuantumSl2.CartanSeries.sinhQuot a = ∑ hᵏ ((1/2)^(k+1) - (-1/2)^(k+1)) a^(k+1) / (k+1)!`. They are the values
of `QuantumSl2.wordExpH` and, up to a scalar, of `QuantumSl2.cartanQuotient`.

The identities between them for commuting elements are transported from the power series ring
over `ℚ[x, y]`, in which `h` may be cancelled.

## Main statements

* `QuantumSl2.CartanSeries.expElt_mul_expElt`, `QuantumSl2.CartanSeries.expElt_add`: the two addition rules.
* `QuantumSl2.CartanSeries.sinhQuot_add`: `D (a + b) = exp (h a / 2) D b + D a exp (-h b / 2)`.
-/

noncomputable section

open PowerSeries

namespace QuantumSl2.CartanSeries

section Complete

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B]

/-- The element `exp (s h a)` of a complete algebra. -/
def expElt (s : ℚ) (a : B) : B :=
  Hadic.hsum (X : ℚ⟦X⟧) fun k => (C (s ^ k / k.factorial) : ℚ⟦X⟧) • a ^ k

/-- The element `(exp (h a / 2) - exp (-h a / 2)) / h` of a complete algebra. -/
def sinhQuot (a : B) : B :=
  Hadic.hsum (X : ℚ⟦X⟧) fun k =>
    (C (((1 / 2 : ℚ) ^ (k + 1) - (-1 / 2) ^ (k + 1)) / (k + 1).factorial) : ℚ⟦X⟧) • a ^ (k + 1)

/-- An element that semiconjugates `a` to `a'` semiconjugates their exponentials. -/
theorem semiconjBy_expElt {x a a' : B} (h : SemiconjBy x a a') (s : ℚ) :
    SemiconjBy x (expElt s a) (expElt s a') := by
  rw [SemiconjBy, expElt, expElt, Hadic.mul_hsum, Hadic.hsum_mul]
  exact Hadic.hsum_congr _ fun k => by rw [mul_smul_comm, smul_mul_assoc, (h.pow_right k).eq]

/-- The exponential of `a` commutes with what commutes with `a`. -/
theorem commute_expElt {x a : B} (h : Commute x a) (s : ℚ) : Commute x (expElt s a) :=
  semiconjBy_expElt h s

/-- An algebra homomorphism between complete algebras preserves `exp (s h a)`. -/
theorem map_expElt {B' : Type*} [Ring B'] [Algebra ℚ⟦X⟧ B']
    [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B'] (φ : B →ₐ[ℚ⟦X⟧] B') (s : ℚ) (a : B) :
    φ (expElt s a) = expElt s (φ a) := by
  rw [expElt, expElt, ← AlgHom.toLinearMap_apply, Hadic.map_hsum]
  exact Hadic.hsum_congr _ fun k => by rw [AlgHom.toLinearMap_apply, map_smul, map_pow]

/-- An algebra homomorphism between complete algebras preserves `sinhQuot`. -/
theorem map_sinhQuot {B' : Type*} [Ring B'] [Algebra ℚ⟦X⟧ B']
    [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B'] (φ : B →ₐ[ℚ⟦X⟧] B') (a : B) :
    φ (sinhQuot a) = sinhQuot (φ a) := by
  rw [sinhQuot, sinhQuot, ← AlgHom.toLinearMap_apply, Hadic.map_hsum]
  exact Hadic.hsum_congr _ fun k => by rw [AlgHom.toLinearMap_apply, map_smul, map_pow]

/-- `sinhQuot` of the opposite element is the opposite of `sinhQuot`. -/
theorem sinhQuot_op (a : B) : sinhQuot (MulOpposite.op a) = MulOpposite.op (sinhQuot a) := by
  rw [sinhQuot, sinhQuot, ← MulOpposite.coe_opLinearEquiv ℚ⟦X⟧, ← LinearEquiv.coe_coe,
    Hadic.map_hsum]
  exact Hadic.hsum_congr _ fun k => by simp

end Complete

section Pair

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B]

/-- The constants of `ℚ` in `B`. -/
def constHom : ℚ →+* B := (algebraMap ℚ⟦X⟧ B).comp C

/-- The constants are central. -/
theorem commute_constHom (q : ℚ) (x : B) : Commute (constHom (B := B) q) x :=
  Algebra.commutes _ x

/-- Evaluation of `ℚ[x, y]` at two commuting elements. -/
def evalPair {a b : B} (h : Commute a b) : Polynomial (Polynomial ℚ) →+* B :=
  Polynomial.eval₂RingHom'
    (Polynomial.eval₂RingHom' constHom a fun q => commute_constHom q a) b fun p => by
      induction p using Polynomial.induction_on' with
      | add p q hp hq => rw [map_add]; exact hp.add_left hq
      | monomial k c =>
        change Commute (Polynomial.eval₂ constHom a _) b
        rw [Polynomial.eval₂_monomial]
        exact (commute_constHom c b).mul_left (h.pow_left k)

/-- The variable `x` goes to the first element. -/
theorem evalPair_fst {a b : B} (h : Commute a b) :
    evalPair h (Polynomial.C Polynomial.X) = a := by
  simp [evalPair, Polynomial.eval₂RingHom'_apply]

/-- The variable `y` goes to the second element. -/
theorem evalPair_snd {a b : B} (h : Commute a b) : evalPair h Polynomial.X = b := by
  simp [evalPair, Polynomial.eval₂RingHom'_apply]

/-- A rational number goes to the constant. -/
theorem evalPair_algebraMap {a b : B} (h : Commute a b) (q : ℚ) :
    evalPair h (algebraMap ℚ (Polynomial (Polynomial ℚ)) q) = algebraMap ℚ⟦X⟧ B (C q) := by
  simp [evalPair, Polynomial.eval₂RingHom'_apply, constHom, Polynomial.algebraMap_apply]

end Pair

section Universal

variable {P : Type*} [CommRing P] [Algebra ℚ P]

/-- The power series `exp (s x h)`. -/
def expSeries (s : ℚ) (x : P) : P⟦X⟧ := rescale (algebraMap ℚ P s * x) (exp P)

/-- The power series `(exp (x h / 2) - exp (-x h / 2)) / h`. -/
def sinhSeries (x : P) : P⟦X⟧ :=
  mk fun k => coeff (k + 1) (expSeries (1 / 2) x - expSeries (-1 / 2) x)

/-- The defining property of `sinhSeries`. -/
theorem X_mul_sinhSeries (x : P) :
    X * sinhSeries x = expSeries (1 / 2) x - expSeries (-1 / 2) x := by
  ext k
  rcases k with _ | k
  · rw [coeff_zero_X_mul, map_sub]
    simp only [expSeries, coeff_rescale, pow_zero, one_mul, sub_self]
  · rw [coeff_succ_X_mul, sinhSeries, coeff_mk]

/-- `exp (s x h) exp (t x h) = exp ((s + t) x h)`. -/
theorem expSeries_mul_expSeries (s t : ℚ) (x : P) :
    expSeries s x * expSeries t x = expSeries (s + t) x := by
  rw [expSeries, expSeries, expSeries, exp_mul_exp_eq_exp_add, map_add, add_mul]

/-- `exp (s (x + y) h) = exp (s x h) exp (s y h)`. -/
theorem expSeries_add (s : ℚ) (x y : P) :
    expSeries s (x + y) = expSeries s x * expSeries s y := by
  rw [expSeries, expSeries, expSeries, exp_mul_exp_eq_exp_add, mul_add]

/-- The addition rule of `sinhSeries`, by cancelling `h`. -/
theorem sinhSeries_add [IsDomain P] (x y : P) :
    sinhSeries (x + y) =
      expSeries (1 / 2) x * sinhSeries y + sinhSeries x * expSeries (-1 / 2) y := by
  refine mul_left_cancel₀ (X_ne_zero (R := P)) ?_
  rw [mul_add, mul_left_comm, ← mul_assoc X (sinhSeries x), X_mul_sinhSeries, X_mul_sinhSeries,
    X_mul_sinhSeries, expSeries_add, expSeries_add]
  ring

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B]

/-- Evaluation of `expSeries` in a complete algebra. -/
theorem seriesEval_expSeries (ψ : P →+* B)
    (hψ : ∀ q, ψ (algebraMap ℚ P q) = algebraMap ℚ⟦X⟧ B (C q)) (s : ℚ) (x : P) :
    Hadic.seriesEval (X : ℚ⟦X⟧) ψ (expSeries s x) = expElt s (ψ x) := by
  rw [Hadic.seriesEval_apply, expElt]
  refine Hadic.hsum_congr _ fun k => ?_
  rw [expSeries, coeff_rescale, coeff_exp, mul_pow, mul_right_comm, ← map_pow, ← map_mul, map_mul,
    hψ, map_pow ψ, Algebra.smul_def, mul_one_div]

/-- Evaluation of `sinhSeries` in a complete algebra. -/
theorem seriesEval_sinhSeries (ψ : P →+* B)
    (hψ : ∀ q, ψ (algebraMap ℚ P q) = algebraMap ℚ⟦X⟧ B (C q)) (x : P) :
    Hadic.seriesEval (X : ℚ⟦X⟧) ψ (sinhSeries x) = sinhQuot (ψ x) := by
  rw [Hadic.seriesEval_apply, sinhQuot]
  refine Hadic.hsum_congr _ fun k => ?_
  rw [sinhSeries, coeff_mk, map_sub, expSeries, expSeries, coeff_rescale, coeff_rescale,
    coeff_exp, mul_pow, mul_pow, ← sub_mul, ← sub_mul, mul_right_comm, ← map_pow, ← map_pow,
    ← map_sub, ← map_mul, map_mul, hψ, map_pow ψ, Algebra.smul_def, mul_one_div]

end Universal

section Identities

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B]

/-- `exp (s h a) exp (t h a) = exp ((s + t) h a)`. -/
theorem expElt_mul_expElt (s t : ℚ) (a : B) :
    expElt s a * expElt t a = expElt (s + t) a := by
  have h := Commute.refl a
  rw [← evalPair_fst h, ← seriesEval_expSeries _ (evalPair_algebraMap h),
    ← seriesEval_expSeries _ (evalPair_algebraMap h),
    ← seriesEval_expSeries _ (evalPair_algebraMap h), ← map_mul, expSeries_mul_expSeries]

/-- `exp (0 h a) = 1`. -/
theorem expElt_zero (a : B) : expElt 0 a = 1 := by
  rw [expElt, ← Hadic.hsum_single (X : ℚ⟦X⟧) (1 : B)]
  refine Hadic.hsum_congr _ fun k => ?_
  rcases k with _ | k <;> simp

/-- `exp (s h 0) = 1`. -/
theorem expElt_apply_zero (s : ℚ) : expElt s (0 : B) = 1 := by
  rw [expElt, ← Hadic.hsum_single (X : ℚ⟦X⟧) (1 : B)]
  refine Hadic.hsum_congr _ fun k => ?_
  rcases k with _ | k <;> simp

/-- `sinhQuot 0 = 0`. -/
theorem sinhQuot_zero : sinhQuot (0 : B) = 0 := by
  rw [sinhQuot, ← Hadic.hsum_zero (X : ℚ⟦X⟧) (M := B)]
  exact Hadic.hsum_congr _ fun k => by simp

/-- `exp (s h (a + b)) = exp (s h a) exp (s h b)` for commuting `a`, `b`. -/
theorem expElt_add (s : ℚ) {a b : B} (h : Commute a b) :
    expElt s (a + b) = expElt s a * expElt s b := by
  have key := congrArg (Hadic.seriesEval (X : ℚ⟦X⟧) (evalPair h)) (expSeries_add s
    (Polynomial.C Polynomial.X : Polynomial (Polynomial ℚ)) Polynomial.X)
  simpa only [map_mul, map_add, seriesEval_expSeries _ (evalPair_algebraMap h), evalPair_fst,
    evalPair_snd] using key

/-- The addition rule of `sinhQuot` for commuting elements. -/
theorem sinhQuot_add {a b : B} (h : Commute a b) :
    sinhQuot (a + b) = expElt (1 / 2) a * sinhQuot b + sinhQuot a * expElt (-1 / 2) b := by
  have key := congrArg (Hadic.seriesEval (X : ℚ⟦X⟧) (evalPair h)) (sinhSeries_add
    (Polynomial.C Polynomial.X : Polynomial (Polynomial ℚ)) Polynomial.X)
  simpa only [map_mul, map_add, seriesEval_expSeries _ (evalPair_algebraMap h),
    seriesEval_sinhSeries _ (evalPair_algebraMap h), evalPair_fst, evalPair_snd] using key

/-- `sinhQuot` is odd. -/
theorem sinhQuot_neg (a : B) : sinhQuot (-a) = -sinhQuot a := by
  have h := sinhQuot_add ((Commute.refl a).neg_right)
  have hb : expElt (-1 / 2) (-a) = expElt (1 / 2) a :=
    Hadic.hsum_congr _ fun k => by
      rw [neg_pow, ← Algebra.smul_mul_assoc, Algebra.smul_def, Algebra.smul_def]
      have hk : ((-1 : B) ^ k) = algebraMap ℚ⟦X⟧ B ((-1) ^ k) := by simp
      rw [hk, ← map_mul, ← map_one C, ← map_neg, ← map_pow, ← map_mul, div_mul_eq_mul_div,
        ← mul_pow, show (-1 / 2 : ℚ) * -1 = 1 / 2 by norm_num]
  have hc : Commute (sinhQuot a) (expElt (1 / 2) a) := by
    refine commute_expElt ?_ _
    rw [Commute, SemiconjBy, sinhQuot, Hadic.mul_hsum, Hadic.hsum_mul]
    exact Hadic.hsum_congr _ fun k => by
      rw [smul_mul_assoc, mul_smul_comm, ← pow_succ, ← pow_succ']
  rw [add_neg_cancel, sinhQuot_zero, hb, hc.eq, ← mul_add] at h
  have h2 := congrArg (expElt (-1 / 2) a * ·) h.symm
  simp only [mul_zero, ← mul_assoc, expElt_mul_expElt] at h2
  rw [show (-1 / 2 : ℚ) + 1 / 2 = 0 by norm_num, expElt_zero, one_mul] at h2
  exact eq_neg_of_add_eq_zero_left h2

end Identities

end QuantumSl2.CartanSeries

end
