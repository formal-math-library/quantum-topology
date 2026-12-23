/-
The elements `K_i` of the h-adic quantum group as exponentials.
-/
import Canon.Hadic.Exp
import Canon.Lemmas.Hadic.ExpSeries
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# The elements `K_i` of `U_h(𝔤)` as exponentials

The elements `K_i` of `QuantumGroup.UhB k C t` are defined as values of the power series
`e^{X T s}` with coefficients in `k[T]`.  This file identifies such a value at an element `b` of
a complete algebra with the exponential `Hadic.exp` of `X s b`, the sum of the series
`∑ (X s b)^n / n!`.

* `QuantumGroup.UhB.cartanEval_exp_eq_exp`: the value at `b` of `e^{X T s}` is `exp (X s b)`.
* `QuantumGroup.UhB.K_eq_exp`, `QuantumGroup.UhB.K_inv_eq_exp`: the elements `K_i^{±1}` are the
  exponentials `exp (± d_i t h H_i)`.
-/

open PowerSeries

namespace QuantumGroup

namespace UhB

variable {k : Type*} [CommRing k] [Algebra ℚ k] {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

omit [Algebra ℚ k] in
/-- The value at `b` of the series `X T s` is `X s b`. -/
theorem cartanEval_cartanArg (b : B) (s : k⟦X⟧) :
    cartanEval k b (cartanArg k s) = (X * s : k⟦X⟧) • b := by
  rw [cartanArg, map_mul, map_mul, cartanEval_map_C, cartanEval, Hadic.seriesEval_X,
    Hadic.seriesEval_C, polyHom_X, smul_one_mul, smul_mul_assoc, ← Algebra.commutes,
    ← Algebra.smul_def, mul_smul]

/-- The coefficients of `f(a)` below `N`, for a series `a` without constant term over a
commutative ring, are those of the sum of the terms `fₘ aᵐ` over any finite set of indices that
contains the indices below `N`. -/
theorem _root_.Hadic.coeff_subst_eq_coeff_sum {R : Type*} [CommRing R] (f : R⟦X⟧) {a : R⟦X⟧}
    (ha : constantCoeff a = 0) {N : ℕ} {G : Finset ℕ} (hG : Finset.range N ⊆ G) {j : ℕ}
    (hj : j < N) :
    coeff j (f.subst a) = coeff j (∑ m ∈ G, (C (coeff m f) : R⟦X⟧) * a ^ m) := by
  have hpow : ∀ d : ℕ, j < d → coeff j (a ^ d) = 0 := fun d hd => by
    obtain ⟨c, rfl⟩ := X_dvd_iff.2 ha
    rw [mul_pow, coeff_X_pow_mul']
    simp [Nat.not_le.2 hd]
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' ha), map_sum,
    finsum_eq_sum_of_support_subset (s := G)]
  · exact Finset.sum_congr rfl fun d _ => by simp [coeff_C_mul]
  · intro d hd
    by_contra hdG
    refine hd ?_
    have hjd : j < d := by
      by_contra hcon
      exact hdG (hG (Finset.mem_range.2 (by omega)))
    simp [hpow d hjd]

/-- The value at `b` of the exponential series `e^{X T s}` is the exponential of `X s b`. -/
theorem cartanEval_exp_eq_exp (b : B) (s : k⟦X⟧) :
    cartanEval k b ((PowerSeries.exp (Polynomial k)).subst (cartanArg k s)) =
      Hadic.exp k ((X * s : k⟦X⟧) • b) := by
  refine (Hadic.tsum_eq_of_hasSum k ?_).symm
  intro N
  refine ⟨Finset.range N, fun G hG => ?_⟩
  have hterm : ∀ m : ℕ, (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧) •
      ((X * s : k⟦X⟧) • b) ^ m =
      cartanEval k b ((C (coeff m (PowerSeries.exp (Polynomial k))) : (Polynomial k)⟦X⟧) *
        cartanArg k s ^ m) := fun m => by
    rw [map_mul, map_pow, cartanEval_cartanArg, coeff_exp, cartanEval, Hadic.seriesEval_C,
      Algebra.smul_def]
    congr 1
    rw [one_div, IsScalarTower.algebraMap_apply ℚ k (Polynomial k), Polynomial.algebraMap_eq,
      polyHom_C]
  rw [Finset.sum_congr rfl fun m _ => hterm m, ← map_sum]
  exact Hadic.exists_seriesEval_sub_eq_smul (X : k⟦X⟧) (polyHom k b) _ _ N fun j hj =>
    Hadic.coeff_subst_eq_coeff_sum _ (constantCoeff_cartanArg k s) hG hj

variable {I : Type*} (k) (C : CartanDatum I) (t : k⟦X⟧)

/-- `K_i = exp (d_i t h H_i)`. -/
theorem K_eq_exp (i : I) :
    (K k C t i : UhB k C t) = Hadic.exp k ((X * (C.d i • t) : k⟦X⟧) • H k C t i) := by
  rw [K_eq_cartanEval, cartanEval_exp_eq_exp]

/-- `K_i⁻¹ = exp (-d_i t h H_i)`. -/
theorem K_inv_eq_exp (i : I) : (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
    Hadic.exp k ((X * -(C.d i • t) : k⟦X⟧) • H k C t i) := by
  have e : -cartanArg k (C.d i • t) = cartanArg k (-(C.d i • t)) := by
    simp [cartanArg]
  rw [K_inv_eq_cartanEval, e, cartanEval_exp_eq_exp]

end UhB

end QuantumGroup
