/-
Orthonormal frames of contact forms near a given frame: linear algebra.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Adjusted frames

The derivative of a contact form on a three-dimensional space is given by a vector `N`, and the form
by a vector `B`.  A basis near an orthonormal one is changed, by explicit formulas, into a basis in
which the derivative is the area form of the planes orthogonal to a unit vector.

## Main definitions

* `SeibergWitten.VortexSurface.adjustedFrame N B u`: the new basis.
* `SeibergWitten.VortexSurface.frameData X v a`: the vectors `N` and `B` from an orthonormal basis.
* `SeibergWitten.VortexSurface.IsNearFrame`: the basis can be adjusted, with a small change.

## Main results

* `SeibergWitten.VortexSurface.sum_unitField_smul`,
  `SeibergWitten.VortexSurface.dotProduct_cross_adjustedFrame`: the new basis is orthonormal.
* `SeibergWitten.VortexSurface.adjustedFrame_eq`: orthonormal bases are not changed.
-/

open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The components, in the three vectors `u`, of the two-form dual to the vector `N`. -/
def areaField (N : Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  N ⬝ᵥ (u (k + 1) ⨯₃ u (k + 2))

/-- The factor that makes the vectors `u` unit. -/
def frameScale (N : Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ) : ℝ :=
  (areaField N u ⬝ᵥ areaField N u) ^ (-(1 / 4) : ℝ)

/-- The unit field. -/
def unitField (N : Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ) : Fin 3 → ℝ :=
  frameScale N u ^ 2 • areaField N u

/-- The frame. -/
def adjustedFrame (N B : Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ) (k : Fin 3) : Fin 3 → ℝ :=
  frameScale N u • u k + (unitField N u k *
    ((B ⬝ᵥ N)⁻¹ - frameScale N u ^ 3 * (u 0 ⬝ᵥ (u 1 ⨯₃ u 2)))) • N

variable {N B : Fin 3 → ℝ} {u : Fin 3 → Fin 3 → ℝ}

theorem frameScale_pow_four (h : areaField N u ≠ 0) :
    frameScale N u ^ 4 * (areaField N u ⬝ᵥ areaField N u) = 1 := by
  have h1 : 0 < areaField N u ⬝ᵥ areaField N u := by
    simpa using Matrix.dotProduct_star_self_pos_iff.2 h
  rw [frameScale, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]
  norm_num
  rw [Real.rpow_neg_one, inv_mul_cancel₀ h1.ne']

theorem dotProduct_unitField (h : areaField N u ≠ 0) :
    unitField N u ⬝ᵥ unitField N u = 1 := by
  rw [unitField, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul,
    ← frameScale_pow_four h]
  ring

/-- The product of the area field and the vectors. -/
theorem sum_areaField_smul (N : Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ) :
    ∑ k, areaField N u k • u k = (u 0 ⬝ᵥ (u 1 ⨯₃ u 2)) • N := by
  ext i
  simp only [areaField, Fin.sum_univ_three, cross_apply, Matrix.vec3_dotProduct, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_add, Fin.reduceAdd]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> ring

theorem dotProduct_cross_sum (N : Fin 3 → ℝ) (u : Fin 3 → Fin 3 → ℝ) (a b : Fin 3 → ℝ) :
    N ⬝ᵥ ((∑ k, a k • u k) ⨯₃ ∑ k, b k • u k) = areaField N u ⬝ᵥ (a ⨯₃ b) := by
  simp only [areaField, Fin.sum_univ_three, cross_apply, Matrix.vec3_dotProduct, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_add, Fin.reduceAdd]
  ring

theorem dotProduct_cross_adjustedFrame (a b : Fin 3 → ℝ) :
    N ⬝ᵥ ((∑ k, a k • adjustedFrame N B u k) ⨯₃ ∑ k, b k • adjustedFrame N B u k) =
      unitField N u ⬝ᵥ (a ⨯₃ b) := by
  have h1 (a : Fin 3 → ℝ) : ∃ r : ℝ, ∑ k, a k • adjustedFrame N B u k =
      frameScale N u • ∑ k, a k • u k + r • N := by
    refine ⟨∑ k, a k * (unitField N u k *
      ((B ⬝ᵥ N)⁻¹ - frameScale N u ^ 3 * (u 0 ⬝ᵥ (u 1 ⨯₃ u 2)))), ?_⟩
    simp only [adjustedFrame, smul_add, Finset.sum_add_distrib, Finset.smul_sum, Finset.sum_smul,
      smul_smul, mul_comm]
  obtain ⟨r, hr⟩ := h1 a
  obtain ⟨s, hs⟩ := h1 b
  rw [hr, hs]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self,
    dotProduct_add, dotProduct_smul, dot_self_cross, dot_cross_self, smul_zero, add_zero,
    dotProduct_cross_sum, unitField, smul_dotProduct, smul_eq_mul]
  ring

theorem sum_unitField_smul (h : areaField N u ≠ 0) :
    ∑ k, unitField N u k • adjustedFrame N B u k = (B ⬝ᵥ N)⁻¹ • N := by
  have h1 := dotProduct_unitField h
  have h2 := sum_areaField_smul N u
  have h3 : ∑ k, unitField N u k • u k =
      (frameScale N u ^ 2 * (u 0 ⬝ᵥ (u 1 ⨯₃ u 2))) • N := by
    rw [mul_smul, ← h2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => (smul_smul _ _ _).symm
  simp only [adjustedFrame, smul_add, Finset.sum_add_distrib, smul_comm (_ : ℝ) (frameScale N u),
    ← Finset.smul_sum, h3]
  simp only [smul_smul, ← Finset.sum_smul, ← mul_assoc, ← Finset.sum_mul]
  rw [show ∑ i, unitField N u i * unitField N u i = 1 from h1, one_mul, ← add_smul]
  congr 1
  ring

/-- Orthonormal frames are not changed. -/
theorem adjustedFrame_eq (h : areaField N u ⬝ᵥ areaField N u = 1)
    (hB : (B ⬝ᵥ N) * (u 0 ⬝ᵥ (u 1 ⨯₃ u 2)) = 1) :
    unitField N u = areaField N u ∧ adjustedFrame N B u = u := by
  have h1 : frameScale N u = 1 := by rw [frameScale, h, Real.one_rpow]
  refine ⟨by rw [unitField, h1, one_pow, one_smul], funext fun k => ?_⟩
  rw [adjustedFrame, h1, one_pow, one_smul, one_mul, inv_eq_of_mul_eq_one_right hB, sub_self,
    mul_zero, zero_smul, add_zero]

variable {X : Fin 3 → Fin 3 → ℝ} {v a : Fin 3 → ℝ}

/-- The components, in a frame, of the Reeb field and the contact form with components `v` and `a`
in the orthonormal frame `X`. -/
def frameData (X : Fin 3 → Fin 3 → ℝ) (v a : Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
  ((X 0 ⬝ᵥ (X 1 ⨯₃ X 2))⁻¹ • ∑ k, v k • X k,
    (X 0 ⬝ᵥ (X 1 ⨯₃ X 2))⁻¹ • ∑ k, a k • (X (k + 1) ⨯₃ X (k + 2)), X)

theorem frameData_eq {N B : Fin 3 → ℝ} (hX : X 0 ⬝ᵥ (X 1 ⨯₃ X 2) ≠ 0) :
    frameData X (areaField N X) (fun k => B ⬝ᵥ X k) = (N, B, X) := by
  have h1 : ∑ k, (B ⬝ᵥ X k) • (X (k + 1) ⨯₃ X (k + 2)) = (X 0 ⬝ᵥ (X 1 ⨯₃ X 2)) • B := by
    ext i
    simp only [Fin.sum_univ_three, cross_apply, Matrix.vec3_dotProduct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_add, Fin.reduceAdd]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring
  rw [frameData, sum_areaField_smul, h1, inv_smul_smul₀ hX, inv_smul_smul₀ hX]

theorem adjustedFrame_frameData (hX : X 0 ⬝ᵥ (X 1 ⨯₃ X 2) ≠ 0) (hv : v ⬝ᵥ v = 1)
    (ha : a ⬝ᵥ v = 1) : unitField (frameData X v a).1 X = v ∧
      adjustedFrame (frameData X v a).1 (frameData X v a).2.1 X = X := by
  have h1 : areaField (frameData X v a).1 X = v := by
    ext i
    have h2 : (∑ k, v k • X k) ⬝ᵥ (X (i + 1) ⨯₃ X (i + 2)) = (X 0 ⬝ᵥ (X 1 ⨯₃ X 2)) * v i := by
      simp only [Fin.sum_univ_three, cross_apply, Matrix.vec3_dotProduct, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, zero_add,
        Fin.reduceAdd] <;> ring
    rw [areaField, frameData, smul_dotProduct, h2, smul_eq_mul, inv_mul_cancel_left₀ hX]
  have h3 : (∑ k, a k • (X (k + 1) ⨯₃ X (k + 2))) ⬝ᵥ ∑ k, v k • X k =
      (X 0 ⬝ᵥ (X 1 ⨯₃ X 2)) * (a ⬝ᵥ v) := by
    simp only [Fin.sum_univ_three, cross_apply, Matrix.vec3_dotProduct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_add, Fin.reduceAdd]
    ring
  have h4 := adjustedFrame_eq (N := (frameData X v a).1) (B := (frameData X v a).2.1) (u := X)
    (by rw [h1, hv]) (by
      rw [frameData, smul_dotProduct, dotProduct_smul, h3, ha, mul_one, smul_eq_mul, smul_eq_mul,
        inv_mul_cancel₀ hX, mul_one, inv_mul_cancel₀ hX])
  exact ⟨h4.1.trans h1, h4.2⟩

theorem contDiff_areaField : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) =>
    areaField q.1 q.2 := by
  refine contDiff_pi.2 fun k => ?_
  simp only [areaField, cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  fun_prop

theorem contDiffAt_frameData {q : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (h : q.1 0 ⬝ᵥ (q.1 1 ⨯₃ q.1 2) ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      frameData q.1 q.2.1 q.2.2) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      (q.1 0 ⬝ᵥ (q.1 1 ⨯₃ q.1 2))⁻¹) q := by
    refine ContDiffAt.inv ?_ h
    simp only [cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fun_prop
  have h2 : ContDiff ℝ ∞ fun q : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ∑ k, q.2.1 k • q.1 k := by fun_prop
  have h3 : ContDiff ℝ ∞ fun q : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
      ∑ k, q.2.2 k • (q.1 (k + 1) ⨯₃ q.1 (k + 2)) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> simp only [Finset.sum_apply, Pi.smul_apply, cross_apply, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> fun_prop
  exact (h1.smul h2.contDiffAt).prodMk ((h1.smul h3.contDiffAt).prodMk contDiffAt_fst)

/-- The Reeb field and the adjusted frame. -/
def adjust (q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) :
    (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) :=
  (unitField q.1 q.2.2, adjustedFrame q.1 q.2.1 q.2.2)

theorem contDiffAt_adjust {q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)}
    (h : areaField q.1 q.2.2 ≠ 0) (hB : q.2.1 ⬝ᵥ q.1 ≠ 0) : ContDiffAt ℝ ∞ adjust q := by
  have h1 : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) =>
      areaField q.1 q.2.2 :=
    contDiff_areaField.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) =>
      areaField q.1 q.2.2 ⬝ᵥ areaField q.1 q.2.2 := by
    simp only [Matrix.vec3_dotProduct]
    fun_prop
  have h3 : ContDiffAt ℝ ∞ (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) =>
      frameScale q.1 q.2.2) q :=
    h2.contDiffAt.rpow_const_of_ne (by simpa using h)
  have h4 : ContDiffAt ℝ ∞ (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) =>
      unitField q.1 q.2.2) q := (h3.pow 2).smul h1.contDiffAt
  have h5 : ContDiffAt ℝ ∞ (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) =>
      (q.2.1 ⬝ᵥ q.1)⁻¹) q := by
    refine ContDiffAt.inv ?_ hB
    simp only [Matrix.vec3_dotProduct]
    fun_prop
  have h6 : ContDiff ℝ ∞ (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ) =>
      q.2.2 0 ⬝ᵥ (q.2.2 1 ⨯₃ q.2.2 2)) := by
    simp only [cross_apply, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    fun_prop
  refine h4.prodMk (contDiffAt_pi.2 fun k => ?_)
  exact (h3.smul (by fun_prop)).add (((contDiffAt_pi.1 h4 k).mul
    (h5.sub ((h3.pow 3).mul h6.contDiffAt))).smul contDiffAt_fst)

/-- The frame can be adjusted, and the adjusted frame is near the given one. -/
structure IsNearFrame (w : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → Fin 3 → ℝ)) : Prop where
  areaField_ne_zero : areaField w.1 w.2.2 ≠ 0
  dotProduct_ne_zero : w.2.1 ⬝ᵥ w.1 ≠ 0
  half_le_det : 1 / 2 ≤ (Matrix.of (adjust w).2).det
  norm_le : ‖adjust w‖ ≤ 2

end SeibergWitten.VortexSurface
