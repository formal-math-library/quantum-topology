/-
The direction of a vector field in two frames of a three-manifold.
-/
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Orientation

/-!
# Change of frame for the direction of a vector field

Let `e` and `e'` be two smooth frames of the tangent bundle of a three-manifold, and let
`a i x` be the vector of the coefficients in the frame `e` of the field `e' i` at `x`.

* `SeibergWitten.exists_direction_eq_smul_sum`: the direction of a vector field `u` in the frame
  `e` is a positive multiple of the combination of the vectors `a i x` with the components of
  the direction of `u` in the frame `e'`.
* `SeibergWitten.contMDiff_coeff_frame`: the maps `a i` are smooth.
* `SeibergWitten.dotProduct_cross_coeff_frame_pos`: if the two frames define the same
  orientation at `x`, the triple product `a 0 x · (a 1 x × a 2 x)` is positive.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Manifold Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- The coefficients in the frame `e` of a vector are the combination of the coefficients of
the fields of a second frame `e'`, with the coefficients of the vector in `e'`. -/
theorem coeff_eq_sum_coeff_mul (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (x : M) (w : TangentSpace I x) :
    (fun k => he.coeff k x w) =
      ∑ i, he'.coeff i x w • fun k => he.coeff k x (e' i x) := by
  have h1 := he'.coeff_sum_eq (fun _ => w) (mem_univ x)
  funext k
  conv_lhs => rw [h1]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  rfl

/-- **The direction of a vector field in two frames.**  The direction of `u` in the frame `e`
is a positive multiple of the combination, with the components of the direction of `u` in a
second frame `e'`, of the coefficient vectors of the fields of `e'` in the frame `e`. -/
theorem exists_direction_eq_smul_sum (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (u : (x : M) → TangentSpace I x) {x : M}
    (hx : u x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ direction he u x =
      c • ∑ i, direction he' u x i • fun k => he.coeff k x (e' i x) := by
  have hS := sum_sq_coeff_ne_zero he hx
  have hS' := sum_sq_coeff_ne_zero he' hx
  have hS0 : 0 < ∑ j, he.coeff j x (u x) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hS)
  have hS0' : 0 < ∑ j, he'.coeff j x (u x) ^ 2 :=
    lt_of_le_of_ne (Finset.sum_nonneg fun j _ => sq_nonneg _) (Ne.symm hS')
  refine ⟨(Real.sqrt (∑ j, he.coeff j x (u x) ^ 2))⁻¹ * Real.sqrt (∑ j, he'.coeff j x (u x) ^ 2),
    mul_pos (inv_pos.2 (Real.sqrt_pos.2 hS0)) (Real.sqrt_pos.2 hS0'), ?_⟩
  have h1 : ∀ i, direction he' u x i =
      (Real.sqrt (∑ j, he'.coeff j x (u x) ^ 2))⁻¹ * he'.coeff i x (u x) := fun i => rfl
  have h2 : ∑ i, direction he' u x i • (fun k => he.coeff k x (e' i x)) =
      (Real.sqrt (∑ j, he'.coeff j x (u x) ^ 2))⁻¹ • fun k => he.coeff k x (u x) := by
    rw [coeff_eq_sum_coeff_mul he he' x (u x), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, mul_smul]
  rw [h2, smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hS0').ne', mul_one]
  rfl

/-- The coefficient vectors of the fields of a smooth frame in a second smooth frame are smooth
maps to the space of triples. -/
theorem contMDiff_coeff_frame (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) (i : Fin 3) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun x => fun k => he.coeff k x (e' i x)) :=
  Manifold.contMDiff_frame_coeff he (contMDiffOn_univ.1 (he'.contMDiffOn i))

/-- The coefficients in a frame are the coordinates in the basis of the frame at the point. -/
theorem coeff_eq_repr (he : IsLocalFrameOn I E ∞ e univ) (k : Fin 3) (x : M)
    (w : TangentSpace I x) : he.coeff k x w = (he.toBasisAt (mem_univ x)).repr w k := by
  rw [IsLocalFrameOn.coeff, dif_pos (mem_univ x)]
  rfl

/-- **Two frames with the same orientation.**  If two frames, indexed alike, define the same
orientation of the tangent space at `x`, the coefficient vectors `a 0, a 1, a 2` of the fields
of the second frame in the first have a positive triple product `a 0 · (a 1 × a 2)`: it is the
determinant of the second frame in the first. -/
theorem dotProduct_cross_coeff_frame_pos (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {ι' : Type*} [Fintype ι'] [DecidableEq ι']
    (σ : Fin 3 ≃ ι') {x : M}
    (h : ((he.toBasisAt (mem_univ x)).reindex σ).orientation =
      ((he'.toBasisAt (mem_univ x)).reindex σ).orientation) :
    0 < (fun k => he.coeff k x (e' 0 x)) ⬝ᵥ
      ((fun k => he.coeff k x (e' 1 x)) ⨯₃ (fun k => he.coeff k x (e' 2 x))) := by
  set b := he.toBasisAt (mem_univ x) with hb
  set b' := he'.toBasisAt (mem_univ x) with hb'
  have h1 : 0 < (b.reindex σ).det (b'.reindex σ) := (Basis.orientation_eq_iff_det_pos _ _).1 h
  have h2 : (b.reindex σ).det (b'.reindex σ) = b.det b' := by
    rw [Basis.det_reindex]
    congr 1
    funext i
    simp
  have h3 : b.det b' = (Matrix.of ![fun k => he.coeff k x (e' 0 x),
      fun k => he.coeff k x (e' 1 x), fun k => he.coeff k x (e' 2 x)]).det := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i k
    rw [Matrix.transpose_apply, Basis.toMatrix_apply]
    have h4 : b' i = e' i x := he'.toBasisAt_coe (mem_univ x) i
    rw [h4, ← coeff_eq_repr he k x (e' i x)]
    fin_cases i <;> rfl
  rw [triple_product_eq_det]
  rw [h2, h3] at h1
  exact h1

end SeibergWitten
