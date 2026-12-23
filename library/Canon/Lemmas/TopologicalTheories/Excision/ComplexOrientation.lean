/-
A bifold with an almost complex structure is oriented.
-/
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Canon.TopologicalTheories.Excision.CylindricalEnd

/-!
# Orientation by an almost complex structure

An almost complex structure that induces the orientation of each chart makes all changes of charts
orientation preserving: they carry a complex basis to a complex basis.

## Main result

* `FarTopology.Excision.ComplexOrientation.isOriented_of_complexField`: the atlas is oriented.
-/

noncomputable section

namespace FarTopology.Excision.ComplexOrientation

open scoped Manifold ContDiff Matrix
open Set InstantonWeb

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric A}

/-- A square root of `-1` in dimension four has a basis of the form `v, J v, u, J u`. -/
theorem exists_det_ne_zero {J : Matrix (Fin 4) (Fin 4) ℝ} (hJ : J * J = -1) :
    ∃ v u : Fin 4 → ℝ, (Matrix.of ![v, J *ᵥ v, u, J *ᵥ u]).det ≠ 0 := by
  have hsq : ∀ w, J *ᵥ (J *ᵥ w) = -w := fun w => by
    rw [Matrix.mulVec_mulVec, hJ, Matrix.neg_mulVec, Matrix.one_mulVec]
  let v : Fin 4 → ℝ := Pi.single 0 1
  have hv : v ≠ 0 := by simp [v]
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → ℝ, u ∉ Submodule.span ℝ {v, J *ᵥ v} := by
    by_contra! h
    have htop : Submodule.span ℝ ({v, J *ᵥ v} : Set (Fin 4 → ℝ)) = ⊤ := Submodule.eq_top_iff'.2 h
    classical
    have hle := finrank_span_finset_le_card (R := ℝ) ({v, J *ᵥ v} : Finset (Fin 4 → ℝ))
    have hc : ((({v, J *ᵥ v} : Finset (Fin 4 → ℝ))) : Set (Fin 4 → ℝ)) = {v, J *ᵥ v} := by simp
    unfold Set.finrank at hle
    rw [hc, htop, finrank_top, Module.finrank_fin_fun] at hle
    exact absurd (hle.trans Finset.card_le_two) (by norm_num)
  refine ⟨v, u, fun h0 => ?_⟩
  obtain ⟨k, hk, hk0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have e : k 0 • v + k 1 • J *ᵥ v + k 2 • u + k 3 • J *ᵥ u = 0 := by
    rw [← hk0]
    funext m
    simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
  have e' : -(k 1) • v + k 0 • J *ᵥ v + -(k 3) • u + k 2 • J *ᵥ u = 0 := by
    have h := congrArg (fun w => J *ᵥ w) e
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hsq, Matrix.mulVec_zero] at h
    rw [← h]
    module
  have hcd : k 2 = 0 ∧ k 3 = 0 := by
    by_contra hne
    have hpos : k 2 ^ 2 + k 3 ^ 2 ≠ 0 := fun h =>
      hne ⟨by nlinarith [sq_nonneg (k 3)], by nlinarith [sq_nonneg (k 2)]⟩
    refine hu (Submodule.mem_span_pair.2 ⟨(-(k 2 * k 0) - k 3 * k 1) / (k 2 ^ 2 + k 3 ^ 2),
      (-(k 2 * k 1) + k 3 * k 0) / (k 2 ^ 2 + k 3 ^ 2), ?_⟩)
    refine smul_right_injective _ hpos ?_
    simp only [smul_add, smul_smul, mul_div_cancel₀ _ hpos]
    linear_combination (norm := module) -(k 2) • e + k 3 • e'
  rw [hcd.1, hcd.2] at e e'
  have hab : (k 0 ^ 2 + k 1 ^ 2) • v = 0 := by
    linear_combination (norm := module) k 0 • e - k 1 • e'
  have hab' := (smul_eq_zero.1 hab).resolve_right hv
  refine hk (funext fun m => ?_)
  fin_cases m
  · exact (show k 0 = 0 by nlinarith [sq_nonneg (k 1)])
  · exact (show k 1 = 0 by nlinarith [sq_nonneg (k 0)])
  · exact hcd.1
  · exact hcd.2

/-- An atlas with an almost complex structure is oriented. -/
theorem isOriented_of_complexField (J : ComplexField g) : A.IsOriented := by
  intro i j U ψ hl r hr
  set P := jacobian ψ r
  have hi : r ∈ A.domain i := hl.2.1 hr
  have hP : P.det ≠ 0 := fun h0 => by
    have h := congrArg Matrix.det (g.gram_lift i j U ψ hl r hr)
    rw [Matrix.det_mul, Matrix.det_mul, h0, mul_zero] at h
    exact (g.posDef_gram i r hi).det_pos.ne h
  obtain ⟨v, u, hd⟩ := exists_det_ne_zero (J.square i r hi)
  have hpos := lt_of_le_of_ne (J.positive i r hi v u) hd.symm
  have h := J.positive j (ψ r) (hl.2.2.1 hr) (P *ᵥ v) (P *ᵥ u)
  have e : Matrix.of ![P *ᵥ v, J.toFun j (ψ r) *ᵥ (P *ᵥ v), P *ᵥ u,
      J.toFun j (ψ r) *ᵥ (P *ᵥ u)] =
      Matrix.of ![v, J.toFun i r *ᵥ v, u, J.toFun i r *ᵥ u] * Pᵀ := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← J.comm_lift i j U ψ hl r hr,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    ext a b
    fin_cases a <;>
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_four, P] <;> ring
  rw [e, Matrix.det_mul, Matrix.det_transpose] at h
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_right h hpos) hP.symm

end FarTopology.Excision.ComplexOrientation

end
