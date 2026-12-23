import Canon.Topology.VectorBundle.Framing
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Homotopic trivializations induce the same orientation of the fibres

Two trivializations `φ`, `ψ` of a real vector bundle with fibre `F` of finite dimension differ
over a point `p` by the linear automorphism `w ↦ ψ_p (φ_p⁻¹ w)` of `F`.  If the trivializations
are homotopic through trivializations, this automorphism has positive determinant: along the
homotopy its determinant is a continuous function of the parameter that never vanishes and is
`1` at the start.
-/

open Bundle Set

namespace Bundle.Framing

section Transition

variable {R B F : Type*}
variable [Semiring R] [TopologicalSpace B]
variable [TopologicalSpace F] [AddCommMonoid F] [Module R F]
variable {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
variable [∀ p, AddCommMonoid (E p)] [∀ p, Module R (E p)]

/-- Over every point, two trivializations of a bundle differ by a linear automorphism of the
fibre `F`. -/
theorem exists_linearEquiv_transition (φ ψ : Bundle.Framing R F E) (p : B) :
    ∃ A : F ≃ₗ[R] F, ∀ w : F, A w =
      (ψ.toTrivialization (φ.toTrivialization.toOpenPartialHomeomorph.symm (p, w))).2 := by
  have := φ.isLinear
  have := ψ.isLinear
  have hφ : p ∈ φ.toTrivialization.baseSet := φ.baseSet_eq_univ ▸ mem_univ p
  have hψ : p ∈ ψ.toTrivialization.baseSet := ψ.baseSet_eq_univ ▸ mem_univ p
  refine ⟨(φ.toTrivialization.linearEquivAt R p hφ).symm.trans
    (ψ.toTrivialization.linearEquivAt R p hψ), fun w => ?_⟩
  rw [LinearEquiv.trans_apply, Trivialization.linearEquivAt_symm_apply,
    Trivialization.linearEquivAt_apply, Trivialization.mk_symm _ hφ]

/-- A trivialization composed with its own inverse is the identity of `B × F`. -/
theorem toTrivialization_symm_apply (φ : Bundle.Framing R F E) (x : B × F) :
    φ.toTrivialization (φ.toTrivialization.toOpenPartialHomeomorph.symm x) = x :=
  φ.toTrivialization.apply_symm_apply <| by
    rw [φ.toTrivialization.target_eq, φ.baseSet_eq_univ, univ_prod_univ]; exact mem_univ x

end Transition

variable {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]

/-- Over every point, two trivializations of a bundle that are homotopic through trivializations
differ by a linear automorphism of the fibre `F` of positive determinant. -/
theorem exists_det_pos_of_homotopic {φ ψ : Bundle.Framing ℝ F E}
    (h : (Homotopic ℝ F E).r φ ψ) (p : B) :
    ∃ A : F ≃ₗ[ℝ] F,
      (∀ w : F, A w =
        (ψ.toTrivialization (φ.toTrivialization.toOpenPartialHomeomorph.symm (p, w))).2) ∧
        0 < LinearMap.det (A : F →ₗ[ℝ] F) := by
  obtain ⟨H, h0, h1, hH⟩ := h
  choose A hA using fun t : unitInterval => exists_linearEquiv_transition φ (H t) p
  refine ⟨A 1, fun w => by rw [hA, h1], ?_⟩
  -- the determinant of the transition is continuous along the homotopy
  have hcont : Continuous fun t : unitInterval => LinearMap.det (A t : F →ₗ[ℝ] F) := by
    let b := Module.finBasis ℝ F
    have e : (fun t : unitInterval => LinearMap.det (A t : F →ₗ[ℝ] F)) =
        fun t => (LinearMap.toMatrix b b (A t : F →ₗ[ℝ] F)).det := by
      funext t; rw [LinearMap.det_toMatrix]
    rw [e]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hA]
    exact (LinearMap.continuous_of_finiteDimensional (b.coord i)).comp
      (continuous_snd.comp (hH.comp (continuous_id.prodMk continuous_const)))
  -- it is `1` at the start
  have hone : LinearMap.det (A 0 : F →ₗ[ℝ] F) = 1 := by
    have e : (A 0 : F →ₗ[ℝ] F) = LinearMap.id := by
      ext w
      rw [LinearEquiv.coe_coe, hA, h0, toTrivialization_symm_apply, LinearMap.id_apply]
    rw [e, LinearMap.det_id]
  -- and never `0`, so it cannot be `≤ 0` at the end
  by_contra hneg
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0 hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.mp hneg, hone ▸ zero_le_one⟩)
  exact (A t).isUnit_det'.ne_zero ht

end Bundle.Framing
