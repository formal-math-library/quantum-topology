/-
Charts of surfaces on convex sets.
-/
import Canon.TopManifold.Basic
import Mathlib.Analysis.Complex.Isometry

/-!
# Charts of surfaces on convex sets

Every point of a surface, perhaps with boundary, lies in the image of an open embedding of a convex
set of the plane.

## Main results

* `TopManifold.IsTopologicalManifold.exists_convex_chart`
-/

open Set Metric Topology

namespace TopManifold

variable {X : Type*} [TopologicalSpace X]

/-- A chart with values in a convex set gives one that is defined on a convex set of the plane. -/
theorem exists_convex_chart {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : Convex ℝ C)
    (Φ : OpenPartialHomeomorph X C) {x : X} (hx : x ∈ Φ.source) :
    ∃ (H : Set ℂ) (ψ : H → X), Convex ℝ H ∧ IsOpenEmbedding ψ ∧ x ∈ range ψ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 Φ.open_target (Φ x) (Φ.map_source hx)
  obtain ⟨L⟩ : Nonempty (ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv⟩
  let H : Set ℂ := L ⁻¹' (ball (Φ x : EuclideanSpace ℝ (Fin 2)) r ∩ C)
  let j : H → Φ.symm.source := fun z => ⟨⟨L z, z.2.2⟩, hball z.2.1⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨?_, ?_⟩
    · have : IsEmbedding fun z : H => L z := L.toHomeomorph.isEmbedding.comp .subtypeVal
      refine .of_comp ?_ (continuous_subtype_val.comp continuous_subtype_val) this
      exact ((L.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
    · have : range j = {y | (y.1 : EuclideanSpace ℝ (Fin 2)) ∈ ball (Φ x).1 r} := by
        ext y
        constructor
        · rintro ⟨z, rfl⟩
          exact z.2.1
        · intro hy
          exact ⟨⟨L.symm y.1, by
            rw [mem_preimage, L.apply_symm_apply]; exact ⟨hy, y.1.2⟩⟩,
            Subtype.ext (Subtype.ext (L.apply_symm_apply _))⟩
      rw [this]
      exact isOpen_ball.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hH : Convex ℝ H := ((convex_ball _ _).inter hC).linear_preimage
    (L.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
  have hx' : L.symm (Φ x) ∈ H := by
    rw [mem_preimage, L.apply_symm_apply]
    exact ⟨mem_ball_self hr, (Φ x).2⟩
  have hjx : (j ⟨_, hx'⟩).1 = Φ x := Subtype.ext (L.apply_symm_apply _)
  refine ⟨H, _, hH, Φ.symm.isOpenEmbedding_restrict.comp hj, ⟨_, hx'⟩, ?_⟩
  exact (congrArg Φ.symm hjx).trans (Φ.left_inv hx)

/-- **Charts of surfaces on convex sets.** -/
theorem IsTopologicalManifold.exists_convex_chart (hX : IsTopologicalManifold 2 X) (x : X) :
    ∃ (H : Set ℂ) (ψ : H → X), Convex ℝ H ∧ IsOpenEmbedding ψ ∧ x ∈ range ψ := by
  obtain ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, -⟩ := hX.2.2 x
  · exact TopManifold.exists_convex_chart convex_univ
      (Φ.transHomeomorph (Homeomorph.Set.univ _).symm) hΦ
  · exact TopManifold.exists_convex_chart (C := {y | 0 ≤ y 0})
      (convex_halfSpace_ge ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0) Φ hΦ

end TopManifold
