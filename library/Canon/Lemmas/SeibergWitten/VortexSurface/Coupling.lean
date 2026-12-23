/-
Two projections for the coupling of two equations.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The projections of a coupling

Let `χ` be a bounded operator on a Hilbert space, for example the multiplication by a cut-off
function, and `R` a set of vectors that `χ` fixes. We use the orthogonal projections to the
complement of the range of `χ` and to the closed span of `R`.

## Main result

* `SeibergWitten.VortexSurface.exists_projections`
-/

open scoped RealInnerProductSpace

namespace SeibergWitten.VortexSurface

universe u

/-- The projections `P` to the complement of the range of `χ` and `Q` to the limits of combinations
of the vectors in `R`, on which `χ` is the identity. -/
theorem exists_projections {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {χ : H →L[ℝ] H} {R : Set H} (hR : ∀ b ∈ R, χ b = b) :
    ∃ P Q : H →L[ℝ] H, (∀ x, P (χ x) = 0) ∧ (∀ x, ‖P x‖ ≤ ‖x‖) ∧
      (∀ x y, (∀ z, ⟪x, χ z⟫ = 0) → ⟪x, y⟫ = ⟪x, P y⟫) ∧ (∀ x y, ⟪Q x, y⟫ = ⟪x, Q y⟫) ∧
        (∀ x, Q (Q x) = Q x) ∧ (∀ x, χ (Q x) = Q x) ∧ (∀ b ∈ R, Q b = b) ∧
          ∀ {H' : Type u} [NormedAddCommGroup H'] [NormedSpace ℝ H'] (T : H →L[ℝ] H'),
            (∀ b ∈ R, T b = 0) → ∀ x, T (Q x) = 0 := by
  let K := (LinearMap.range (χ : H →ₗ[ℝ] H))ᗮ
  let S := (Submodule.span ℝ R).topologicalClosure
  have hS {H' : Type u} [NormedAddCommGroup H'] [NormedSpace ℝ H'] (T : H →L[ℝ] H')
      (hT : ∀ b ∈ R, T b = 0) (x : H) : T (S.starProjection x) = 0 := by
    have h1 : S ≤ LinearMap.ker (T : H →ₗ[ℝ] H') :=
      Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 hT) T.isClosed_ker
    exact h1 (S.starProjection_apply_mem x)
  refine ⟨K.starProjection, S.starProjection, fun x => ?_, K.norm_starProjection_apply_le,
    fun x y h => ?_, S.inner_starProjection_left_eq_right, fun x => ?_, fun x => ?_, fun b hb => ?_,
    hS⟩
  · rw [Submodule.starProjection_apply_eq_zero_iff]
    exact Submodule.le_orthogonal_orthogonal _ ⟨x, rfl⟩
  · rw [← K.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2]
    rintro _ ⟨z, rfl⟩
    rw [real_inner_comm]
    exact h z
  · exact Submodule.starProjection_eq_self_iff.2 (S.starProjection_apply_mem x)
  · refine sub_eq_zero.1 (hS (χ - .id ℝ H) (fun b hb => ?_) x)
    exact sub_eq_zero.2 (hR b hb)
  · exact Submodule.starProjection_eq_self_iff.2
      (Submodule.le_topologicalClosure _ (Submodule.subset_span hb))

end SeibergWitten.VortexSurface
