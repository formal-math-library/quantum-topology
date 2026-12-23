/-
Two constant vectors independent of a moving one along a family of maps of rank four.
-/
import Canon.Lemmas.Knot.TubeExistenceCompact
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Normal vectors from constant vectors

Along a smooth family of linear maps of rank at least four and a smooth moving vector, a constant
vector is chosen whose image stays off the moving one, and then a second whose image stays off
the plane of both: each choice is one by the lemma of the general constant vector, applied after
projecting off the vectors already there.

## Main results

* `FloerAnalysis.LoopSurgery.exists_pair_independent`: the two vectors.
-/

open Function Module
open scoped ContDiff InnerProductSpace

noncomputable section

namespace FloerAnalysis.LoopSurgery

variable {V F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [FiniteDimensional ℝ F] in
/-- The projection onto the orthogonal complement of a moving line depends smoothly on the
time. -/
theorem contDiff_starProjection_orthogonal_singleton {u : ℝ → F} (hu : ContDiff ℝ ∞ u)
    (h0 : ∀ s, u s ≠ 0) : ContDiff ℝ ∞ fun s => (ℝ ∙ u s)ᗮ.starProjection := by
  have h : (fun s => (ℝ ∙ u s)ᗮ.starProjection) = fun s => ContinuousLinearMap.id ℝ F -
      (⟪u s, u s⟫_ℝ)⁻¹ • (innerSL ℝ (u s)).smulRight (u s) :=
    funext fun s => ContinuousLinearMap.ext fun y => by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_singleton,
        real_inner_self_eq_norm_sq]
      simp [div_eq_inv_mul, smul_smul]
  rw [h]
  refine contDiff_const.sub (ContDiff.smul ((hu.inner ℝ hu).inv fun s h =>
    h0 s (inner_self_eq_zero.1 h)) ?_)
  exact ((ContinuousLinearMap.smulRightL ℝ _ _).contDiff.comp
    ((innerSL ℝ).contDiff.comp hu)).clm_apply hu

/-- The projection off a line lowers a rank by one at most. -/
theorem finrank_range_le_starProjection_orthogonal_singleton (u : F) (Q : V →ₗ[ℝ] F) :
    finrank ℝ (LinearMap.range Q) ≤ finrank ℝ
      (LinearMap.range (((ℝ ∙ u)ᗮ.starProjection : F →ₗ[ℝ] F).comp Q)) + 1 := by
  have h := (((ℝ ∙ u)ᗮ.starProjection : F →ₗ[ℝ] F).domRestrict
    (LinearMap.range Q)).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp] at h
  have h2 : finrank ℝ (LinearMap.ker (((ℝ ∙ u)ᗮ.starProjection : F →ₗ[ℝ] F).domRestrict
      (LinearMap.range Q))) ≤ 1 := by
    rw [(Submodule.equivMapOfInjective _ (Submodule.subtype_injective _) _).finrank_eq]
    refine le_trans (Submodule.finrank_mono (t := ℝ ∙ u) ?_) ?_
    · rintro _ ⟨⟨y, _⟩, hy, rfl⟩
      rw [← Submodule.orthogonal_orthogonal (ℝ ∙ u)]
      exact (Submodule.starProjection_apply_eq_zero_iff _).1 hy
    · rcases eq_or_ne u 0 with rfl | hu
      · rw [Submodule.span_zero_singleton, finrank_bot]
        exact zero_le_one
      · exact (finrank_span_singleton hu).le
  omega

/-- **Two constant vectors**: a family of maps of rank at least four has two vectors whose images
stay independent of one another and of a moving vector. -/
theorem exists_pair_independent [FiniteDimensional ℝ V] {P : ℝ → V →L[ℝ] F}
    (hP : ContDiff ℝ ∞ P) {w : ℝ → F} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ s, w s ≠ 0)
    (hrank : ∀ s, 4 ≤ finrank ℝ (LinearMap.range (P s : V →ₗ[ℝ] F))) :
    ∃ c₁ c₂ : V, ∀ (s a b d : ℝ), a • w s + b • P s c₁ + d • P s c₂ = 0 →
      a = 0 ∧ b = 0 ∧ d = 0 := by
  let Q₁ : ℝ → V →L[ℝ] F := fun s => (ℝ ∙ w s)ᗮ.starProjection.comp (P s)
  have hQ₁ : ContDiff ℝ ∞ Q₁ := (contDiff_starProjection_orthogonal_singleton hw hw0).clm_comp hP
  have h₁ : ∀ s, 3 ≤ finrank ℝ (LinearMap.range (Q₁ s : V →ₗ[ℝ] F)) := fun s => by
    have hle : finrank ℝ (LinearMap.range (P s : V →ₗ[ℝ] F)) ≤
        finrank ℝ (LinearMap.range (Q₁ s : V →ₗ[ℝ] F)) + 1 :=
      finrank_range_le_starProjection_orthogonal_singleton (w s) (P s : V →ₗ[ℝ] F)
    linarith [hrank s]
  obtain ⟨c₁, hc₁⟩ := Knot.exists_forall_apply_ne_zero hQ₁ fun s => le_trans (by norm_num) (h₁ s)
  have hu : ContDiff ℝ ∞ fun s => Q₁ s c₁ := hQ₁.clm_apply contDiff_const
  let Q₂ : ℝ → V →L[ℝ] F := fun s => (ℝ ∙ Q₁ s c₁)ᗮ.starProjection.comp (Q₁ s)
  obtain ⟨c₂, hc₂⟩ := Knot.exists_forall_apply_ne_zero (Q := Q₂)
    ((contDiff_starProjection_orthogonal_singleton hu hc₁).clm_comp hQ₁) fun s => by
      have hle : finrank ℝ (LinearMap.range (Q₁ s : V →ₗ[ℝ] F)) ≤
          finrank ℝ (LinearMap.range (Q₂ s : V →ₗ[ℝ] F)) + 1 :=
        finrank_range_le_starProjection_orthogonal_singleton (Q₁ s c₁) (Q₁ s : V →ₗ[ℝ] F)
      linarith [h₁ s]
  refine ⟨c₁, c₂, fun s a b d h => ?_⟩
  have hkill : ∀ u : F, (ℝ ∙ u)ᗮ.starProjection u = 0 := fun u =>
    (Submodule.starProjection_apply_eq_zero_iff _).2
      (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _))
  have e₁ : b • Q₁ s c₁ + d • Q₁ s c₂ = 0 := by
    have := congrArg (ℝ ∙ w s)ᗮ.starProjection h
    rwa [map_add, map_add, map_smul, map_smul, map_smul, map_zero, hkill, smul_zero,
      zero_add] at this
  have e₂ : d • Q₂ s c₂ = 0 := by
    have := congrArg (ℝ ∙ Q₁ s c₁)ᗮ.starProjection e₁
    rwa [map_add, map_smul, map_smul, map_zero, hkill, smul_zero, zero_add] at this
  obtain rfl : d = 0 := (smul_eq_zero.1 e₂).resolve_right (hc₂ s)
  obtain rfl : b = 0 := (smul_eq_zero.1 (by simpa using e₁)).resolve_right (hc₁ s)
  exact ⟨(smul_eq_zero.1 (by simpa using h)).resolve_right (hw0 s), rfl, rfl⟩

end FloerAnalysis.LoopSurgery
