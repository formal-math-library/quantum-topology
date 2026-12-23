import Canon.Lemmas.QuantumTrace.Components.MoveChain
import Canon.Lemmas.QuantumTrace.Components.Smooth

/-!
# Smoothness of a triangulation put together from a part and the other faces

## Main statements

* `Surface.IdealTriangulation.IsSmooth.of_isRestriction_of_sameFace`: an ideal triangulation
  with a smooth restriction to an open set and the faces of a smooth ideal triangulation
  elsewhere is smooth.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Module

namespace Surface.IdealTriangulation

variable {F E F₀ E₀ : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- An ideal triangulation whose restriction to an open set is smooth, for the restricted
orientation, and whose other faces are faces of a smooth ideal triangulation, is smooth. -/
theorem IsSmooth.of_isRestriction_of_sameFace {T T' : IdealTriangulation S F E}
    (hT : T.IsSmooth I o) {U : Opens S} {T₁ : IdealTriangulation U F₀ E₀} {a : F₀ → F}
    {b : E₀ → E} (h' : IsRestriction T' (U : Set S) T₁ a b)
    (hout : ∀ f ∉ range a, SameFace T T' f) (hT₁ : T₁.IsSmooth I (o.restrictOpens U)) :
    T'.IsSmooth I o := by
  obtain ⟨hdim, hf⟩ := hT
  refine ⟨hdim, fun f => ?_⟩
  by_cases hfa : f ∈ range a
  · obtain ⟨f₀, rfl⟩ := hfa
    obtain ⟨g₀, hg₀, hsm₀, hb₀⟩ := hT₁.2 f₀
    refine ⟨Subtype.val ∘ g₀, fun p hp => ?_, contMDiff_subtype_val.comp_contMDiffOn hsm₀,
      fun p hp => ?_⟩
    · rw [Function.comp_apply, hg₀ p hp]
      exact h'.faceMap_eq f₀ _
    · obtain ⟨β, hβ1, hβ2⟩ := hb₀ p hp
      have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (Subtype.val ∘ g₀)
          (planeToTriangle ⁻¹' idealTriangle) p =
          (mfderiv I I (Subtype.val : U → S) (g₀ p)).comp
            (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g₀
              (planeToTriangle ⁻¹' idealTriangle) p) :=
        mfderiv_comp_mfderivWithin p
          ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
          ((hsm₀ p hp).mdifferentiableWithinAt (by simp))
          (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
      let A : TangentSpace I (g₀ p) ≃ₗ[ℝ] TangentSpace I ((Subtype.val ∘ g₀) p) :=
        LinearEquiv.refl ℝ E'
      refine ⟨β.map A, fun i => ?_, ?_⟩
      · have h1 := DFunLike.congr_fun hchain (EuclideanSpace.single i (1 : ℝ))
        rw [Manifold.mfderiv_opens_subtype_val] at h1
        exact (Basis.map_apply β A i).trans ((hβ1 i).trans h1.symm)
      · have e1 : ((β.map A).reindex (finCongr hdim.symm)).orientation =
            Orientation.map (Fin (finrank ℝ E')) A
              (β.reindex (finCongr hdim.symm)).orientation := by
          rw [← Basis.orientation_map]
          rfl
        have e2 : Orientation.map (Fin (finrank ℝ E')) A
            (β.reindex (finCongr hdim.symm)).orientation =
            (β.reindex (finCongr hdim.symm)).orientation :=
          Manifold.Orientation.map_refl_apply _
        exact e1.trans (e2.trans hβ2)
  · obtain ⟨g, hg, hsm, hb⟩ := hf f
    exact ⟨g, fun p hp => (hg p hp).trans (congrFun (hout f hfa).2 _), hsm, hb⟩

end Surface.IdealTriangulation
