import Canon.Lemmas.QuantumTrace.Components.Restrict
import Canon.Surface.IdealTriangulation.Smooth
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation

/-!
# Smooth ideal triangulations and open and closed parts of the surface

An open and closed part of a smooth oriented surface is a smooth oriented surface, and an ideal
triangulation of the surface is smooth exactly when its restrictions to the parts of a
decomposition into open and closed sets are: smoothness is asked of each face.  So the
reductions to the connected components of the surface apply to the class of the smooth ideal
triangulations.

## Main statements

* `Surface.IdealTriangulation.IsSmooth.reindexBoth`: a smooth ideal triangulation stays smooth
  when its faces and its edges are re-indexed.
* `Surface.IdealTriangulation.IsSmooth.of_isRestriction`: a restriction of a smooth ideal
  triangulation to an open set is smooth.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Module

namespace Surface

namespace IdealTriangulation

section Restrict

variable {F E F₀ E₀ : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S}

/-- A smooth ideal triangulation stays smooth when its faces and its edges are re-indexed. -/
theorem IsSmooth.reindexBoth {F₁ E₁ : Type*} {T : IdealTriangulation S F E}
    (hT : T.IsSmooth I o) (φ : F₁ ≃ F) (ψ : E₁ ≃ E) : (T.reindexBoth φ ψ).IsSmooth I o :=
  ⟨hT.1, fun f => hT.2 (φ f)⟩

/-- A restriction of a smooth ideal triangulation to an open set is smooth, for the restricted
orientation. -/
theorem IsSmooth.of_isRestriction {T : IdealTriangulation S F E} (hT : T.IsSmooth I o)
    {U : Opens S} {T₀ : IdealTriangulation U F₀ E₀} {a : F₀ → F} {b : E₀ → E}
    (h : IsRestriction T (U : Set S) T₀ a b) : T₀.IsSmooth I (o.restrictOpens U) := by
  obtain ⟨hdim, hf⟩ := hT
  refine ⟨hdim, fun f => ?_⟩
  obtain ⟨g, hg, hsm, hb⟩ := hf (a f)
  classical
  let c : idealTriangle := ⟨sideAt 0 (1 / 2), sideAt_mem 0 (by norm_num) (by norm_num)⟩
  let g₀ : EuclideanSpace ℝ (Fin 2) → U := fun p =>
    if hp : planeToTriangle p ∈ idealTriangle then T₀.faceMap f ⟨planeToTriangle p, hp⟩
    else T₀.faceMap f c
  have hg₀ : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : planeToTriangle p ∈ idealTriangle),
      g₀ p = T₀.faceMap f ⟨planeToTriangle p, hp⟩ := fun p hp => dif_pos hp
  have hval : ∀ p ∈ planeToTriangle ⁻¹' idealTriangle, (Subtype.val ∘ g₀) p = g p :=
    fun p hp => by
      rw [Function.comp_apply, hg₀ p hp, hg p hp]
      exact h.faceMap_eq f _
  have hsm₀ : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g₀
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U g₀ _ p).1
      ((hsm p hp).congr (fun q hq => hval q hq) (hval p hp))
  refine ⟨g₀, hg₀, hsm₀, fun p hp => ?_⟩
  obtain ⟨β, hβ1, hβ2⟩ := hb p hp
  have huniq : UniqueMDiffWithinAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (planeToTriangle ⁻¹' idealTriangle) p :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp)
  have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (Subtype.val ∘ g₀)
      (planeToTriangle ⁻¹' idealTriangle) p =
      (mfderiv I I (Subtype.val : U → S) (g₀ p)).comp
        (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g₀
          (planeToTriangle ⁻¹' idealTriangle) p) :=
    mfderiv_comp_mfderivWithin p
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((hsm₀ p hp).mdifferentiableWithinAt (by simp)) huniq
  have hcongr : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (Subtype.val ∘ g₀)
      (planeToTriangle ⁻¹' idealTriangle) p =
      mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
        (planeToTriangle ⁻¹' idealTriangle) p :=
    mfderivWithin_congr (fun q hq => hval q hq) (hval p hp)
  let A : TangentSpace I (g p) ≃ₗ[ℝ] TangentSpace I (g₀ p) := LinearEquiv.refl ℝ E'
  refine ⟨β.map A, fun i => ?_, ?_⟩
  · have h1 := DFunLike.congr_fun (hcongr.symm.trans hchain)
      (EuclideanSpace.single i (1 : ℝ))
    rw [Manifold.mfderiv_opens_subtype_val] at h1
    exact (Basis.map_apply β A i).trans ((hβ1 i).trans h1)
  · have e1 : ((β.map A).reindex (finCongr hdim.symm)).orientation =
        Orientation.map (Fin (finrank ℝ E')) A
          (β.reindex (finCongr hdim.symm)).orientation := by
      rw [← Basis.orientation_map]
      rfl
    have e2 : Orientation.map (Fin (finrank ℝ E')) A
        (β.reindex (finCongr hdim.symm)).orientation =
        (β.reindex (finCongr hdim.symm)).orientation :=
      Manifold.Orientation.map_refl_apply _
    have e3 : (o.toFun (g p) : Orientation ℝ E' (Fin (finrank ℝ E'))) =
        o.toFun ((Subtype.val ∘ g₀) p) := by
      rw [hval p hp]
    exact e1.trans (e2.trans (hβ2.trans e3))

end Restrict

end IdealTriangulation

end Surface
