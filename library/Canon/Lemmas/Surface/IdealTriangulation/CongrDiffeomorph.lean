/-
Smooth ideal triangulations carried by diffeomorphisms.
-/
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Surface.IdealTriangulation.Smooth

/-!
# Transport of smooth ideal triangulations

An orientation-preserving diffeomorphism carries a smooth ideal triangulation to a smooth one.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Module

noncomputable section

namespace Surface

namespace IdealTriangulation

/-- The orientation of the image of a reindexed basis. -/
private theorem orientation_map_reindex {V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {n a c : ℕ} (b : Basis (Fin n) ℝ V) (A : V ≃ₗ[ℝ] W) (h₀ : n = a)
    (h₁ : a = c) (h₂ : n = c) :
    ((b.map A).reindex (finCongr h₂)).orientation = _root_.Orientation.reindex ℝ W (finCongr h₁)
      (_root_.Orientation.map (Fin a) A (b.reindex (finCongr h₀)).orientation) := by
  subst h₀ h₁
  rw [← Basis.orientation_map, ← Basis.orientation_reindex]
  congr 1
  ext i
  simp

section Transport

variable {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']

/-- A smooth ideal triangulation is carried by an orientation-preserving diffeomorphism to a
smooth ideal triangulation of a target surface charted over any model of dimension two. -/
theorem IsSmooth.congr_diffeomorph_of_finrank_eq {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E'' H'}
    {S'' : Type*} [TopologicalSpace S''] [ChartedSpace H' S''] [IsManifold J ∞ S'']
    (hJ : finrank ℝ E'' = 2) {T : IdealTriangulation S F E} {o : Manifold.Orientation I S}
    {o' : Manifold.Orientation J S''} (h : T.IsSmooth I o) (Φ : S ≃ₘ^∞⟮I, J⟯ S'')
    (hΦ : o.Preserves o' Φ) : (T.congr Φ.toHomeomorph).IsSmooth J o' := by
  obtain ⟨hdim, hf⟩ := h
  refine ⟨hJ, fun f => ?_⟩
  obtain ⟨g, hg, hsm, hb⟩ := hf f
  refine ⟨Φ ∘ g, fun p hp => ?_, Φ.contMDiff.comp_contMDiffOn hsm, fun p hp => ?_⟩
  · rw [congr_faceMap, Function.comp_apply, hg p hp]
    rfl
  · obtain ⟨b, hb1, hb2⟩ := hb p hp
    obtain ⟨A, hA, hAo⟩ := hΦ (g p)
    have hchain : mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J (Φ ∘ g)
        (planeToTriangle ⁻¹' idealTriangle) p =
        (mfderiv I J Φ (g p)).comp
          (mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I g
            (planeToTriangle ⁻¹' idealTriangle) p) :=
      mfderiv_comp_mfderivWithin p (Φ.contMDiff.mdifferentiableAt (by simp))
        ((hsm p hp).mdifferentiableWithinAt (by simp))
        (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
    refine ⟨b.map A, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hA, hb1 i, hchain]
      rfl
    · change _ = o'.toFun (Φ (g p))
      rw [← hAo, ← hb2]
      exact orientation_map_reindex b A hdim.symm _ hJ.symm

/-- A smooth ideal triangulation is carried by an orientation-preserving diffeomorphism to a
smooth ideal triangulation of the target surface. -/
theorem IsSmooth.congr_diffeomorph {T : IdealTriangulation S F E} {o : Manifold.Orientation I S}
    {o' : Manifold.Orientation I S'} (h : T.IsSmooth I o) (Φ : S ≃ₘ^∞⟮I, I⟯ S')
    (hΦ : o.Preserves o' Φ) : (T.congr Φ.toHomeomorph).IsSmooth I o' :=
  h.congr_diffeomorph_of_finrank_eq h.1 Φ hΦ

end Transport

end IdealTriangulation

end Surface
