/-
Diffeomorphisms between surfaces with the same smooth ideal triangulation.
-/
import Canon.Lemmas.Skein.FiniteGeneration.ModelTransfer
import Canon.Lemmas.Surface.FlatComparison.Diffeomorph
import Canon.Lemmas.Surface.FlatComparison.SplitSquare
import Canon.Lemmas.Surface.IdealTriangulation.CongrDiffeomorph

/-!
# Surfaces with the same smooth ideal triangulation

Two smoothly triangulated surfaces with the same combinatorics are diffeomorphic, by a
diffeomorphism that carries faces to faces.

* `Surface.IdealTriangulation.IsSmooth.exists_diffeomorph_faceMap`
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace Surface.IdealTriangulation

open IdealRealization

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F E : Type*}
  {lam : IdealTriangulation S F E}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace H S'] [IsManifold I ∞ S']
  [BoundarylessManifold I S'] {o' : Manifold.Orientation I S'} {T : IdealTriangulation S' F E}

/-- **Surfaces with the same smooth ideal triangulation are diffeomorphic, face by face.**  Let two
oriented surfaces, the first one without boundary and charted over any model, have smooth ideal
triangulations with the same labels of the sides.  Some orientation-preserving diffeomorphism sends
every face of the first triangulation to the face of the second one with the same name, through a
homeomorphism of the ideal triangle which fixes the three sides pointwise. -/
theorem IsSmooth.exists_diffeomorph_faceMap (hT : T.IsSmooth I o') (h : lam.IsSmooth (𝓡∂ 2) o)
    (hside : T.side = lam.side) :
    ∃ Ψ : S' ≃ₘ^∞⟮I, 𝓡∂ 2⟯ S, o'.Preserves o Ψ ∧
      ∀ f, ∃ κ : idealTriangle ≃ₜ idealTriangle,
        (∀ x, Ψ (T.faceMap f x) = lam.faceMap f (κ x)) ∧
        ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 → κ x = x := by
  have hE : finrank ℝ V = 2 := hT.1
  obtain ⟨M, _, _, _, oM, Φ, hΦ⟩ := Manifold.exists_overHalfSpace (m := 2) hE o'
  have hM := hT.congr_diffeomorph_of_finrank_eq (by simp) Φ hΦ
  have hs : Fact (SideLeTwo lam.side) := ⟨lam.sideLeTwo⟩
  have hs' : Fact (SideLeTwo (T.congr Φ.toHomeomorph).side) := ⟨T.sideLeTwo⟩
  obtain ⟨Θ₁, h₁, hκ₁⟩ := h.exists_diffeomorph_idealRealization_faceMap
  obtain ⟨Θ₂, h₂, hκ₂⟩ := hM.exists_diffeomorph_idealRealization_faceMap
  obtain ⟨Ξ, h₃, hΞ⟩ := IdealRealization.exists_diffeomorph_of_eq
    (side := (T.congr Φ.toHomeomorph).side) (side' := lam.side) hside
  refine ⟨Φ.trans (Θ₂.symm.trans (Ξ.trans Θ₁)), hΦ.diffeomorph_trans
    (h₂.diffeomorph_symm.diffeomorph_trans (h₃.diffeomorph_trans h₁)), fun f => ?_⟩
  obtain ⟨κ₁, hκ₁, hf₁⟩ := hκ₁ f
  obtain ⟨κ₂, hκ₂, hf₂⟩ := hκ₂ f
  refine ⟨κ₂.symm.trans κ₁, fun x => ?_, fun k x hx => ?_⟩
  · have e : Φ (T.faceMap f x) = Θ₂ (IdealRealization.mk _ f (κ₂.symm x)) := by
      rw [hκ₂, Homeomorph.apply_symm_apply]
      rfl
    change Θ₁ (Ξ (Θ₂.symm (Φ (T.faceMap f x)))) = _
    rw [e, Diffeomorph.symm_apply_apply, hΞ, hκ₁]
    rfl
  · have e : κ₂.symm x = x := by rw [Homeomorph.symm_apply_eq, hf₂ k x hx]
    change κ₁ (κ₂.symm x) = x
    rw [e, hf₁ k x hx]

end Surface.IdealTriangulation
