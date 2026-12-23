/-
A smooth ideal triangulation of a manifold, read on its open subset `⊤`.
-/
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Surface.IdealTriangulation.Smooth

/-!
# Ideal triangulations of the open subset `⊤`

Notions of marked surfaces take an ideal triangulation of an open subset of the surface.  A
surface with no marked point is its own open subset `⊤`.

* `Surface.IdealTriangulation.onTop`: a triangulation read on the open subset `⊤`.
* `Surface.IdealTriangulation.IsSmooth.onTop`: it is smooth for the restricted orientation.
-/

open scoped Manifold ContDiff
open Module

noncomputable section

namespace Surface.IdealTriangulation

/-- An ideal triangulation of a space, read on its open subset `⊤`. -/
def onTop {F E S : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E) :
    IdealTriangulation (⊤ : TopologicalSpace.Opens S) F E :=
  T.congr
    { toFun := fun x => ⟨x, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }

/-- A smooth triangulation is smooth on the open subset `⊤` for the restricted orientation. -/
theorem IsSmooth.onTop {F E : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
    {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
    {o : Manifold.Orientation I S} {T : IdealTriangulation S F E} (h : T.IsSmooth I o) :
    T.onTop.IsSmooth I (o.restrictOpens ⊤) := by
  obtain ⟨hd, hg⟩ := h
  refine ⟨hd, fun f => ?_⟩
  obtain ⟨g, hgf, hgs, hgb⟩ := hg f
  let g' : EuclideanSpace ℝ (Fin 2) → (⊤ : TopologicalSpace.Opens S) := fun p => ⟨g p, trivial⟩
  have hsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ g'
      (planeToTriangle ⁻¹' idealTriangle) := fun p hp =>
    (ContMDiffWithinAt.subtypeVal_comp_iff (⊤ : TopologicalSpace.Opens S) g' _ _).1 (hgs p hp)
  refine ⟨g', fun p hp => Subtype.ext (hgf p hp), hsm, fun p hp => ?_⟩
  obtain ⟨b, hb, hbo⟩ := hgb p hp
  refine ⟨b, fun i => ?_, hbo⟩
  have hchain := mfderiv_comp_mfderivWithin p
    ((contMDiff_subtype_val (I := I) (n := 1) (g' p)).mdifferentiableAt one_ne_zero)
    ((hsm p hp).mdifferentiableWithinAt (by simp))
    (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (uniqueDiffOn_planeTriangle p hp))
  rw [Manifold.mfderiv_opens_subtype_val] at hchain
  refine (hb i).trans ?_
  change mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I (Subtype.val ∘ g') _ p _ = _
  rw [hchain]
  rfl

end Surface.IdealTriangulation
