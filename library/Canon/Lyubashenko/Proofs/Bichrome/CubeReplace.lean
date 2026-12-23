import Canon.Bridge.Proofs.CGP.State.Recolour.StraightRow
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourSubstitution
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Layered
import Canon.Other.Proofs.Lemmas.Skein.KinkValue
import Canon.Other.Proofs.Lemmas.Skein.PlaneGraphs.Associator
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ReplaceInCube
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Recolour

/-!
# Replacing the diagram of the standard cube

A closed graph in space that shows a sliced diagram in the standard cube and goes straight on
below and above it can be changed in the cube alone to show any diagram with the same ends.

## Main results

* `Canon.Skein.exists_graph_replace_in_cube`
* `Canon.Skein.RibbonPicture.mapColours_ofGraph_eq_self`
-/

open CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Skein

open RibbonExamples (Space)

universe v u

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- **The diagram of the standard cube can be replaced** by any one with the same ends. -/
theorem exists_graph_replace_in_cube (T : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space)
    {s t : List (TangleEnd κ)} {d : SlicedTangle κ Coupon s t}
    (hin : IsDrawing ((RibbonPicture.ofGraph T.1).restrict closedBox) d) {δ : ℝ} (hδ : 0 < δ)
    {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
    (hs : IsStraightRow (RibbonPicture.ofGraph T.1) s x (-(1 + δ)) (-1))
    (ht : IsStraightRow (RibbonPicture.ofGraph T.1) t x' 1 (1 + δ))
    (d' : SlicedTangle κ Coupon s t) :
    ∃ T' : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) Space,
      (RibbonPicture.ofGraph T'.1).restrict closedBoxᶜ =
        (RibbonPicture.ofGraph T.1).restrict closedBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph T'.1).restrict closedBox) d' ∧
      IsStraightRow (RibbonPicture.ofGraph T'.1) s x (-(1 + δ)) (-1) ∧
      IsStraightRow (RibbonPicture.ofGraph T'.1) t x' 1 (1 + δ) := by
  have hcol : closedBox ⊆ columnBox (-(1 + δ)) (1 + δ) := closedBox_subset_columnBox hδ.le
  have hlo : columnBox (-(1 + δ)) (-1) ⊆ columnBox (-(1 + δ)) (1 + δ) :=
    columnBox_subset le_rfl (by linarith)
  have hhi : columnBox 1 (1 + δ) ⊆ columnBox (-(1 + δ)) (1 + δ) :=
    columnBox_subset (by linarith) le_rfl
  set P := (RibbonPicture.ofGraph T.1).restrict (columnBox (-(1 + δ)) (1 + δ))
  have hshow : ShowsInCube id T.1 d δ x x' P := by
    refine ⟨by rw [image_id, RibbonPicture.map_id_self], ?_, ?_, ?_⟩
    · rwa [RibbonPicture.restrict_restrict _ hcol]
    · exact hs.congr (RibbonPicture.restrict_restrict _ hlo)
    · exact ht.congr (RibbonPicture.restrict_restrict _ hhi)
  obtain ⟨G', P', hG', hout, hfree⟩ := hshow.exists_replace Closure.isPositiveEmbedding_identity hδ
    (fun i k m _ => (Fin.cast T.2 m).elim0) d'
  have hclosed : G'.numEnds = 0 := by
    by_contra h
    obtain ⟨i', k', m', -, -⟩ := hfree _ _ ⟨0, Nat.pos_of_ne_zero h⟩
      (G'.endpoint.apply_symm_apply (Sum.inr ⟨0, Nat.pos_of_ne_zero h⟩))
    exact (Fin.cast T.2 m').elim0
  have he : (RibbonPicture.ofGraph G').restrict (columnBox (-(1 + δ)) (1 + δ)) = P' := by
    simpa [RibbonPicture.map_id_self] using hG'.restrict_eq
  refine ⟨⟨G', hclosed⟩, by simpa using hout, ?_, hG'.below.congr ?_, hG'.above.congr ?_⟩
  · rw [← RibbonPicture.restrict_restrict _ hcol, he]
    exact hG'.isDrawing
  · rw [← RibbonPicture.restrict_restrict _ hlo, he]
  · rw [← RibbonPicture.restrict_restrict _ hhi, he]

namespace RibbonPicture

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Limits.HasZeroMorphisms C]

/-- Colours fixed on the strands of a graph leave its picture as it is. -/
theorem mapColours_ofGraph_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] (G : EmbeddedRibbonGraph C (CouponColour C) I M)
    {g : C → C} (hg : ∀ e, g (G.strandColour e) = G.strandColour e) :
    (ofGraph G).mapColours g (substituteBox g) = ofGraph G := by
  refine Prod.ext ((image_congr fun d hd => ?_).trans (image_id _))
    ((image_congr fun c hc => ?_).trans (image_id _))
  · obtain ⟨e, t, ht, r, hr, rfl⟩ := hd
    show RibbonPoint.mapEnd (Prod.map g _root_.id) _ = _
    simp [RibbonPoint.mapEnd, hg e]
  · obtain ⟨i, rfl⟩ := hc
    refine Prod.ext rfl (CouponLabel.mapColours_substituteBox _ fun a ha => ?_)
    obtain ⟨e, he⟩ := G.exists_edgeColour_eq i ha
    rw [← he]
    exact hg (.inr e)

/-- New colours act on each of two pictures taken together. -/
theorem mapColours_union {κ' : Type u}
    {Coupon' : List (TangleEnd κ') → List (TangleEnd κ') → Type v} (f : κ → κ')
    (g : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
      Coupon' (s.map (Prod.map f _root_.id)) (t.map (Prod.map f _root_.id)))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (P Q : RibbonPicture κ Coupon I M) :
    (P.union Q).mapColours f g = (P.mapColours f g).union (Q.mapColours f g) :=
  Prod.ext (image_union _ _ _) (image_union _ _ _)

end RibbonPicture

end Canon.Skein

end
