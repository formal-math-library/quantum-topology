/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.GraphFunctor
import Canon.FurtherTheory.GraphHQFT.SurgeryPresentation
import Canon.Lemmas.FurtherTheory.GraphHQFT.ClosedBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.CouponBraid
import Canon.Lemmas.FurtherTheory.GraphHQFT.PageHom

/-!
# The closed braid of a drawing

The boxes of a drawing, numbered in any way, make it a closed braid in the sense of coloured
`G`-graphs.  The functor of coloured `G`-graphs has the value of the drawing on it.

## Main results

* `Supplements.wordRow_numbered`: the braid closes up.
* `Supplements.endScalar_numbered`: the value of the functor.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FurtherTheory.GraphHQFT
open PivotalCategoryB (scalarTrace)

universe w w' v' v u

noncomputable section

namespace Supplements

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {P : ColouredXGraph S φ} {Q : SurgeryPresentation P.toXGraph} (D : Q.Drawing φ)
  (V : Fin Q.components → C) {m : ℕ} (e : P.toXGraph.Box Q.components ≃ Fin m)

/-- The page with numbered boxes has the same boxes. -/
theorem forall₂_numbered :
    List.Forall₂ (SameItem (fun i => D.boxHom V (e.symm i)) (D.boxHom V))
      (D.page.map (Sum.map e id)) D.page := by
  rw [List.forall₂_map_left_iff, List.forall₂_same]
  rintro (c | a) -
  · have h : ∀ c', c' = c → GGraph.labels φ D.tracks D.turn false c' =
        GGraph.labels φ D.tracks D.turn false c ∧ GGraph.labels φ D.tracks D.turn true c' =
          GGraph.labels φ D.tracks D.turn true c ∧ D.boxHom V c' ≍ D.boxHom V c := by
      rintro _ rfl
      exact ⟨rfl, rfl, .rfl⟩
    exact h _ (e.symm_apply_apply c)
  · exact ⟨rfl, rfl, .rfl⟩

/-- **The braid closes up.** -/
theorem wordRow_numbered :
    wordRow (signedDegree (Q.degree φ D.tracks D.linkTrack)) D.word
      (pageRow (fun i => GGraph.labels φ D.tracks D.turn true (e.symm i)) (fun _ => 1)
        (D.page.map (Sum.map e id))) =
      pageRow (fun i => GGraph.labels φ D.tracks D.turn false (e.symm i)) (fun _ => 1)
        (D.page.map (Sum.map e id)) := by
  obtain ⟨hi, ho, -⟩ := pageHom_heq (forall₂_numbered D (fun _ => 𝟙_ C) e)
  rw [← layerBottom_eq, ← layerTop_eq, layerBottom_one, layerTop_one, hi, D.row_eq, ho]
  exact D.wordRow_eq

/-- **The value of the functor** of coloured `G`-graphs is that of the drawing. -/
theorem endScalar_numbered (hS : S.IsGRibbon)
    (hV : ∀ i, S.grading.component (Q.linkDegree φ D.linkTrack i) (V i)) :
    endScalar k ((graphFunctor hS).map (GraphCat.homMk (closedBraid (D.colour_mem V hS hV)
      (fun i => D.boxHom V (e.symm i)) (fun _ => 1) D.word (D.page.map (Sum.map e id))
        (wordRow_numbered D e)))) = endScalar k (Q.graphValue D V hS hV) := by
  have hs := forall₂_numbered D V e
  obtain ⟨hi, ho, -⟩ := pageHom_heq hs
  have h₁ := hi.trans D.row_eq
  have h₂ := (congrArg (wordRow (signedDegree (Q.degree φ D.tracks D.linkTrack)) D.word) ho).trans
    D.wordRow_eq
  exact (endScalar_closedBraid _ _ _ _ _ _).trans ((scalarTrace_couponBraidHom _ _ _ _ D.label
    h₁ h₂ _).symm.trans (congrArg (scalarTrace k) (couponBraidHom_congr _ _ hs _ _ _ _ _)))

end Supplements

end
