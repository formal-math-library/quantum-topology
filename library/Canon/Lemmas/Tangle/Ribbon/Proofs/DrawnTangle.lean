/-
The framed tangles that layered diagrams of directed strands draw.
-/
import Canon.Homfly.SkeinCategory
import Canon.Lemmas.Tangle.Ribbon.FTRibbon
import Canon.Lemmas.Tangle.Ribbon.Proofs.LayeredDiagram

/-!
# The framed tangle that a diagram draws

A layered diagram of directed strands draws a class of framed tangles, with the blackboard framing.
Every class is drawn by a diagram, and two diagrams draw the same class when they are framed
isotopic.

## Main definitions

* `TangleB.LayeredDiagram.drawn`: the class of framed tangles that a diagram draws.

## Main results

* `TangleB.LayeredDiagram.exists_drawn_eq`: every class of framed tangles is drawn.
* `TangleB.LayeredDiagram.framedIsotopic_of_drawn_eq`: diagrams of one class are framed isotopic.
* `TangleB.LayeredDiagram.drawn_parts`: the class of a diagram that is put together from parts.
-/

open CategoryTheory MonoidalCategory
open Autonomous.WordCat (Slab)
open Diagram.Layered Published2.Links.LayeredIsotopy

noncomputable section

namespace TangleB.LayeredDiagram

variable {u v w p q s t : List Bool} {B C D D' E M : List StrandLayer}

/-- The class of framed tangles that a diagram draws. -/
def drawn (D : List StrandLayer) (h : IsDiagram u D w) : FT.of u ⟶ FT.of w :=
  FT.classFunctor.map (RibbonCat.ofWord (D.map layerSlab) (isPath_map_layerSlab h))

/-- Regularly isotopic diagrams draw the same framed tangles. -/
theorem drawn_eq_of_isotopic (h : Isotopic u w D D') : drawn D h.1 = drawn D' h.2.1 :=
  congrArg FT.classFunctor.map (ofWord_eq_of_isotopic h)

/-- Diagrams that draw the same framed tangles are framed isotopic. -/
theorem framedIsotopic_of_drawn_eq (h : IsDiagram u D w) (h' : IsDiagram u D' w)
    (e : drawn D h = drawn D' h') : FramedIsotopic u w D D' :=
  framedIsotopic_of_ofWord_eq h h' (FT.classFunctor_map_injective e)

/-- Every class of framed tangles is drawn by a diagram. -/
theorem exists_drawn_eq (T : FT.of u ⟶ FT.of w) :
    ∃ (D : List StrandLayer) (h : IsDiagram u D w), drawn D h = T := by
  obtain ⟨f, rfl⟩ := FT.exists_classFunctor_map_eq (v := RibbonCat.ofList u)
    (w := RibbonCat.ofList w) T
  induction f using MonoidalQuotient.hom_induction with | _ f =>
  induction f using Autonomous.WordCat.hom_induction with | _ W =>
  exact ⟨W.slabs.map slabLayer, isDiagram_map_slabLayer.2 W.isPath,
    congrArg FT.classFunctor.map
      (RibbonCat.ofWord_congr (map_layerSlab_map_slabLayer _) _ W.isPath)⟩

/-- A diagram above another one. -/
theorem drawn_append (h : IsDiagram u D v) (h' : IsDiagram v E w) :
    drawn (D ++ E) (isPath_append.2 ⟨v, h, h'⟩) = drawn D h ≫ drawn E h' := by
  refine Eq.trans (congrArg FT.classFunctor.map (RibbonCat.ofWord_congr List.map_append _
    ((isPath_map_layerSlab h).append (isPath_map_layerSlab h')))) ?_
  exact FT.classFunctor.map_comp (RibbonCat.ofWord _ (isPath_map_layerSlab h))
    (RibbonCat.ofWord _ (isPath_map_layerSlab h'))

/-- A diagram beside further strands. -/
theorem drawn_whisker (h : IsDiagram s M t)
    (h' : IsDiagram (p ++ (s ++ q)) (M.map (Layer.whisker p q)) (p ++ (t ++ q))) :
    drawn (M.map (Layer.whisker p q)) h' = FT.of p ◁ drawn M h ▷ FT.of q := by
  have e : (M.map (Layer.whisker p q)).map layerSlab =
      (M.map layerSlab).map (Slab.addLeft p ∘ Slab.addRight q) := by
    simp [layerSlab, Layer.whisker, Slab.addLeft, Slab.addRight, Function.comp_def]
  refine Eq.trans (congrArg FT.classFunctor.map ((RibbonCat.ofWord_congr e _
    (e ▸ isPath_map_layerSlab h')).trans
      (RibbonCat.ofWord_map p q (isPath_map_layerSlab h) _))) ?_
  exact (FT.classFunctor_map_whiskerLeft _ _).trans
    (congrArg (FT.of p ◁ ·) (FT.classFunctor_map_whiskerRight _ _))

/-- A diagram with a part beside further strands. -/
theorem drawn_parts (hB : IsDiagram u B (p ++ (s ++ q))) (hM : IsDiagram s M t)
    (hC : IsDiagram (p ++ (t ++ q)) C w) (hD : IsDiagram u D w)
    (e : D = B ++ M.map (Layer.whisker p q) ++ C) :
    drawn D hD = drawn B hB ≫ FT.of p ◁ drawn M hM ▷ FT.of q ≫ drawn C hC := by
  subst e
  have h : IsDiagram (p ++ (s ++ q)) (M.map (Layer.whisker p q)) (p ++ (t ++ q)) := by
    simpa using isPath_whisker p q hM
  rw [← drawn_whisker hM h, ← Category.assoc, ← drawn_append hB h, ← drawn_append]

/-- The positive crossing of two upward strands. -/
theorem drawn_cross :
    drawn _ (isDiagram_cross false false true) = (β_ (FT.of [false]) (FT.of [false])).hom := by
  refine Eq.trans ?_ (FT.classFunctor_map_braiding_hom [false] [false])
  exact congrArg FT.classFunctor.map (congrArg Iso.hom (RibbonCat.braiding_pt_pt false false)).symm

/-- The negative crossing of two upward strands. -/
theorem drawn_cross_inv :
    drawn _ (isDiagram_cross false false false) = (β_ (FT.of [false]) (FT.of [false])).inv :=
  congrArg Iso.inv (show FT.classFunctor.mapIso (RibbonCat.X false false) =
    β_ (FT.of [false]) (FT.of [false]) from Iso.ext drawn_cross)

/-- A positive curl on the right of an upward strand is a full turn. -/
theorem drawn_curlRight :
    drawn _ (isDiagram_curlRight true false) = FT.twist.hom.app (FT.of [false]) :=
  (FT.classFunctor_map_twistPt false).trans (FT.twistHom_singleton false).symm

/-- A positive curl on the left of an upward strand is a full turn. -/
theorem drawn_curlLeft :
    drawn _ (isDiagram_curlLeft true false) = FT.twist.hom.app (FT.of [false]) :=
  (congrArg FT.classFunctor.map (RibbonCat.curlL_pos false)).trans drawn_curlRight

/-- A circle of either direction is the trivial circle. -/
theorem drawn_circle (a : Bool) : drawn _ (isDiagram_circle a) = Homfly.circle := by
  have e : FT.classFunctor.map (RibbonCat.cup false ≫ RibbonCat.cap' false) = Homfly.circle :=
    (FT.classFunctor.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (FT.classFunctor_map_cup false) (FT.classFunctor_map_cap' false))
  cases a
  · exact e
  · refine (congrArg FT.classFunctor.map ?_).trans e
    change RibbonCat.cup' false ≫ RibbonCat.cap false = _
    rw [RibbonCat.cap'_eq, RibbonCat.cup'_eq, Category.assoc, Category.assoc]

end TangleB.LayeredDiagram

end
