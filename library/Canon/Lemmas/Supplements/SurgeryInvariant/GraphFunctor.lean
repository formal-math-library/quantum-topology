/-
The coloured invariant of a closed braid as a value of the functor of coloured G-graphs.
-/
import Canon.FurtherTheory.GraphHQFT.GraphFunctor
import Canon.Lemmas.Supplements.SurgeryInvariant.Isotopy

/-!
# The coloured invariant and the functor of coloured graphs

A ribbon crossed category gives a monoidal functor from the coloured `G`-graphs in the strip to
the category of the colours.  Its value on the closure of a coloured braid is the trace of the
braid.

## Main results

* `Supplements.colouredBraidTrace_eq_map_closedStrands`: the invariant of a coloured closed
  braid is the value of the functor.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT FurtherTheory.GraphHQFT
open ReshetikhinTuraev (Component)

universe w w' v u

noncomputable section

namespace Supplements

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C}

/-- **The invariant of a coloured closed braid is the value of the monoidal functor `F`** of
coloured `G`-graphs (`graphFunctor`) on the closure of the braid, as a coloured `G`-graph without
ends (`closedStrands`). -/
theorem colouredBraidTrace_eq_map_closedStrands (hS : S.IsGRibbon) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) (t : Fin n → G) (d : Component w → G) (V : Component w → C)
    (hV : ∀ c, S.grading.component (d c) (V c))
    (ht : wordRow d w (slotRow w t) = slotRow w t) :
    colouredBraidTrace S w t d V hV ht = endScalar k
      ((graphFunctor hS).map (GraphCat.homMk (closedStrands hV w (slotRow w t) ht))) :=
  (endScalar_closedStrands hV w _ ht).symm

end Supplements

end
