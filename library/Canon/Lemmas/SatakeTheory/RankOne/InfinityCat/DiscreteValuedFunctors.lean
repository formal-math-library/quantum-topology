import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.FunctorNerve
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.SpacesComponentsAdjunction

/-!
# Maps into functors with discrete values

In the homotopy category of functors to spaces, the maps into a functor with discrete values are
the natural maps of the components.  For triangles of such functors they are the maps of triangles
of components, so they are determined at the three vertices.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat

/-- Induced functors of homotopy categories compose. -/
theorem mapHomotopyCategory_comp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapHomotopyCategory ((truncation 2).map (f ≫ g)) =
      mapHomotopyCategory ((truncation 2).map f) ⋙ mapHomotopyCategory ((truncation 2).map g) :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

end SatakeTheory.RankOne.InfinityCat
