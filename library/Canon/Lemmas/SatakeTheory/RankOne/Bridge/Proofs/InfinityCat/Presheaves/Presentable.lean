import Canon.Bridge.Proofs.InfinityCat.IndCompletion.YonedaInputs
import Canon.Bridge.Proofs.InfinityCat.Representability.SpacesOpposite
import Canon.Lemmas.FusionFieldTheory.Powers.HoPullbackFibration
import Canon.Lemmas.InfinityCat.AdjunctionRetract
import Canon.Lemmas.InfinityCat.ConstantDiagramColimit
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.PresentableGenerators.Generators
import Canon.Lemmas.InfinityCat.Representability.SquareExtension
import Canon.Lemmas.InfinityCat.SectionsSmall.LocallySmall

/-!
# Presheaves on a small infinity-category are presentable

The representable presheaves are compact and every presheaf is a colimit of them, so they detect
invertible edges; presheaves have small colimits and small mapping spaces.

See more: Lurie, *Higher topos theory*, Example 5.5.1.8 and Lemma 5.1.5.3.

## Main results

* `InfinityCat.KanExtensions.ι₀_commaCone`: the diagram of the cone of a slice.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open InfinityFoundations (IsYonedaEmbedding)

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

/-- The cone of a slice starts at the projection followed by the map. -/
theorem KanExtensions.ι₀_commaCone {C D : SSet.{u}} (f : C ⟶ D) (d : D _⦋0⦌) :
    ι₀ ≫ KanExtensions.commaCone f d = KanExtensions.commaProj f d ≫ f := by
  rw [← KanExtensions.collageCone_proj, ← Category.assoc, KanExtensions.ι₀_collageCone,
    Category.assoc, SSet.mapCollage.inclSource_proj]

end SatakeTheory.RankOne.InfinityCat
