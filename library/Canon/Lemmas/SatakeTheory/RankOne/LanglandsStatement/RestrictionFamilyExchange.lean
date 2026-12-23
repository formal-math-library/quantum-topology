import Canon.DerivedGeometry.RanFunctor
import Canon.LanglandsStatement.LocalSystem
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.InfinityCat.CartesianEdgeOp
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.TerminalArrowHorn
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RanPrestack

/-!
# Maps of families of restrictions and exchange maps

The coCartesian edges of a family of restrictions come from universal arrows to the restrictions.
So a map of families preserves them as soon as each component carries such arrows to universal
arrows, that is, as soon as the exchange maps of the components with the left adjoints of the
restrictions are invertible (Lurie, *Higher topos theory*, Corollary 5.2.2.5).
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.RankOne.InfinityCat

open _root_.InfinityCat

variable {C : SSet.{u}}

/-- Reversing edges is injective on the morphisms of the homotopy category. -/
theorem homMk_opEdge_eq_iff [Quasicategory C] [Quasicategory C.op] {x y : C _⦋0⦌}
    (a b : Edge x y) :
    HomotopyCategory.homMk (opEdge a).toTruncated = HomotopyCategory.homMk (opEdge b).toTruncated ↔
      HomotopyCategory.homMk a.toTruncated = HomotopyCategory.homMk b.toTruncated := by
  have h₁ := TwoCells.nonempty_compStruct_iff a (Edge.id y) b
  have h₂ := TwoCells.nonempty_compStruct_iff (Edge.id (opObjEquiv.symm y : C.op _⦋0⦌))
    (opEdge a) (opEdge b)
  have h := nonempty_compStruct_opEdge_iff a (Edge.id y) b
  rw [opEdge_id] at h
  rw [show HomotopyCategory.homMk (Edge.id y).toTruncated = 𝟙 _ from HomotopyCategory.homMk_id _,
    Category.comp_id] at h₁
  rw [show HomotopyCategory.homMk (Edge.id (opObjEquiv.symm y : C.op _⦋0⦌)).toTruncated = 𝟙 _ from
    HomotopyCategory.homMk_id _, Category.id_comp] at h₂
  exact h₂.symm.trans (h.trans h₁)

end SatakeTheory.RankOne.InfinityCat
