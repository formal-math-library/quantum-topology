import Canon.Lemmas.DerivedGeometry.DGModule.HomotopyCategory
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.DerivedGeometry.UnitSheaf
import Canon.Lemmas.InfinityCat.TensorOfUnit

/-!
# The zero sheaf of the point

Over a nontrivial ring the zero module has one endomorphism and the ground ring more, so on the
point neither a line bundle nor a unit is isomorphic to the zero sheaf.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat MonoidalCategory CartesianMonoidalCategory

namespace SatakeTheory.RankOne.DerivedGeometry.Prestack.ZeroOnPoint

open _root_.DerivedGeometry _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

variable (k) in
/-- A dg point of the point over the ground ring. -/
abbrev groundDGPointOfPoint : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌ :=
  ⟨((toAnimated k).app _ (algebraVertex (groundSemifree k)), algebraVertex (groundSemifree k)), rfl⟩

/-- A map keeps isomorphisms in the homotopy category. -/
theorem map_iso {A B : SSet.{u + 1}} (F : A ⟶ B) {x y : A _⦋0⦌}
    (h : Nonempty (hoObj x ≅ hoObj y)) :
    Nonempty (hoObj (F.app (op ⦋0⦌) x) ≅ hoObj (F.app (op ⦋0⦌) y)) :=
  ⟨(SSet.hoFunctor.map F).toFunctor.mapIso h.some⟩

end SatakeTheory.RankOne.DerivedGeometry.Prestack.ZeroOnPoint

end
