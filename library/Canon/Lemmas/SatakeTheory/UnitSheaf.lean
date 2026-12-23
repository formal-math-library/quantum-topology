import Canon.InfinityCat.CorrespondenceFibre
import Canon.Lemmas.DerivedGeometry.DG.UnitSection

/-!
# The structure sheaf in a family on correspondences

Over a tuple with one position the algebras of the points, as modules over themselves, are an object
of the family on correspondences with coefficients in modules.

## Main results

* `SatakeTheory.isCorrespondenceSection_unitSection`
-/

universe u

open CategoryTheory Limits DerivedGeometry InfinityCat CartesianMonoidalCategory

namespace SatakeTheory

/-- The algebras of the points, as modules over themselves, are an object over each tuple with one
position. -/
theorem isCorrespondenceSection_unitSection {k : Type u} [CommRing k] [Algebra ℚ k]
    {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}}
    (ω : W ⟶ nerve (Operation π)) (β : W ⟶ DGAlgebra k) {Q : O} {r : Fin (π.obj Q).card}
    (hr : ∀ s, s = r) :
    IsCorrespondenceSection ω β (moduleFamilyProj k) (constChain Q 0)
      (pullback.snd _ _ ≫ β ≫ unitSection k) := by
  refine ⟨CartesianMonoidalCategory.hom_ext _ _ ?_ ?_, fun e _ => isCoCartesianEdge_unitSection _⟩
  · rw [partPoints.base, lift_fst, moduleFamilyProj, Category.assoc, lift_fst, Category.assoc,
      Category.assoc, unitSection_algebra, Category.comp_id]
  · rw [partPoints.base, lift_snd, SubOperation.toFinPtd_constChain hr, moduleFamilyProj,
      Category.assoc, lift_snd, Category.assoc, Category.assoc, unitSection_toNFin]
    simp only [SSet.comp_const]
    rfl

end SatakeTheory
