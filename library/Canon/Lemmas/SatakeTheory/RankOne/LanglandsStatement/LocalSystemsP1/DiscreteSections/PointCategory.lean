import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.ConnectionSections
import Canon.RingTheory.ReducedQuotient

/-!
# The category of points of a chart

For a functor of points `F` with a coordinate that is injective on reduced algebras, the points of
finite type of its de Rham prestack are the elements of `B ↦ F (B_red)`: they form the category of
points of the line whose reduced coordinate comes from `F`.
-/

noncomputable section

open CategoryTheory

universe u

namespace SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint

open _root_.DerivedGeometry.DeRhamLine

variable {k : Type u} [CommRing k]

/-- The algebras of finite type. -/
abbrev finiteTypeProp : ObjectProperty (CommAlgCat.{u} k) := fun B ↦ Algebra.FiniteType k B

/-- The algebra of a point. -/
def forgetAlg : LinePoint k ⥤ CommAlgCat.{u} k where
  obj z := z.alg
  map f := CommAlgCat.ofHom f.toAlgHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The reduction of the coordinate of a point. -/
abbrev reducedPt (z : LinePoint k) : (CommAlgCat.nilradicalReduction k).obj z.alg :=
  Ideal.Quotient.mk (nilradical z.alg) z.pt

/-- A map of algebras moves the coordinate by a nilpotent exactly when it keeps its reduction. -/
theorem isNilpotent_sub_iff {z w : LinePoint k} (f : z.alg →ₐ[k] w.alg) :
    IsNilpotent (f z.pt - w.pt) ↔
      ((CommAlgCat.nilradicalReduction k).map (CommAlgCat.ofHom f)).hom (reducedPt z) =
        reducedPt w := by
  rw [← mem_nilradical]
  exact (Ideal.Quotient.eq (I := nilradical w.alg)).symm

variable {F : CommAlgCat.{u} k ⥤ Type u}

/-- The elements of `B ↦ F (B_red)` over algebras of finite type. -/
abbrev ReducedElements (F : CommAlgCat.{u} k ⥤ Type u) : Type (u + 1) :=
  (finiteTypeProp.ι ⋙ CommAlgCat.nilradicalReduction k ⋙ F).Elements

end SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint

end
