import Canon.LanglandsStatement.SquareRootGerbe
import Canon.Lemmas.MainEquivalence.MovingDivisors.FamilyProduct

/-!
# Families of pairs without the root of the first point

A family of pairs of points of which the first one has a square root of a line gives a family of
pairs when the root is forgotten. Products of families are kept.

## Main definition

* `SatakeTheory.MainEquivalence.FamilyProduct.forgetRoot`

## Main result

* `SatakeTheory.MainEquivalence.fromBase_comp_map`: maps of points are maps over the base.
-/

noncomputable section

universe u

open CategoryTheory LanglandsStatement
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {S : CommAlgCat.{u} k}

/-- Maps of points over an affine scheme are maps over its functions. -/
theorem fromBase_comp_map {X : ClassicalPrestack k}
    (q : X.toBasedCategory ⥤ᵇ (affineBase S).toBasedCategory) {v w : X.obj} (m : v ⟶ w) :
    fromBase q v ≫ X.p.map m = fromBase q w := by
  have h := Functor.congr_hom q.w m
  have h' : (q.obj v).2 ≫ (affineBase S).p.map (q.map m) = (q.obj w).2 := (q.map m).2
  simp only [Functor.comp_map] at h
  rw [fromBase, fromBase, ← h', h]
  refine (Category.assoc _ _ _).trans ((congrArg ((q.obj v).2 ≫ ·) ?_).trans
    (Category.assoc _ _ _).symm)
  exact (congrArg (eqToHom _ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (X.p.map m ≫ ·) (eqToHom_trans _ _)).trans (Category.comp_id _)))).symm.trans
      (Category.assoc _ _ _).symm

/-- The second point of a pair is kept when the first one is replaced by its image. -/
theorem mapFirst_comp_fiberProductSnd {T Y B T₂ : ClassicalPrestack k}
    (π : T.toBasedCategory ⥤ᵇ Y.toBasedCategory) (τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    (mapFirst π τ τ₂).comp (fiberProductSnd τ τ₂) = fiberProductSnd (π.comp τ) τ₂ :=
  rfl

variable {Y B T₂ : ClassicalPrestack k} {L : StackLine Y}
  {τ : Y.toBasedCategory ⥤ᵇ B.toBasedCategory} {τ₂ : T₂.toBasedCategory ⥤ᵇ B.toBasedCategory}
  {b : (affineBase S).toBasedCategory ⥤ᵇ B.toBasedCategory}
  {g : (fiberProduct ((squareRootGerbeProj L).comp τ) b).obj}

variable (g) in
/-- The map from the base does not see the root. -/
theorem fromBase_mapFirst :
    fromBase (fiberProductSnd τ b) ((mapFirst (squareRootGerbeProj L) τ b).obj g) =
      fromBase (fiberProductSnd ((squareRootGerbeProj L).comp τ) b) g :=
  rfl

/-- The product of families without the root of the first one. -/
def FamilyProduct.forgetRoot {z : (fiberProduct τ₂ b).obj} (c : FamilyProduct g z) :
    FamilyProduct ((mapFirst (squareRootGerbeProj L) τ b).obj g) z where
  point := (mapFirst (mapFirst (squareRootGerbeProj L) τ b) (fiberProductSnd τ b)
    (fiberProductSnd τ₂ b)).obj c.point
  left := (mapFirst (squareRootGerbeProj L) τ b).map c.left
  right := c.right
  isPushout := c.isPushout

end SatakeTheory.MainEquivalence

end
