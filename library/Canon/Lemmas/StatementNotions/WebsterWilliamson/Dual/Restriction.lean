import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedLinear
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Adjoint

/-!
# The sheaf of the maps between two complexes

The sheaf of the maps from a complex `K` to a complex `L` is additive and linear in `K`, it is exact
on distinguished triangles, and a shift of `K` can be moved to `L`.

## Main results

* `WebsterWilliamson.exact_sheafMaps`
* `WebsterWilliamson.sheafMapsShift`
-/

open CategoryTheory DerivedCategory Limits MonoidalCategory Opposite Pretriangulated

noncomputable section

namespace WebsterWilliamson

instance (priority := low) {R A : Type*} [Ring R] [Category* A] [Abelian A] [Linear R A]
    [HasDerivedCategory A] (n : ℤ) : (shiftFunctor (Plus A) n).Linear R where
  map_smul f r :=
    have : (shiftFunctor (Plus A) n ⋙ Plus.ι).Linear R :=
      Functor.linear_of_iso R (Plus.ι.commShiftIso n).symm
    Plus.ι.map_injective ((this.map_smul f r).trans (Plus.ι.map_smul r _).symm)

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  (R : Type) [CommRing R]

instance (X : C) : ((extendedRestriction J R).obj X).Linear R where
  map_smul f r := by
    refine (congrArg (presheafToSheaf J _).map (?_ : _ = r • (yoneda.obj X ⋙ ModuleCat.free R) ◁
      f.hom)).trans (Functor.map_smul _ _ _)
    ext Y : 2
    exact MonoidalLinear.whiskerLeft_smul _ _ _

variable [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]

section

variable (X : C)

instance : ((derivedRestriction J R).obj X).Linear R :=
  inferInstanceAs (((extendedRestriction J R).obj X).mapDerivedPlus.Linear R)

instance : ((derivedRestriction J R).obj X).CommShift ℤ :=
  inferInstanceAs (((extendedRestriction J R).obj X).mapDerivedPlus.CommShift ℤ)

instance : ((derivedRestriction J R).obj X).IsTriangulated :=
  inferInstanceAs ((extendedRestriction J R).obj X).mapDerivedPlus.IsTriangulated

instance {X Y : C} (f : X ⟶ Y) : NatTrans.CommShift ((derivedRestriction J R).map f) ℤ :=
  inferInstanceAs (NatTrans.CommShift (NatTrans.mapDerivedPlus ((extendedRestriction J R).map f)) ℤ)

end

variable [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]
  (L : Plus (Sheaf J (ModuleCat.{0} R)))

instance : ((sheafMaps J R).obj L).Additive :=
  inferInstanceAs ((mapsSheaf J R (derivedRestriction J R)).obj L).Additive

instance : ((sheafMaps J R).obj L).rightOp.IsHomological :=
  inferInstanceAs ((mapsSheaf J R (derivedRestriction J R)).obj L).rightOp.IsHomological

theorem sheafMaps_map_smul {K K' : Plus (Sheaf J (ModuleCat.{0} R))} (r : R) (f : K ⟶ K') :
    ((sheafMaps J R).obj L).map (r • f).op = r • ((sheafMaps J R).obj L).map f.op :=
  mapsSheaf_map_smul R J (derivedRestriction J R) L r f

theorem exact_sheafMaps {T : Triangle (Plus (Sheaf J (ModuleCat.{0} R)))} (hT : T ∈ distTriang _) :
    ((shortComplexOfDistTriangle T hT).op.map ((sheafMaps J R).obj L)).Exact :=
  exact_mapsSheaf R J (derivedRestriction J R) L hT

/-- The sheaves of the maps from the shifts of complexes. -/
def sheafMapsShift {a b : ℤ} (h : a + b = 0) :
    (shiftFunctor _ a).op ⋙ (sheafMaps J R).obj L ≅ (sheafMaps J R).obj (L⟦b⟧) :=
  mapsSheafShift L J (derivedRestriction J R) h

end WebsterWilliamson
