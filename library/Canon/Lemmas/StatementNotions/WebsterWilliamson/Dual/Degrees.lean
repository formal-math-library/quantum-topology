import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Local

/-!
# The degrees of sheaves of maps

The sheaf of the maps from a complex in degrees at most `a` to a complex in degrees at least `b` is
zero, for `a < b`.

## Main results

* `WebsterWilliamson.sheafMaps_eq_zero_of_isLE`
-/

open CategoryTheory DerivedCategory Limits Opposite

noncomputable section

namespace WebsterWilliamson

theorem isLE_mapDerivedPlus {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
    [PreservesFiniteColimits T] {K : Plus A} {n : ℤ} (hK : K.IsLE n) :
    (T.mapDerivedPlus.obj K).IsLE n := by
  rw [← Plus.isLE_ι_obj_iff, isLE_iff]
  exact fun i hi ↦ (T.map_isZero (Plus.isZero_homology_of_isLE K n i hi)).of_iso
    ((T.mapDerivedPlusHomologyIso i).app K)

variable {C : Type 1} [Category.{0} C] [EssentiallySmall.{0} C] (J : GrothendieckTopology C)
  {R : Type} [CommRing R] [HasDerivedCategory (Sheaf J (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]

theorem sheafMaps_eq_zero_of_isLE {K L : Plus (Sheaf J (ModuleCat.{0} R))} {a b : ℤ}
    (hK : K.IsLE a) (hL : L.IsGE b) (h : a < b) {X : C}
    (s : (((sheafMaps J R).obj L).obj (op K)).obj.obj (op X)) : s = 0 :=
  mapsSheaf_eq_zero (derivedRestriction J R) L (J.top_mem X) (fun Y _ _ x ↦
    have : (((derivedRestriction J R).obj Y).obj K).IsLE a := isLE_mapDerivedPlus _ hK
    Plus.TStructure.t.zero_of_isLE_of_isGE x a b h inferInstance inferInstance) s

end WebsterWilliamson
