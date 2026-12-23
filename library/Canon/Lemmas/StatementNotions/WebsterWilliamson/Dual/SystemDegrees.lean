import Canon.Lemmas.StatementNotions.WebsterWilliamson.ClosedAdjunction
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.Degrees
import Canon.StatementNotions.WebsterWilliamson.WeightsSystem.ExtSystem

/-!
# The degrees of the sheaves `Ext^j(K, L)` on a quotient stack

## Main results

* `WebsterWilliamson.Weil.isZero_extSystem_of_isLE`: the sheaf `Ext^j(K, L)` is zero if `K` is in
  degrees at most `a` and `L` in degrees at least `b`, for `a + j < b`.
-/

open CategoryTheory DerivedCategory Limits Opposite

namespace WebsterWilliamson.Weil

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- There are no maps of degree `j` from a complex in degrees at most `a` to a complex in degrees
at least `b`, for `a + j < b`. -/
theorem isZero_extSystem_of_isLE {K L : Plus (WeilSystem S F R)} {a b j : ℤ} (hK : K.IsLE a)
    (hL : L.IsGE b) (h : a + j < b) : IsZero (((extSystem S F R j).obj (op K)).obj L) := by
  let T := (toSystem S F R).inv
  let e := rightDerivedExactIso T
  have hK' : (T.rightDerivedFunctorPlus.obj K).IsLE a :=
    have : (T.mapDerivedPlus.obj K).IsLE a := isLE_mapDerivedPlus T hK
    Plus.TStructure.t.isLE_of_iso (e.symm.app K) a
  have hL' : (T.rightDerivedFunctorPlus.obj L).IsGE b := by
    have : (T.mapDerivedPlus.obj L).IsGE b := by
      rw [← Plus.isGE_ι_obj_iff, isGE_iff]
      exact fun i hi ↦ (T.map_isZero (Plus.isZero_homology_of_isGE L b i hi)).of_iso
        ((T.mapDerivedPlusHomologyIso i).app L)
    exact Plus.TStructure.t.isGE_of_iso (e.symm.app L) b
  have hL'' : ((T.rightDerivedFunctorPlus.obj L)⟦j⟧).IsGE (b - j) :=
    Plus.TStructure.t.isGE_shift _ b j (b - j)
  exact (toSystem S F R).map_isZero ((IsZero.iff_id_eq_zero _).2 (ObjectProperty.hom_ext _
    (NatTrans.ext (funext fun X ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
      sheafMaps_eq_zero_of_isLE _ hK' hL'' (by lia) s)))))

end WebsterWilliamson.Weil
