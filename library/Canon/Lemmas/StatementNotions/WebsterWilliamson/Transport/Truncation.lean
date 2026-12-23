import Canon.Lemmas.MicrolocalSheaf.Derived.ExactPlus

/-!
# Truncated complexes and exact functors

An exact and faithful functor preserves and reflects the degrees in which a complex has cohomology.

## Main results

* `WebsterWilliamson.isLE_mapDerivedPlus_iff`, `WebsterWilliamson.isGE_mapDerivedPlus_iff`
-/

open CategoryTheory Limits DerivedCategory

namespace WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (T : A ⥤ B) [T.Additive] [PreservesFiniteLimits T]
  [PreservesFiniteColimits T] [T.Faithful] {K : Plus A} {n : ℤ}

theorem isZero_homology_mapDerivedPlus_iff (i : ℤ) :
    IsZero ((Plus.homologyFunctor B i).obj (T.mapDerivedPlus.obj K)) ↔
      IsZero ((Plus.homologyFunctor A i).obj K) := by
  refine ((T.mapDerivedPlusHomologyIso i).app K).isZero_iff.trans
    ⟨fun h ↦ (IsZero.iff_id_eq_zero _).2 (T.map_injective ?_), fun h ↦ T.map_isZero h⟩
  rw [T.map_zero, T.map_id]
  exact h.eq_of_src _ _

theorem isLE_mapDerivedPlus_iff : (T.mapDerivedPlus.obj K).IsLE n ↔ K.IsLE n := by
  rw [← Plus.isLE_ι_obj_iff, ← Plus.isLE_ι_obj_iff, isLE_iff, isLE_iff]
  exact forall₂_congr fun i _ ↦ isZero_homology_mapDerivedPlus_iff T i

theorem isGE_mapDerivedPlus_iff : (T.mapDerivedPlus.obj K).IsGE n ↔ K.IsGE n := by
  rw [← Plus.isGE_ι_obj_iff, ← Plus.isGE_ι_obj_iff, isGE_iff, isGE_iff]
  exact forall₂_congr fun i _ ↦ isZero_homology_mapDerivedPlus_iff T i

end WebsterWilliamson
