import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor

/-!
# The tensor product of K-flat complexes as a functor

Tensor products of K-flat complexes of quasi-coherent sheaves are K-flat, so the tensor product
is a functor of two variables on these complexes, and it sends pairs of quasi-isomorphisms to
quasi-isomorphisms.

## Main definitions and results

* `AlgebraicGeometry.Scheme.kFlatTensor`: the functor.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits HomologicalComplex AlgebraicGeometry.Scheme.Modules
  SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

variable (X) in
/-- The tensor product of K-flat complexes of quasi-coherent sheaves. -/
def kFlatTensor :
    (isKFlatQuasicoherent X).FullSubcategory × (isKFlatQuasicoherent X).FullSubcategory ⥤
      (isKFlatQuasicoherent X).FullSubcategory where
  obj p := ⟨tensorComplex p.1.obj p.2.obj,
    isKFlatQuasicoherent_tensorComplex p.1.property p.2.property⟩
  map φ := (isKFlatQuasicoherent X).homMk (tensorComplexMap φ.1.hom φ.2.hom)
  map_id p := InducedCategory.hom_ext <| HomologicalComplex.hom_ext _ _ fun n ↦
    mapBifunctor.hom_ext fun i j h ↦ by
      refine (ι_mapBifunctorMap _ _ _ _ i j n h).trans ?_
      simp
  map_comp φ ψ := InducedCategory.hom_ext <| HomologicalComplex.hom_ext _ _ fun n ↦
    mapBifunctor.hom_ext fun i j h ↦ by
      refine (ι_mapBifunctorMap _ _ _ _ i j n h).trans ?_
      change _ = _ ≫ (tensorComplexMap φ.1.hom φ.2.hom).f n ≫
        (tensorComplexMap ψ.1.hom ψ.2.hom).f n
      rw [ι_mapBifunctorMap_assoc, ι_mapBifunctorMap]
      simp [NatTrans.naturality_assoc]

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
