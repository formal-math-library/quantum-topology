import Canon.Lemmas.Algebra.Homology.KFlatTensor
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Coproduct
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Quasicoherent.KFlatPullback
import Canon.Lemmas.SatakeTheory.RankOne.LaxPairing

/-!
# Tensor products of K-flat complexes of quasi-coherent sheaves

The tensor product of two complexes with quasi-coherent terms has quasi-coherent terms, and its
sections over an affine open are the tensor product of the complexes of sections. Hence tensor
products of K-flat complexes of quasi-coherent sheaves are such and preserve their
quasi-isomorphisms.

## Main results

* `Scheme.Modules.tensorComplex`: the tensor product of complexes of modules;
* `Scheme.Modules.tensorComparison`, `Scheme.Modules.isIso_tensorComparison`: its sections;
* `Scheme.isKFlatQuasicoherent_tensorComplex`, `Scheme.quasiIso_tensorComplexMap`;
* `Scheme.quasiIso_tensorComplexMap_left`: tensoring with a K-flat complex keeps all
  quasi-isomorphisms of complexes with quasi-coherent terms.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe u

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite HomologicalComplex

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace Scheme.Modules

open _root_.AlgebraicGeometry.Scheme _root_.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

instance (M : X.Modules) : ((tensorFunctor X).obj M).Additive where
  map_add {_ _ a b} := tensor_hom_ext fun U m n ↦ by
    change (tensorMap (𝟙 M) (a + b)).app U _ = (tensorMap (𝟙 M) a + tensorMap (𝟙 M) b).app U _
    rw [Hom.add_app]
    change _ = (tensorMap (𝟙 M) a).app U _ + (tensorMap (𝟙 M) b).app U _
    rw [tensorMap_tensorProductSection, tensorMap_tensorProductSection,
      tensorMap_tensorProductSection, Hom.add_app, ← map_add]
    exact congrArg _ (TensorProduct.tmul_add _ _ _)

instance : (tensorFunctor X).Additive where
  map_add {_ _ a b} := NatTrans.ext <| funext fun N ↦ tensor_hom_ext fun U m n ↦ by
    change (tensorMap (a + b) (𝟙 N)).app U _ = (tensorMap a (𝟙 N) + tensorMap b (𝟙 N)).app U _
    rw [Hom.add_app]
    change _ = (tensorMap a (𝟙 N)).app U _ + (tensorMap b (𝟙 N)).app U _
    rw [tensorMap_tensorProductSection, tensorMap_tensorProductSection,
      tensorMap_tensorProductSection, Hom.add_app, ← map_add]
    exact congrArg _ (TensorProduct.add_tmul _ _ _)

instance preservesZero_tensorFunctor (X : Scheme.{u}) : (tensorFunctor X).PreservesZeroMorphisms :=
  inferInstance

instance preservesZero_tensorFunctor_obj (X : Scheme.{u}) (M : X.Modules) :
    ((tensorFunctor X).obj M).PreservesZeroMorphisms :=
  inferInstance

instance hasMapBifunctor_tensorFunctor (K L : CochainComplex X.Modules ℤ) :
    HasMapBifunctor K L (tensorFunctor X) (ComplexShape.up ℤ) :=
  inferInstance

/-- The tensor product of complexes of modules. -/
@[reducible] def tensorComplex (K L : CochainComplex X.Modules ℤ) : CochainComplex X.Modules ℤ :=
  mapBifunctor K L (tensorFunctor X) (ComplexShape.up ℤ)

/-- The tensor product of maps of complexes of modules. -/
@[reducible] def tensorComplexMap {K K' L L' : CochainComplex X.Modules ℤ} (a : K ⟶ K')
    (b : L ⟶ L') : tensorComplex K L ⟶ tensorComplex K' L' :=
  mapBifunctorMap a b (tensorFunctor X) (ComplexShape.up ℤ)

variable (U : X.Opens) (K L : CochainComplex X.Modules ℤ)

/-- The tensor product of sections mapped to the sections of the tensor product. -/
def tensorSectionsHom (M N : X.Modules) :
    (openModuleSections U).obj M ⊗ (openModuleSections U).obj N ⟶
      (openModuleSections U).obj (Modules.tensorObj M N) :=
  ModuleCat.ofHom (X := TensorProduct Γ(X, U) Γ(M, U) Γ(N, U)) (Y := Γ(Modules.tensorObj M N, U))
    { toFun := fun x ↦ tensorProductSection M N U x
      map_add' := fun x y ↦ map_add (tensorProductSection M N U) x y
      map_smul' := fun r x ↦ tensorProductSection_smul M N U r x }

/-- The tensor products of sections map naturally. -/
def sectionsPairing : SatakeTheory.RankOne.LaxPairing (tensorFunctor X)
    (curriedTensor (ModuleCat.{u} Γ(X, U))) (openModuleSections U) (openModuleSections U)
    (openModuleSections U) where
  app := tensorSectionsHom U
  map_left a N := ModuleCat.MonoidalCategory.tensor_ext fun m n ↦
    (tensorMap_tensorProductSection a (𝟙 N) U m n).symm
  map_right M _ _ b := ModuleCat.MonoidalCategory.tensor_ext fun m n ↦
    (tensorMap_tensorProductSection (𝟙 M) b U m n).symm

/-- The tensor product of the complexes of sections mapped to the sections of the tensor
product. -/
def tensorComparison :
    HomologicalComplex.tensorObj (sectionsComplex K U) (sectionsComplex L U) ⟶
      sectionsComplex (tensorComplex K L) U :=
  (sectionsPairing U).total (ComplexShape.up ℤ) K L

/-- The comparison is natural. -/
lemma tensorComparison_naturality {K K' L L' : CochainComplex X.Modules ℤ} (a : K ⟶ K')
    (b : L ⟶ L') :
    mapBifunctorMap (((openModuleSections U).mapHomologicalComplex (ComplexShape.up ℤ)).map a)
        (((openModuleSections U).mapHomologicalComplex (ComplexShape.up ℤ)).map b)
        (curriedTensor (ModuleCat.{u} Γ(X, U))) (ComplexShape.up ℤ) ≫ tensorComparison U K' L' =
      tensorComparison U K L ≫
        ((openModuleSections U).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (tensorComplexMap a b) :=
  (sectionsPairing U).total_naturality (ComplexShape.up ℤ) a b

variable {U K L}

variable (hU : IsAffineOpen U)
  (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
  (hL : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (L.X n))

include hK hL in
/-- The tensor product of complexes with quasi-coherent terms has quasi-coherent terms. -/
theorem isQuasicoherent_tensorComplex (n : ℤ) : ((tensorComplex K L).X n).IsQuasicoherent := by
  let f := fun i : ↥((ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)) ⁻¹' {n}) ↦ Modules.tensorObj (K.X i.1.1) (L.X i.1.2)
  exact @isQuasicoherent_sigma X _ _ _ f fun i ↦
    have : (K.X i.1.1).IsQuasicoherent := hK _
    have : (L.X i.1.2).IsQuasicoherent := hL _
    isQuasicoherent_tensorObj _ _

include hU hK hL in
/-- Over an affine open the sections of a tensor product of complexes with quasi-coherent terms
are the tensor product of the sections. -/
theorem isIso_tensorComparison : IsIso (tensorComparison U K L) :=
  (sectionsPairing U).isIso_total (ComplexShape.up ℤ) K L
    (fun p q ↦
      have : (K.X p).IsQuasicoherent := hK _
      have : (L.X q).IsQuasicoherent := hL _
      (ConcreteCategory.isIso_iff_bijective _).2
        (bijective_tensorProductSection (K.X p) (L.X q) hU :))
    fun n ↦ @preservesColimit_moduleSections X _ _ _
      (fun i : ↥((ComplexShape.π (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)) ⁻¹' {n}) ↦ Modules.tensorObj (K.X i.1.1) (L.X i.1.2)) (fun i ↦
      have : (K.X i.1.1).IsQuasicoherent := hK _
      have : (L.X i.1.2).IsQuasicoherent := hL _
      isQuasicoherent_tensorObj _ _) U hU

end Scheme.Modules

namespace Scheme

open _root_.AlgebraicGeometry.Scheme
open _root_.AlgebraicGeometry.Scheme.Modules SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The tensor product of K-flat complexes of quasi-coherent sheaves is one. -/
theorem isKFlatQuasicoherent_tensorComplex {K L : CochainComplex X.Modules ℤ}
    (hK : isKFlatQuasicoherent X K) (hL : isKFlatQuasicoherent X L) :
    isKFlatQuasicoherent X (tensorComplex K L) :=
  ⟨isQuasicoherent_tensorComplex hK.1 hL.1, fun U hU ↦
    have := isIso_tensorComparison hU hK.1 hL.1
    ((hK.2 U hU).tensorObj (hL.2 U hU)).of_iso (asIso (tensorComparison U K L))⟩

/-- Tensor products of quasi-isomorphisms of K-flat complexes of quasi-coherent sheaves are
quasi-isomorphisms. -/
theorem quasiIso_tensorComplexMap {K K' L L' : CochainComplex X.Modules ℤ}
    (hK : isKFlatQuasicoherent X K) (hK' : isKFlatQuasicoherent X K')
    (hL : isKFlatQuasicoherent X L) (hL' : isKFlatQuasicoherent X L') (a : K ⟶ K') (b : L ⟶ L')
    [QuasiIso a] [QuasiIso b] : QuasiIso (tensorComplexMap a b) := by
  refine quasiIso_of_moduleSections _ (isQuasicoherent_tensorComplex hK.1 hL.1)
    (isQuasicoherent_tensorComplex hK'.1 hL'.1) fun U hU ↦ ?_
  have := isIso_tensorComparison hU hK.1 hL.1
  have := isIso_tensorComparison hU hK'.1 hL'.1
  have := quasiIso_moduleSections a hK.1 hK'.1 hU
  have := quasiIso_moduleSections b hL.1 hL'.1 hU
  have := (hK.2 U hU).quasiIso_tensorHom (hK'.2 U hU) (hL.2 U hU) (hL'.2 U hU)
    (((openModuleSections U).mapHomologicalComplex (ComplexShape.up ℤ)).map a)
    (((openModuleSections U).mapHomologicalComplex (ComplexShape.up ℤ)).map b)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (asIso (tensorComparison U K L))
    (asIso (tensorComparison U K' L')) (tensorComparison_naturality U a b).symm)).1 this

/-- Tensoring with a K-flat complex of quasi-coherent sheaves preserves every quasi-isomorphism of
complexes with quasi-coherent terms. -/
theorem quasiIso_tensorComplexMap_left {G K L : CochainComplex X.Modules ℤ}
    (hG : isKFlatQuasicoherent X G)
    (hK : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (K.X n))
    (hL : ∀ n, SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf) (L.X n)) (φ : K ⟶ L)
    [QuasiIso φ] : QuasiIso (tensorComplexMap (𝟙 G) φ) := by
  refine quasiIso_of_moduleSections _ (isQuasicoherent_tensorComplex hG.1 hK)
    (isQuasicoherent_tensorComplex hG.1 hL) fun U hU ↦ ?_
  have := isIso_tensorComparison hU hG.1 hK
  have := isIso_tensorComparison hU hG.1 hL
  have := quasiIso_moduleSections φ hK hL hU
  have h := (hG.2 U hU).quasiIso_tensor_left
    (((openModuleSections U).mapHomologicalComplex (ComplexShape.up ℤ)).map φ)
  have e := tensorComparison_naturality U (𝟙 G) φ
  rw [CategoryTheory.Functor.map_id] at e
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (asIso (tensorComparison U G K))
    (asIso (tensorComparison U G L)) e.symm)).1 h

end Scheme

end SatakeTheory.RankOne.AlgebraicGeometry
