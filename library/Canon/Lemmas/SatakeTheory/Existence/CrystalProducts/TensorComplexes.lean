import Canon.DerivedGeometry.DModuleTuples
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.KFlatTensor
import Canon.Lemmas.ClassicalLanglands.DModule.Grothendieck
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.HorizontalUniversal
import Canon.Lemmas.Homology.MapBifunctorMap
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.BifunctorComparison
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.ExternalComplex
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.TensorUnderlying

/-!
# Tensor products of complexes of D-modules

Let `T` be a tensor product of D-modules on a scheme: a functor of two D-modules with a natural map
from the tensor product of the underlying modules of functions, an isomorphism for quasi-coherent
D-modules.  Then the total complexes of `T` are tensor products of the underlying complexes, so
they are K-flat for K-flat complexes.

The tensor product is kept abstract because the definition of the usual one is expensive to unfold.

## Main definitions and results

* `SatakeTheory.tensorComplexUnderlying`, `SatakeTheory.isIso_tensorComplexUnderlying`: the underlying
  complexes.
* `SatakeTheory.tensorKFlat`: tensor products of K-flat complexes.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSatake
  TopologicalSpace Opposite HomologicalComplex
open ComplexShape (up)
open AlgebraicGeometry.Scheme (isKFlatQuasicoherent)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {Z : Over (Spec (CommRingCat.of k))}

instance preservesSums_forgetAction (J : Type) :
    PreservesColimitsOfShape (Discrete J) (forgetAction Z) :=
  have := preservesColimitsOfSize_shrink.{0, u, 0, u} (forgetAction Z)
  inferInstance

variable
  {T : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z)} [T.Additive] [∀ M, (T.obj M).Additive]
  (τ : forgetAction Z ⋙ Scheme.Modules.tensorFunctor Z.left ⋙
      (Functor.whiskeringLeft _ _ _).obj (forgetAction Z) ⟶
    T ⋙ (Functor.whiskeringRight _ _ _).obj (forgetAction Z))
  {A A' B B' : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Z)) ℤ}

variable (A B) in
/-- The tensors of sections as a map of complexes. -/
def tensorComplexUnderlying : Scheme.Modules.tensorComplex ((forgetActionComplex Z).obj A)
      ((forgetActionComplex Z).obj B) ⟶ (forgetActionComplex Z).obj (mapBifunctor A B T (up ℤ)) :=
  totalComparison τ A B

/-- It is natural. -/
theorem tensorComplexUnderlying_naturality (f : A ⟶ A') (g : B ⟶ B') :
    Scheme.Modules.tensorComplexMap ((forgetActionComplex Z).map f)
        ((forgetActionComplex Z).map g) ≫ tensorComplexUnderlying τ A' B' =
      tensorComplexUnderlying τ A B ≫ (forgetActionComplex Z).map
        (mapBifunctorMap f g T (up ℤ)) :=
  totalComparison_naturality τ f g

variable (hτ : ∀ M N, isQuasicoherentDModule Z M → isQuasicoherentDModule Z N →
  IsIso ((τ.app M).app N))

include hτ in
/-- For complexes of quasi-coherent D-modules it is an isomorphism. -/
theorem isIso_tensorComplexUnderlying
    (hA : ∀ n, isQuasicoherentDModule Z (A.X n)) (hB : ∀ n, isQuasicoherentDModule Z (B.X n)) :
    IsIso (tensorComplexUnderlying τ A B) :=
  isIso_totalComparison τ A B fun p q => hτ _ _ (hA p) (hB q)

include hτ in
/-- Tensor products of K-flat complexes of D-modules are K-flat. -/
theorem isKFlatDModuleComplex_total (hA : isKFlatDModuleComplex Z A)
    (hB : isKFlatDModuleComplex Z B) : isKFlatDModuleComplex Z (mapBifunctor A B T (up ℤ)) :=
  have := isIso_tensorComplexUnderlying τ hτ hA.1 hB.1
  isKFlatQuasicoherent_of_iso (asIso (tensorComplexUnderlying τ A B))
    (Scheme.isKFlatQuasicoherent_tensorComplex hA hB)

/-- Tensor products of K-flat complexes of D-modules. -/
def tensorKFlat : (isKFlatDModuleComplex Z).FullSubcategory ×
    (isKFlatDModuleComplex Z).FullSubcategory ⥤ (isKFlatDModuleComplex Z).FullSubcategory where
  obj K := ⟨mapBifunctor K.1.obj K.2.obj T (up ℤ),
    isKFlatDModuleComplex_total τ hτ K.1.property K.2.property⟩
  map φ := ObjectProperty.homMk (mapBifunctorMap φ.1.hom φ.2.hom T (up ℤ))
  map_id K := ObjectProperty.hom_ext _ (mapBifunctorMap_id T (up ℤ) K.1.obj K.2.obj)
  map_comp φ ψ := ObjectProperty.hom_ext _
    (mapBifunctorMap_comp T (up ℤ) φ.1.hom ψ.1.hom φ.2.hom ψ.2.hom)

end SatakeTheory

end
