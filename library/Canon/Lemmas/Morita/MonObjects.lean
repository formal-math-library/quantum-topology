/-
The Morita bicategory and Mathlib's bicategory of monoid objects and bimodule objects.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.Morita.ToBimod

/-!
# The Morita bicategory and monoid objects

Mathlib has the bicategory `Bimod.monBicategory` of monoid objects and bimodule objects of a
monoidal category.  For the monoidal category of `k`-modules it is biequivalent to the Morita
bicategory of `k`-algebras, bimodules and maps of bimodules.

* `Morita.Alg2.toMonBicategory`: an algebra and a bimodule as a monoid object and a bimodule object.
* `Morita.Alg2.exists_isBiequivalence_mon`: this is a biequivalence.
-/

universe u

noncomputable section

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct

namespace Morita

variable {k : Type u} [CommRing k]

section OfBimod

open MonoidalCategory

variable {A B : Alg2.{u} k} (P : Bimod A.toMon B.toMon)

/-- The bimodule of a bimodule object of `k`-modules. -/
def BimoduleCat.ofBimod : BimoduleCat k A.carrier B.carrier :=
  BimoduleCat.of (X := P.X)
    { lsmul := AlgHom.ofLinearMap
        (TensorProduct.curry P.actLeft.hom : A.carrier →ₗ[k] P.X →ₗ[k] P.X)
        (LinearMap.ext fun p => by
          have h : P.actLeft.hom (algebraMap k A.carrier 1 ⊗ₜ[k] p) = (1 : k) • p :=
            congrArg (fun φ : (𝟙_ _ ⊗ P.X : ModuleCat.{u} k) ⟶ P.X =>
              φ.hom ((1 : k) ⊗ₜ[k] p)) P.one_actLeft
          rwa [map_one, one_smul] at h)
        fun a b => LinearMap.ext fun p =>
          congrArg (fun φ : ((A.toMon.X ⊗ A.toMon.X) ⊗ P.X : ModuleCat.{u} k) ⟶ P.X =>
            φ.hom ((a ⊗ₜ[k] b) ⊗ₜ[k] p)) P.left_assoc
      rsmul := AlgHom.ofLinearMap
        (((TensorProduct.curry P.actRight.hom).flip : B.carrier →ₗ[k] P.X →ₗ[k] P.X) ∘ₗ
          (opLinearEquiv k : B.carrier ≃ₗ[k] B.carrierᵐᵒᵖ).symm.toLinearMap)
        (LinearMap.ext fun p => by
          have h : P.actRight.hom (p ⊗ₜ[k] algebraMap k B.carrier 1) = (1 : k) • p :=
            congrArg (fun φ : (P.X ⊗ 𝟙_ _ : ModuleCat.{u} k) ⟶ P.X =>
              φ.hom (p ⊗ₜ[k] (1 : k))) P.actRight_one
          rwa [map_one, one_smul] at h)
        fun a b => LinearMap.ext fun p =>
          congrArg (fun φ : (P.X ⊗ (B.toMon.X ⊗ B.toMon.X) : ModuleCat.{u} k) ⟶ P.X =>
            φ.hom (p ⊗ₜ[k] (b.unop ⊗ₜ[k] a.unop))) P.right_assoc
      lsmul_rsmul := fun a b p =>
        (congrArg (fun φ : ((A.toMon.X ⊗ P.X) ⊗ B.toMon.X : ModuleCat.{u} k) ⟶ P.X =>
          φ.hom ((a ⊗ₜ[k] p) ⊗ₜ[k] b.unop)) P.middle_assoc).symm }

/-- Every bimodule object of `k`-modules is that of a bimodule. -/
def BimoduleCat.toBimodOfBimod : toBimod (ofBimod P) ≅ P :=
  Bimod.isoOfIso (Iso.refl _) (ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl)
    (ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl)

end OfBimod

namespace Alg2

open BimoduleCat Bimodule

attribute [local instance] Bimod.monBicategory

variable (k) in
/-- Algebras, bimodules and maps of bimodules as monoid objects, bimodule objects and their
morphisms, in the monoidal category of modules. -/
def toMonBicategory : Alg2.{u} k ⥤ᵖ Mon (ModuleCat.{u} k) where
  obj A := A.toMon
  map M := toBimod M
  map₂ f := toBimodHom f
  mapId A := (regularIso A).symm
  mapComp M N := (tensorIso M N).symm
  map₂_whisker_left M N N' g := by
    refine (Iso.eq_comp_inv (tensorIso M N').symm).2 ?_ |>.trans (Category.assoc _ _ _)
    exact (tensorIso_inv_whiskerLeft M g).symm
  map₂_whisker_right {_ _ _ M M'} f N := by
    refine (Iso.eq_comp_inv (tensorIso M' N).symm).2 ?_ |>.trans (Category.assoc _ _ _)
    exact (tensorIso_inv_whiskerRight f N).symm
  map₂_associator M N P := by
    refine Bimod.hom_ext _ _ (ModuleCat.hom_ext (Tensor.ext (Tensor.ext
      (LinearMap.ext₂ fun m n => LinearMap.ext fun p => ?_))))
    have h₁ := whiskerRight_hom_bimodπ (tensorIso M N).inv (toBimod P) (tmul M.str N.str m n) p
    have h₂ := associatorBimod_hom_bimodπ (toBimod M) (toBimod N) (toBimod P) m n p
    have h₃ := whiskerLeft_hom_bimodπ (toBimod M) (tensorIso N P).hom m
      (bimodπ (toBimod N) (toBimod P) (n ⊗ₜ[k] p))
    have h₄ := tensorIso_hom_bimodπ N P n p
    have h₅ := tensorIso_hom_bimodπ M (N ≫ P) m (tmul N.str P.str n p)
    refine Eq.symm (Eq.trans ?_ h₅)
    refine congrArg (tensorIso M (N ≫ P)).hom.hom ?_
    refine Eq.trans ?_ (h₃.trans (congrArg
      (fun z => bimodπ (toBimod M) (toBimod (N ≫ P)) (m ⊗ₜ[k] z)) h₄))
    refine congrArg (Bimod.whiskerLeft (toBimod M) (tensorIso N P).hom).hom ?_
    exact (congrArg (Bimod.associatorBimod (toBimod M) (toBimod N) (toBimod P)).hom.hom h₁).trans h₂
  map₂_left_unitor {A B} M := by
    refine Bimod.hom_ext _ _ (ModuleCat.hom_ext (Tensor.ext (LinearMap.ext₂ fun a m => ?_)))
    have h₁ := whiskerRight_hom_bimodπ (regularIso A).inv (toBimod M) a m
    have h₂ := leftUnitorBimod_hom_bimodπ (toBimod M) a m
    exact h₂.symm.trans (congrArg (Bimod.leftUnitorBimod (toBimod M)).hom.hom h₁.symm)
  map₂_right_unitor {A B} M := by
    refine Bimod.hom_ext _ _ (ModuleCat.hom_ext (Tensor.ext (LinearMap.ext₂ fun m b => ?_)))
    have h₁ := whiskerLeft_hom_bimodπ (toBimod M) (regularIso B).inv m b
    have h₂ := rightUnitorBimod_hom_bimodπ (toBimod M) m b
    exact h₂.symm.trans (congrArg (Bimod.rightUnitorBimod (toBimod M)).hom.hom h₁.symm)

open scoped ModuleCat.MonModuleEquivalenceAlgebra in
/-- Every monoid object of `k`-modules is that of an algebra. -/
theorem exists_toMon_eq (R : Mon (ModuleCat.{u} k)) : ∃ A : Alg2.{u} k, A.toMon = R :=
  ⟨of k R.X, congrArg (@Mon.mk _ _ _ R.X)
    (MonObj.ext _ _ (ModuleCat.MonoidalCategory.tensor_ext fun _ _ => rfl))⟩

variable (k) in
/-- The Morita bicategory of `k`-algebras is biequivalent to Mathlib's bicategory of monoid objects
and bimodule objects of `k`-modules, and an algebra goes to its monoid object. -/
theorem exists_isBiequivalence_mon : ∃ Φ : Alg2.{u} k ⥤ᵖ Mon (ModuleCat.{u} k),
    (∀ A, Φ.obj A = A.toMon) ∧ Φ.IsBiequivalence := by
  refine ⟨toMonBicategory k, fun _ => rfl, fun R => ?_, fun A B => ?_⟩
  · obtain ⟨A, rfl⟩ := exists_toMon_eq R
    exact ⟨A, ⟨Bicategory.Equivalence.id _⟩⟩
  · have : ((toMonBicategory k).mapFunctor A B).Full :=
      ⟨fun g => ⟨ofBimodHom g, rfl⟩⟩
    have : ((toMonBicategory k).mapFunctor A B).Faithful :=
      ⟨fun h => BimoduleCat.Hom.ext (congrArg (fun g : toBimod _ ⟶ toBimod _ => g.hom.hom) h)⟩
    have : ((toMonBicategory k).mapFunctor A B).EssSurj :=
      ⟨fun P => ⟨ofBimod P, ⟨toBimodOfBimod P⟩⟩⟩
    exact { }

end Alg2

end Morita
