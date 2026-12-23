import Canon.Lemmas.Subfactor.InnerProductBimoduleTensor
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.Unitarise.CStarOfPositive
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The unitary tensor category of bimodules with inner products

Let `A` be a complex algebra with an involution and `K` a class of `A`-`A`-bimodules that contains
the unit bimodule and is closed under the tensor product over `A`. The bimodules of `K`
that are equipped with an inner product with a finite frame (`Subfactor.BimodPairing`) form a
category `Subfactor.FormBimod K`, whose morphisms are all the maps of bimodules. It is a
`ℂ`-linear monoidal category under the tensor product over `A`, the adjoint of maps is a dagger
on it, and when the involution of `A` is definite this dagger satisfies the laws of a unitary
fusion category. Forgetting the inner
products is a monoidal functor to the full subcategory on `K`, full and faithful, and it is an
equivalence as soon as every bimodule of `K` has an inner product with a finite frame.
-/

open CategoryTheory MonoidalCategory TensorProduct MulOpposite

universe u

namespace Subfactor

variable {A : Type u} [Ring A] [Algebra ℂ A] [StarRing A]

/-- A bimodule of the class `K` together with an inner product with a finite frame. -/
structure FormBimod (K : ObjectProperty (BimodCatB ℂ A)) where
  /-- The underlying bimodule, an object of the full subcategory on `K`. -/
  obj : K.FullSubcategory
  /-- The inner product. -/
  form : BimodPairing obj.obj.toModuleCat

namespace FormBimod

variable (K : ObjectProperty (BimodCatB ℂ A))

/-- The morphisms between two bimodules with inner products are all the maps of bimodules. -/
instance : Category.{u} (FormBimod K) :=
  inferInstanceAs (Category.{u} (InducedCategory K.FullSubcategory FormBimod.obj))

/-- Maps of bimodules with inner products are added as maps of bimodules. -/
instance : Preadditive (FormBimod K) :=
  inferInstanceAs (Preadditive (InducedCategory K.FullSubcategory FormBimod.obj))

/-- Maps of bimodules with inner products are multiplied by scalars as maps of bimodules. -/
instance : Linear ℂ (FormBimod K) :=
  inferInstanceAs (Linear ℂ (InducedCategory K.FullSubcategory FormBimod.obj))

/-- The functor that forgets the inner products. -/
def forget : FormBimod K ⥤ K.FullSubcategory :=
  inducedFunctor FormBimod.obj

/-- Forgetting the inner products is a full functor. -/
instance : (forget K).Full :=
  inferInstanceAs (inducedFunctor FormBimod.obj).Full

/-- Forgetting the inner products is a faithful functor. -/
instance : (forget K).Faithful :=
  inferInstanceAs (inducedFunctor FormBimod.obj).Faithful

/-- Forgetting the inner products is an additive functor. -/
instance : (forget K).Additive :=
  inferInstanceAs (inducedFunctor FormBimod.obj).Additive

/-- Forgetting the inner products is a linear functor. -/
instance : (forget K).Linear ℂ :=
  inferInstanceAs ((inducedFunctor FormBimod.obj).Linear ℂ)

variable {K} in
/-- Two morphisms of bimodules with inner products are equal when they are equal as maps of
bimodules. -/
@[ext]
theorem hom_ext {X Y : FormBimod K} {f g : X ⟶ Y} (h : f.hom.hom = g.hom.hom) : f = g :=
  InducedCategory.hom_ext (ObjectProperty.hom_ext _ h)

/-- The forgetful functor sends a bimodule with an inner product to the bimodule. -/
@[simp] theorem forget_obj (X : FormBimod K) : (forget K).obj X = X.obj := rfl

/-- The forgetful functor sends a morphism to the underlying map of bimodules. -/
@[simp] theorem forget_map {X Y : FormBimod K} (f : X ⟶ Y) : (forget K).map f = f.hom := rfl

variable [K.IsMonoidal]

/-- The tensor product of bimodules with inner products: the tensor product over `A` with the
inner product `⟨x ⊗ y, x' ⊗ y'⟩ = ⟨y, ⟨x, x'⟩ y'⟩`; the unit object is `A` with `⟨a, b⟩ = a⋆ b`, and
the tensor product of morphisms and the associativity and unit isomorphisms are those of
bimodules. -/
@[simps]
noncomputable instance : MonoidalCategoryStruct (FormBimod K) where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj, BimodPairing.tensor X.form Y.form⟩
  whiskerLeft X _ _ f := InducedCategory.homMk (X.obj ◁ f.hom)
  whiskerRight f Y := InducedCategory.homMk (f.hom ▷ Y.obj)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨𝟙_ _, BimodPairing.unit A⟩
  associator X Y Z := InducedCategory.isoMk (α_ X.obj Y.obj Z.obj)
  leftUnitor X := InducedCategory.isoMk (λ_ X.obj)
  rightUnitor X := InducedCategory.isoMk (ρ_ X.obj)

/-- The bimodules with inner products form a monoidal category: the laws are those of the
category of bimodules, along the faithful functor that forgets the inner products. -/
noncomputable instance : MonoidalCategory (FormBimod K) :=
  Monoidal.induced (forget K)
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _ }

/-- Forgetting the inner products is a monoidal functor, with identities as the comparison
isomorphisms. -/
noncomputable instance : (forget K).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

section Dagger

omit [K.IsMonoidal]

variable [StarModule ℂ A]

/-- The dagger of the category of bimodules with inner products: the adjoint of a map of
bimodules. -/
noncomputable instance : TensorCat.DaggerCategory (FormBimod K) where
  dagger {X Y} :=
    { toFun := fun f => InducedCategory.homMk
        (ObjectProperty.homMk (BimodPairing.adjoint X.form Y.form f.hom.hom))
      map_add' := fun f g => by
        ext : 1
        exact BimodPairing.adjoint_add X.form Y.form f.hom.hom g.hom.hom
      map_smul' := fun c f => by
        ext : 1
        exact BimodPairing.adjoint_smul X.form Y.form c f.hom.hom }
  dagger_comp {X Y Z} f g := by
    ext : 1
    exact BimodPairing.adjoint_comp X.form Y.form Z.form f.hom.hom g.hom.hom
  dagger_dagger {X Y} f := by
    ext : 1
    exact BimodPairing.adjoint_adjoint X.form Y.form f.hom.hom

end Dagger

section Unitary

variable [StarModule ℂ A] [IsStarDefinite A]

omit [K.IsMonoidal] in
/-- The adjoint of maps of bimodules with inner products is a positive dagger. -/
theorem isPositiveDagger : TensorCat.IsPositiveDagger (FormBimod K) :=
  TensorCat.isPositiveDagger_of_add_eq_zero fun {X Y Z} f g h => by
    ext : 1
    exact BimodPairing.eq_zero_of_comp_adjoint_add_comp_adjoint X.form Y.form f.hom.hom Z.form
      g.hom.hom (congrArg (fun k => k.hom.hom) h)

/-- The adjoint of maps of bimodules satisfies the laws of a unitary fusion category: it is
positive, it commutes with the tensor product of morphisms, and the associativity and unit
isomorphisms are unitary. -/
theorem isUnitaryFusion [TensorCat.IsFusion ℂ (FormBimod K)] :
    TensorCat.IsUnitaryFusion (FormBimod K) :=
  have : FurtherNotions.IsProperMonoidalDagger (FormBimod K) :=
    { eq_zero_of_dagger_comp_self := fun {X Y} f h => by
        ext : 1
        exact BimodPairing.eq_zero_of_adjoint_comp_self X.form Y.form f.hom.hom
          (congrArg (fun g => g.hom.hom) h)
      dagger_tensorHom := fun {W X Y Z} f g => by
        ext : 1
        exact BimodPairing.adjoint_map W.form Y.form X.form Z.form f.hom.hom g.hom.hom
      dagger_associator := fun X Y Z => by
        ext : 1
        exact BimodPairing.adjoint_assocHom X.form Y.form Z.form
      dagger_leftUnitor := fun X => by
        ext : 1
        exact BimodPairing.adjoint_leftUnitorHom X.form
      dagger_rightUnitor := fun X => by
        ext : 1
        exact BimodPairing.adjoint_rightUnitorHom X.form }
  FurtherNotions.isUnitaryFusion_of_isPositiveDagger (isPositiveDagger K)

end Unitary

section Equivalence

omit [K.IsMonoidal] in
/-- If every bimodule of the class `K` has an inner product with a finite frame, the functor
that forgets the inner products is essentially surjective. -/
theorem essSurj_forget (h : ∀ X : BimodCatB ℂ A, K X → Nonempty (BimodPairing X.toModuleCat)) :
    (forget K).EssSurj where
  mem_essImage X := ⟨⟨X, (h X.obj X.property).some⟩, ⟨Iso.refl _⟩⟩

/-- If every bimodule of the class `K` has an inner product with a finite frame, the category of
the bimodules of `K` with inner products is tensor equivalent to the category of the bimodules
of `K`. -/
theorem isTensorEquivalent (h : ∀ X : BimodCatB ℂ A, K X → Nonempty (BimodPairing X.toModuleCat)) :
    TensorCat.IsTensorEquivalent ℂ (FormBimod K) K.FullSubcategory := by
  have := essSurj_forget K h
  have : (forget K).IsEquivalence := { }
  exact ⟨forget K, inferInstance, TensorCat.IsTensorFunctor.of_isEquivalence (forget K), this⟩

end Equivalence

end FormBimod

end Subfactor
