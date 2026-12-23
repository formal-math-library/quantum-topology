import Canon.Lemmas.TensorCat.Unitary.Resign
import Canon.Lemmas.TensorCat.UnitaryTransport
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# The sign double of a category

The sign double `TensorCat.Signed C` of a category `C` has as objects the pairs `(X, s)` of an
object of `C` and a sign `s = ±1`; its morphisms `(X, s) ⟶ (Y, s')` are the morphisms `X ⟶ Y`
of `C`.  The tensor product is `(X, s) ⊗ (Y, s') = (X ⊗ Y, s * s')` with the structure morphisms
of `C`.

A dagger of `C` gives the dagger `f ↦ (s * s') • f†` of the double.  For a sign function `u` on the
objects of `C`, the functor `X ↦ (X, u X)` is an equivalence from `C` to its double; it carries the
dagger of `C` re-signed by `u` to the dagger of the double, and when `u` is multiplicative on
non-zero tensor products its structure isomorphisms, which are identities of `C`, are unitary.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory Limits

/-- The sign double of a category `C`: its objects are the pairs of an object of `C` and a
sign, and its morphisms are the morphisms of `C` between the underlying objects. -/
def Signed (C : Type u) [Category.{v} C] : Type u :=
  InducedCategory C (Prod.fst : C × ℤˣ → C)

namespace Signed

variable {C : Type u} [Category.{v} C]

instance : Category.{v} (Signed C) :=
  inferInstanceAs (Category.{v} (InducedCategory C (Prod.fst : C × ℤˣ → C)))

instance [Preadditive C] : Preadditive (Signed C) :=
  inferInstanceAs (Preadditive (InducedCategory C (Prod.fst : C × ℤˣ → C)))

instance {R : Type*} [Semiring R] [Preadditive C] [Linear R C] : Linear R (Signed C) :=
  inferInstanceAs (Linear R (InducedCategory C (Prod.fst : C × ℤˣ → C)))

/-- The functor from the sign double to `C` that forgets the signs. -/
def forget : Signed C ⥤ C :=
  inducedFunctor (Prod.fst : C × ℤˣ → C)

instance : (forget (C := C)).Full :=
  inferInstanceAs (inducedFunctor (Prod.fst : C × ℤˣ → C)).Full

instance : (forget (C := C)).Faithful :=
  inferInstanceAs (inducedFunctor (Prod.fst : C × ℤˣ → C)).Faithful

instance [Preadditive C] : (forget (C := C)).Additive :=
  inferInstanceAs (inducedFunctor (Prod.fst : C × ℤˣ → C)).Additive

instance {R : Type*} [Semiring R] [Preadditive C] [Linear R C] : (forget (C := C)).Linear R :=
  inferInstanceAs ((inducedFunctor (Prod.fst : C × ℤˣ → C)).Linear R)

instance : (forget (C := C)).EssSurj where
  mem_essImage X := ⟨(X, 1), ⟨Iso.refl _⟩⟩

instance : (forget (C := C)).IsEquivalence where

section Monoidal

variable [MonoidalCategory C]

/-- The tensor product of the sign double: the tensor product of `C` on objects and morphisms,
and the product of the signs. -/
instance : MonoidalCategoryStruct (Signed C) where
  tensorObj X Y := (X.1 ⊗ Y.1, X.2 * Y.2)
  whiskerLeft X _ _ f := InducedCategory.homMk (X.1 ◁ f.hom)
  whiskerRight f Y := InducedCategory.homMk (f.hom ▷ Y.1)
  tensorHom f g := InducedCategory.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := (𝟙_ C, 1)
  associator X Y Z := InducedCategory.isoMk (α_ X.1 Y.1 Z.1)
  leftUnitor X := InducedCategory.isoMk (λ_ X.1)
  rightUnitor X := InducedCategory.isoMk (ρ_ X.1)

/-- The forgetful functor commutes with the tensor products on the nose. -/
def forgetInducingData : Monoidal.InducingFunctorData (forget (C := C)) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq X Y₁ Y₂ f := by
    change X.1 ◁ f.hom = 𝟙 (X.1 ⊗ Y₁.1) ≫ X.1 ◁ f.hom ≫ 𝟙 (X.1 ⊗ Y₂.1)
    rw [Category.id_comp, Category.comp_id]
  whiskerRight_eq {X₁ X₂} f Y := by
    change f.hom ▷ Y.1 = 𝟙 (X₁.1 ⊗ Y.1) ≫ f.hom ▷ Y.1 ≫ 𝟙 (X₂.1 ⊗ Y.1)
    rw [Category.id_comp, Category.comp_id]
  tensorHom_eq {X₁ Y₁ X₂ Y₂} f g := by
    change f.hom ⊗ₘ g.hom = 𝟙 (X₁.1 ⊗ X₂.1) ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 (Y₁.1 ⊗ Y₂.1)
    rw [Category.id_comp, Category.comp_id]
  εIso := Iso.refl _
  associator_eq X Y Z := by
    change (α_ X.1 Y.1 Z.1).hom =
      (𝟙 ((X.1 ⊗ Y.1) ⊗ Z.1) ≫ (𝟙 (X.1 ⊗ Y.1) ⊗ₘ 𝟙 Z.1)) ≫
        (α_ X.1 Y.1 Z.1).hom ≫ ((𝟙 X.1 ⊗ₘ 𝟙 (Y.1 ⊗ Z.1)) ≫ 𝟙 (X.1 ⊗ (Y.1 ⊗ Z.1)))
    simp
  leftUnitor_eq X := by
    change (λ_ X.1).hom = (𝟙 (𝟙_ C ⊗ X.1) ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 X.1)) ≫ (λ_ X.1).hom
    simp
  rightUnitor_eq X := by
    change (ρ_ X.1).hom = (𝟙 (X.1 ⊗ 𝟙_ C) ≫ (𝟙 X.1 ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ X.1).hom
    simp

instance : MonoidalCategory (Signed C) :=
  Monoidal.induced forget forgetInducingData

end Monoidal

section Dagger

variable [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The dagger of the sign double: the adjoint of `f : (X, s) ⟶ (Y, s')` is `(s * s') • f†`. -/
noncomputable instance : DaggerCategory (Signed C) :=
  (DaggerCategory.transport (forget (C := C))).resign Prod.snd

/-- The adjoint of `f : (X, s) ⟶ (Y, s')` in the sign double is `(s * s') • f†`. -/
theorem dagger_hom {X Y : Signed C} (f : X ⟶ Y) :
    (DaggerCategory.dagger f).hom =
      (((X.2 * Y.2 : ℤˣ) : ℤ) : ℂ) • DaggerCategory.dagger f.hom := by
  have h := DaggerCategory.map_dagger_transport (forget (C := C)) f
  change (forget (C := C)).map ((((X.2 * Y.2 : ℤˣ) : ℤ) : ℂ) •
    (DaggerCategory.transport (forget (C := C))).dagger f) = _
  rw [Functor.map_smul, h]
  rfl

end Dagger

section Incl

/-- The functor from `C` to its sign double that gives the object `X` the sign `u X`. -/
def incl (u : C → ℤˣ) : C ⥤ Signed C where
  obj X := (X, u X)
  map f := InducedCategory.homMk f

variable (u : C → ℤˣ)

instance : (incl u).Faithful where
  map_injective h := congrArg InducedCategory.Hom.hom h

instance : (incl u).Full where
  map_surjective f := ⟨f.hom, rfl⟩

instance : (incl u).EssSurj where
  mem_essImage X := ⟨X.1, ⟨InducedCategory.isoMk (Iso.refl _)⟩⟩

instance : (incl u).IsEquivalence where

instance [Preadditive C] : (incl u).Additive where

instance [Preadditive C] [Linear ℂ C] : (incl u).Linear ℂ where

section Monoidal

variable [MonoidalCategory C]

/-- The functor `X ↦ (X, u X)` is monoidal, with identities of `C` as structure morphisms. -/
instance : (incl u).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := InducedCategory.isoMk (Iso.refl _)
      μIso := fun X Y => InducedCategory.isoMk (Iso.refl _)
      μIso_hom_natural_left := fun {X Y} f X' => by
        apply InducedCategory.hom_ext
        change f ▷ X' ≫ 𝟙 (Y ⊗ X') = 𝟙 (X ⊗ X') ≫ f ▷ X'
        rw [Category.id_comp, Category.comp_id]
      μIso_hom_natural_right := fun {X Y} X' f => by
        apply InducedCategory.hom_ext
        change X' ◁ f ≫ 𝟙 (X' ⊗ Y) = 𝟙 (X' ⊗ X) ≫ X' ◁ f
        rw [Category.id_comp, Category.comp_id]
      associativity := fun X Y Z => by
        apply InducedCategory.hom_ext
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ (Y ⊗ Z))
        simp
      left_unitality := fun X => by
        apply InducedCategory.hom_ext
        change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 (𝟙_ C ⊗ X) ≫ (λ_ X).hom
        simp
      right_unitality := fun X => by
        apply InducedCategory.hom_ext
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (X ⊗ 𝟙_ C) ≫ (ρ_ X).hom
        simp }

/-- The unit cocomparison of `X ↦ (X, u X)` is an identity of `C`. -/
theorem incl_η_hom : (Functor.OplaxMonoidal.η (incl u)).hom = 𝟙 (𝟙_ C) := rfl

/-- The tensor cocomparison of `X ↦ (X, u X)` is an identity of `C`. -/
theorem incl_δ_hom (X Y : C) : (Functor.OplaxMonoidal.δ (incl u) X Y).hom = 𝟙 (X ⊗ Y) := rfl

end Monoidal

section Dagger

variable [Preadditive C] [Linear ℂ C]

/-- The functor `X ↦ (X, u X)` carries a dagger `d'` of `C` that is the dagger of `C` re-signed
by `u` to the dagger of the sign double. -/
theorem incl_map_dagger (d' : DaggerCategory C) [d : DaggerCategory C]
    (hd : ∀ {X Y : C} (f : X ⟶ Y),
      d'.dagger f = (((u X * u Y : ℤˣ) : ℤ) : ℂ) • d.dagger f) {X Y : C} (f : X ⟶ Y) :
    (incl u).map (d'.dagger f) = DaggerCategory.dagger ((incl u).map f) := by
  apply InducedCategory.hom_ext
  rw [dagger_hom]
  exact hd f

variable [d : DaggerCategory C]

variable [MonoidalCategory C]

/-- The unit comparison of `X ↦ (X, u X)` is unitary in the sign double when `u 𝟙 = 1`. -/
theorem dagger_incl_ε (hu₁ : u (𝟙_ C) = 1) :
    DaggerCategory.dagger (Functor.LaxMonoidal.ε (incl u)) = Functor.OplaxMonoidal.η (incl u) := by
  apply InducedCategory.hom_ext
  rw [dagger_hom, incl_η_hom]
  change ((((1 : ℤˣ) * u (𝟙_ C) : ℤˣ) : ℤ) : ℂ) • d.dagger (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C)
  rw [hu₁, one_mul, Units.val_one, Int.cast_one, one_smul, DaggerCategory.dagger_id]

/-- The tensor comparisons of `X ↦ (X, u X)` are unitary in the sign double when `u` is
multiplicative on the tensor products that are not zero. -/
theorem dagger_incl_μ (hu : ∀ X Y : C, ¬ IsZero (X ⊗ Y) → u (X ⊗ Y) = u X * u Y) (X Y : C) :
    DaggerCategory.dagger (Functor.LaxMonoidal.μ (incl u) X Y) =
      Functor.OplaxMonoidal.δ (incl u) X Y := by
  apply InducedCategory.hom_ext
  rw [dagger_hom, incl_δ_hom]
  change ((((u X * u Y) * u (X ⊗ Y) : ℤˣ) : ℤ) : ℂ) • d.dagger (𝟙 (X ⊗ Y)) = 𝟙 (X ⊗ Y)
  by_cases h : IsZero (X ⊗ Y)
  · exact h.eq_of_src _ _
  · rw [hu X Y h, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul,
      DaggerCategory.dagger_id]

end Dagger

end Incl

end Signed

end TensorCat
