/-
The tensor product of the spherical cover of a monoidal category.
-/
import Canon.Lemmas.SphericalCover.Basic
import Canon.Lemmas.SquaredNorm.Twist
import Mathlib.CategoryTheory.Monoidal.Transport
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The tensor product of the spherical cover

The spherical cover `TensorCat.SphericalCover C` of a monoidal category `C` is a monoidal
category, and the forgetful functor to `C` is monoidal with identity structure morphisms.

* `TensorCat.leftMate_associator_hom`, `TensorCat.leftMate_leftUnitor_hom` and their
  companions: for the tensor pairings, the left mates of the associators and unitors are
  associators and unitors, as for the right mates; so their two mates agree.
* `TensorCat.SphericalCover.tensorObj`: the tensor product `X ⊗ Y` with the two-sided dual
  `Y' ⊗ X'` and the tensor pairings; the two traces agree on it because each is computed by a
  partial trace over one factor followed by the trace over the other.
* `TensorCat.SphericalCover.instMonoidalCategory`: the monoidal structure, induced from `C`
  along the forgetful functor; it is compatible with the preadditive and linear structures.
-/

open CategoryTheory MonoidalCategory Pivotal

universe w v u

namespace TensorCat

section LeftMateTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
variable (X X' U U' W W' : C) [ExactPairing X' X] [ExactPairing U' U] [ExactPairing W' W]

/-- For the tensor pairings, the left mate of an associator is an associator. -/
theorem leftMate_associator_hom :
    leftMate ((X ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ X')) (X ⊗ (U ⊗ W)) ((W' ⊗ U') ⊗ X')
      (α_ X U W).hom = (α_ W' U' X').hom := by
  symm
  apply CenterInduction.eq_leftMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  monoidal

/-- For the tensor pairings, the left mate of an inverse associator is an inverse
associator. -/
theorem leftMate_associator_inv :
    leftMate (X ⊗ (U ⊗ W)) ((W' ⊗ U') ⊗ X') ((X ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ X'))
      (α_ X U W).inv = (α_ W' U' X').inv := by
  symm
  apply CenterInduction.eq_leftMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  monoidal

/-- The left mate of a right unitor is an inverse left unitor. -/
theorem leftMate_rightUnitor_hom :
    leftMate (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X') X X' (ρ_ X).hom = (λ_ X').inv := by
  symm
  apply CenterInduction.eq_leftMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

/-- The left mate of an inverse right unitor is a left unitor. -/
theorem leftMate_rightUnitor_inv :
    leftMate X X' (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X') (ρ_ X).inv = (λ_ X').hom := by
  symm
  apply CenterInduction.eq_leftMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

/-- The left mate of a left unitor is an inverse right unitor. -/
theorem leftMate_leftUnitor_hom :
    leftMate (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C) X X' (λ_ X).hom = (ρ_ X').inv := by
  symm
  apply CenterInduction.eq_leftMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

/-- The left mate of an inverse left unitor is a right unitor. -/
theorem leftMate_leftUnitor_inv :
    leftMate X X' (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C) (λ_ X).inv = (ρ_ X').hom := by
  symm
  apply CenterInduction.eq_leftMate_of_coevaluation
  simp only [ExactPairing.tensor_coevaluation]
  have : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
  rw [this]
  monoidal

end LeftMateTensor

namespace SphericalCover

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of two objects of the spherical cover: the tensor product of the
underlying objects, with the tensor product of the duals in the opposite order and the tensor
pairings. The two traces agree because each is an iterated partial trace and the two partial
traces over different factors commute. -/
def tensorObj (A B : SphericalCover C) : SphericalCover C where
  obj := A.obj ⊗ B.obj
  dual := B.dual ⊗ A.dual
  pairing := inferInstance
  copairing := inferInstance
  balanced f := by
    rw [rightTrace_tensor B.obj B.dual f, A.balanced,
      ← Pivotal.rightTrace_leftPartialTrace A.obj A.dual B.obj B.dual f, B.balanced,
      ← leftTrace_tensor A.obj A.dual f]

/-- The unit object of the spherical cover: the unit object, which is its own two-sided
dual. -/
def tensorUnit : SphericalCover C where
  obj := 𝟙_ C
  dual := 𝟙_ C
  pairing := inferInstance
  copairing := inferInstance
  balanced f := by
    have h1 : η_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).inv := rfl
    have h2 : ε_ (𝟙_ C) (𝟙_ C) = (ρ_ (𝟙_ C)).hom := rfl
    unfold rightTrace leftTrace
    rw [h1, h2]
    have h3 : (ρ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C)).hom = f := by simp
    have h4 : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ f ≫ (ρ_ (𝟙_ C)).hom = f := by
      rw [← unitors_equal, ← unitors_inv_equal]
      simp
    rw [h3, h4]

/-- The associator of the spherical cover. -/
def associator (A B D : SphericalCover C) :
    tensorObj (tensorObj A B) D ≅ tensorObj A (tensorObj B D) where
  hom := ⟨(α_ A.obj B.obj D.obj).hom, (CenterInduction.rightMate_associator_hom A.obj A.dual B.obj B.dual D.obj D.dual).trans
    (leftMate_associator_hom A.obj A.dual B.obj B.dual D.obj D.dual).symm⟩
  inv := ⟨(α_ A.obj B.obj D.obj).inv, (CenterInduction.rightMate_associator_inv A.obj A.dual B.obj B.dual D.obj D.dual).trans
    (leftMate_associator_inv A.obj A.dual B.obj B.dual D.obj D.dual).symm⟩
  hom_inv_id := hom_ext (Iso.hom_inv_id _)
  inv_hom_id := hom_ext (Iso.inv_hom_id _)

/-- The left unitor of the spherical cover. -/
def leftUnitor (A : SphericalCover C) : tensorObj tensorUnit A ≅ A where
  hom := ⟨(λ_ A.obj).hom, (CenterInduction.rightMate_leftUnitor_hom A.obj A.dual).trans
    (leftMate_leftUnitor_hom A.obj A.dual).symm⟩
  inv := ⟨(λ_ A.obj).inv, (CenterInduction.rightMate_leftUnitor_inv A.obj A.dual).trans
    (leftMate_leftUnitor_inv A.obj A.dual).symm⟩
  hom_inv_id := hom_ext (Iso.hom_inv_id _)
  inv_hom_id := hom_ext (Iso.inv_hom_id _)

/-- The right unitor of the spherical cover. -/
def rightUnitor (A : SphericalCover C) : tensorObj A tensorUnit ≅ A where
  hom := ⟨(ρ_ A.obj).hom, (CenterInduction.rightMate_rightUnitor_hom A.obj A.dual).trans
    (leftMate_rightUnitor_hom A.obj A.dual).symm⟩
  inv := ⟨(ρ_ A.obj).inv, (CenterInduction.rightMate_rightUnitor_inv A.obj A.dual).trans
    (leftMate_rightUnitor_inv A.obj A.dual).symm⟩
  hom_inv_id := hom_ext (Iso.hom_inv_id _)
  inv_hom_id := hom_ext (Iso.inv_hom_id _)

instance instMonoidalCategoryStruct : MonoidalCategoryStruct (SphericalCover C) where
  tensorObj := tensorObj
  whiskerLeft A _ _ f := ⟨A.obj ◁ f.hom, CenterInduction.matesAgree_whiskerLeft A.obj A.dual f.agree⟩
  whiskerRight f B := ⟨f.hom ▷ B.obj, CenterInduction.matesAgree_whiskerRight f.agree B.obj B.dual⟩
  tensorHom f g := ⟨f.hom ⊗ₘ g.hom, CenterInduction.matesAgree_tensorHom f.agree g.agree⟩
  tensorUnit := tensorUnit
  associator := associator
  leftUnitor := leftUnitor
  rightUnitor := rightUnitor

instance instMonoidalCategory : MonoidalCategory (SphericalCover C) :=
  Monoidal.induced (forget C)
    { μIso := fun _ _ => Iso.refl _
      εIso := Iso.refl _
      whiskerLeft_eq := fun A {B₁ B₂} f => by
        change A.obj ◁ f.hom = 𝟙 (A.obj ⊗ B₁.obj) ≫ A.obj ◁ f.hom ≫ 𝟙 (A.obj ⊗ B₂.obj)
        simp
      whiskerRight_eq := fun {A₁ A₂} f B => by
        change f.hom ▷ B.obj = 𝟙 (A₁.obj ⊗ B.obj) ≫ f.hom ▷ B.obj ≫ 𝟙 (A₂.obj ⊗ B.obj)
        simp
      tensorHom_eq := fun {A₁ B₁ A₂ B₂} f g => by
        change f.hom ⊗ₘ g.hom = 𝟙 (A₁.obj ⊗ A₂.obj) ≫ (f.hom ⊗ₘ g.hom) ≫ 𝟙 (B₁.obj ⊗ B₂.obj)
        simp
      associator_eq := fun A B D => by
        change (α_ A.obj B.obj D.obj).hom =
          (𝟙 ((A.obj ⊗ B.obj) ⊗ D.obj) ≫ (𝟙 (A.obj ⊗ B.obj) ⊗ₘ 𝟙 D.obj)) ≫
            (α_ A.obj B.obj D.obj).hom ≫
              ((𝟙 A.obj ⊗ₘ 𝟙 (B.obj ⊗ D.obj)) ≫ 𝟙 (A.obj ⊗ (B.obj ⊗ D.obj)))
        simp
      leftUnitor_eq := fun A => by
        change (λ_ A.obj).hom =
          (𝟙 (𝟙_ C ⊗ A.obj) ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 A.obj)) ≫ (λ_ A.obj).hom
        simp
      rightUnitor_eq := fun A => by
        change (ρ_ A.obj).hom =
          (𝟙 (A.obj ⊗ 𝟙_ C) ≫ (𝟙 A.obj ⊗ₘ 𝟙 (𝟙_ C))) ≫ (ρ_ A.obj).hom
        simp }

instance instForgetMonoidal : (forget C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {A₁ A₂} f B => by
        change f.hom ▷ B.obj ≫ 𝟙 (A₂.obj ⊗ B.obj) = 𝟙 (A₁.obj ⊗ B.obj) ≫ f.hom ▷ B.obj
        simp
      μIso_hom_natural_right := fun {B₁ B₂} A f => by
        change A.obj ◁ f.hom ≫ 𝟙 (A.obj ⊗ B₂.obj) = 𝟙 (A.obj ⊗ B₁.obj) ≫ A.obj ◁ f.hom
        simp
      associativity := fun A B D => by
        change 𝟙 (A.obj ⊗ B.obj) ▷ D.obj ≫ 𝟙 ((A.obj ⊗ B.obj) ⊗ D.obj) ≫
            (α_ A.obj B.obj D.obj).hom =
          (α_ A.obj B.obj D.obj).hom ≫ A.obj ◁ 𝟙 (B.obj ⊗ D.obj) ≫
            𝟙 (A.obj ⊗ (B.obj ⊗ D.obj))
        simp
      left_unitality := fun A => by
        change (λ_ A.obj).hom = 𝟙 (𝟙_ C) ▷ A.obj ≫ 𝟙 (𝟙_ C ⊗ A.obj) ≫ (λ_ A.obj).hom
        simp
      right_unitality := fun A => by
        change (ρ_ A.obj).hom = A.obj ◁ 𝟙 (𝟙_ C) ≫ 𝟙 (A.obj ⊗ 𝟙_ C) ≫ (ρ_ A.obj).hom
        simp }

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

instance instMonoidalPreadditive : MonoidalPreadditive (SphericalCover C) :=
  monoidalPreadditive_of_faithful (forget C)

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

instance instMonoidalLinear : MonoidalLinear k (SphericalCover C) :=
  MonoidalLinear.ofFaithful k (forget C)

end Preadditive

end SphericalCover

end TensorCat
