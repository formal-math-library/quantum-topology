import Mathlib.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Free modules over a central commutative algebra

For a commutative algebra `A` in the centre of a monoidal category `C`, the free modules `X ⊗ A`
and their module maps form a monoidal category, and `X ↦ X ⊗ A` is a monoidal functor from `C`.
Maps are kept as maps `X ⊗ A ⟶ Y ⊗ A` commuting with the action, so that both whiskerings are
conjugates of those of `C` and are visibly functorial.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace CentralAlgebra

open scoped MonObj

variable (A : Center C) [MonObj A]

/-- The multiplication of the underlying object of a central algebra. -/
abbrev mul : A.1 ⊗ A.1 ⟶ A.1 :=
  (μ[A]).f

/-- The unit of the underlying object of a central algebra. -/
abbrev one : 𝟙_ C ⟶ A.1 :=
  (η[A]).f

/-- The unit is a left unit in `C`. -/
@[reassoc (attr := simp)]
theorem one_mul : one A ▷ A.1 ≫ mul A = (λ_ A.1).hom :=
  congr_arg Center.Hom.f (MonObj.one_mul A)

/-- The unit is a right unit in `C`. -/
@[reassoc (attr := simp)]
theorem mul_one : A.1 ◁ one A ≫ mul A = (ρ_ A.1).hom :=
  congr_arg Center.Hom.f (MonObj.mul_one A)

/-- The multiplication is associative in `C`. -/
@[reassoc]
theorem mul_assoc : mul A ▷ A.1 ≫ mul A = (α_ A.1 A.1 A.1).hom ≫ A.1 ◁ mul A ≫ mul A :=
  congr_arg Center.Hom.f (MonObj.mul_assoc A)

/-- Commutativity: the half-braiding of `A` with itself does not change the multiplication. -/
@[reassoc (attr := simp)]
theorem half_braiding_mul [IsCommMonObj A] : (A.2.β A.1).hom ≫ mul A = mul A :=
  congr_arg Center.Hom.f (IsCommMonObj.mul_comm A)

/-- The multiplication commutes with the half-braidings. -/
@[reassoc]
theorem mul_half_braiding (U : C) :
    mul A ▷ U ≫ (A.2.β U).hom = (α_ A.1 A.1 U).hom ≫ A.1 ◁ (A.2.β U).hom ≫
      (α_ A.1 U A.1).inv ≫ (A.2.β U).hom ▷ A.1 ≫ (α_ U A.1 A.1).hom ≫ U ◁ mul A := by
  have h := (μ[A]).comm U
  simpa [Center.tensor_β] using h

omit [MonObj A] in
/-- The half-braiding with the unit object. -/
theorem half_braiding_tensorUnit : (A.2.β (𝟙_ C)).hom = (ρ_ A.1).hom ≫ (λ_ A.1).inv := by
  set s := (A.2.β (𝟙_ C)).hom with hs
  have n := A.2.naturality (λ_ (𝟙_ C)).hom
  rw [A.2.monoidal (𝟙_ C) (𝟙_ C), ← hs] at n
  have n' : A.1 ◁ (λ_ (𝟙_ C)).hom ≫ s =
      ((α_ A.1 (𝟙_ C) (𝟙_ C)).inv ≫ s ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C ⊗ A.1)).hom ≫ (λ_ A.1).hom ≫
        (ρ_ A.1).inv) ≫ s := by
    calc A.1 ◁ (λ_ (𝟙_ C)).hom ≫ s
        = _ := n
      _ = 𝟙 _ ⊗≫ s ▷ 𝟙_ C ⊗≫ 𝟙_ C ◁ s ⊗≫ 𝟙 (𝟙_ C ⊗ A.1) := by monoidal
      _ = 𝟙 _ ⊗≫ s ▷ 𝟙_ C ⊗≫ s := by rw [id_whiskerLeft]; monoidal
      _ = _ := by monoidal
  rw [cancel_mono] at n'
  calc s = (ρ_ (A.1 ⊗ 𝟙_ C)).inv ≫ (α_ A.1 (𝟙_ C) (𝟙_ C)).hom ≫
        ((α_ A.1 (𝟙_ C) (𝟙_ C)).inv ≫ s ▷ 𝟙_ C ≫ (ρ_ (𝟙_ C ⊗ A.1)).hom ≫ (λ_ A.1).hom ≫
          (ρ_ A.1).inv) ≫ (ρ_ A.1).hom ≫ (λ_ A.1).inv := by monoidal
    _ = _ := by rw [← n']; monoidal

end CentralAlgebra

open CentralAlgebra

/-- An object of `C`, seen as the free module on it over the central algebra `A`. -/
structure FreeModule (A : Center C) where
  /-- The object generating the free module. -/
  of : C

namespace FreeModule

variable {A : Center C} [MonObj A]

/-- A module map between free modules. -/
@[ext]
structure Hom (X Y : FreeModule A) where
  /-- The map in `C`. -/
  map : X.of ⊗ A.1 ⟶ Y.of ⊗ A.1
  /-- It commutes with the action. -/
  comm : map ▷ A.1 ≫ (α_ Y.of A.1 A.1).hom ≫ Y.of ◁ mul A =
    (α_ X.of A.1 A.1).hom ≫ X.of ◁ mul A ≫ map

instance : Category (FreeModule A) where
  Hom := Hom
  id X := ⟨𝟙 _, by simp⟩
  comp {X Y Z} f g := ⟨f.map ≫ g.map, by
    rw [comp_whiskerRight, Category.assoc, g.comm, reassoc_of% f.comm]⟩
  id_comp f := Hom.ext (Category.id_comp f.map)
  comp_id f := Hom.ext (Category.comp_id f.map)
  assoc f g h := Hom.ext (Category.assoc f.map g.map h.map)

@[ext]
theorem hom_ext {X Y : FreeModule A} {f g : X ⟶ Y} (h : f.map = g.map) : f = g :=
  Hom.ext h

@[simp]
theorem id_map (X : FreeModule A) : Hom.map (𝟙 X) = 𝟙 (X.of ⊗ A.1) :=
  rfl

@[simp, reassoc]
theorem comp_map {X Y Z : FreeModule A} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).map = f.map ≫ g.map :=
  rfl

/-- The module map extending a map out of the generator. -/
@[simps]
def extend {X Y : FreeModule A} (f : X.of ⟶ Y.of ⊗ A.1) : X ⟶ Y where
  map := f ▷ A.1 ≫ (α_ Y.of A.1 A.1).hom ≫ Y.of ◁ mul A
  comm := by
    calc _ = f ▷ A.1 ▷ A.1 ⊗≫ Y.of ◁ (mul A ▷ A.1 ≫ mul A) ⊗≫ 𝟙 (Y.of ⊗ A.1) := by monoidal
      _ = f ▷ A.1 ▷ A.1 ⊗≫ Y.of ◁ A.1 ◁ mul A ⊗≫ Y.of ◁ mul A := by
          rw [CentralAlgebra.mul_assoc]; monoidal
      _ = 𝟙 _ ⊗≫ (f ▷ (A.1 ⊗ A.1) ≫ (Y.of ⊗ A.1) ◁ mul A) ⊗≫ Y.of ◁ mul A := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal

/-- The restriction of a module map to the generator. -/
def restrict {X Y : FreeModule A} (f : X ⟶ Y) : X.of ⟶ Y.of ⊗ A.1 :=
  (ρ_ X.of).inv ≫ X.of ◁ one A ≫ f.map

/-- A module map is the extension of its restriction. -/
@[simp]
theorem extend_restrict {X Y : FreeModule A} (f : X ⟶ Y) : extend (restrict f) = f := by
  ext
  simp only [extend_map, restrict, comp_whiskerRight, Category.assoc]
  rw [f.comm]
  calc _ = 𝟙 _ ⊗≫ X.of ◁ (one A ▷ A.1 ≫ mul A) ⊗≫ f.map := by monoidal
    _ = _ := by rw [CentralAlgebra.one_mul]; monoidal

/-- The restriction of an extension. -/
@[simp]
theorem restrict_extend {X Y : FreeModule A} (f : X.of ⟶ Y.of ⊗ A.1) :
    restrict (extend (X := X) (Y := Y) f) = f := by
  simp only [extend_map, restrict]
  rw [whisker_exchange_assoc]
  calc _ = f ⊗≫ Y.of ◁ (A.1 ◁ one A ≫ mul A) ⊗≫ 𝟙 (Y.of ⊗ A.1) := by monoidal
    _ = _ := by rw [CentralAlgebra.mul_one]; monoidal

/-- Module maps out of a free module correspond to maps out of its generator. -/
@[simps]
def homEquiv (X Y : FreeModule A) : (X ⟶ Y) ≃ (X.of ⟶ Y.of ⊗ A.1) where
  toFun := restrict
  invFun := extend
  left_inv := extend_restrict
  right_inv := restrict_extend

/-- The average of a map in `C` between free modules over a separable algebra. -/
def average (Δ : A.1 ⟶ A.1 ⊗ A.1) (hr : mul A ≫ Δ = Δ ▷ A.1 ≫ (α_ A.1 A.1 A.1).hom ≫ A.1 ◁ mul A)
    {X Y : FreeModule A} (g : Y.of ⊗ A.1 ⟶ X.of ⊗ A.1) : Y ⟶ X where
  map := Y.of ◁ Δ ≫ (α_ Y.of A.1 A.1).inv ≫ g ▷ A.1 ≫ (α_ X.of A.1 A.1).hom ≫ X.of ◁ mul A
  comm := by
    symm
    calc _ = 𝟙 _ ⊗≫ Y.of ◁ (mul A ≫ Δ) ⊗≫ g ▷ A.1 ⊗≫ X.of ◁ mul A ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y.of ◁ Δ ▷ A.1 ⊗≫ ((Y.of ⊗ A.1) ◁ mul A ≫ g ▷ A.1) ⊗≫
            X.of ◁ mul A ⊗≫ 𝟙 _ := by
          rw [hr]; monoidal
      _ = 𝟙 _ ⊗≫ Y.of ◁ Δ ▷ A.1 ⊗≫ g ▷ (A.1 ⊗ A.1) ⊗≫
            X.of ◁ ((α_ A.1 A.1 A.1).hom ≫ A.1 ◁ mul A ≫ mul A) ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; monoidal
      _ = _ := by rw [← CentralAlgebra.mul_assoc]; monoidal

/-- The exchange moving `A` past a second factor. -/
abbrev swap (A : Center C) (X Z : C) : (X ⊗ Z) ⊗ A.1 ≅ (X ⊗ A.1) ⊗ Z :=
  α_ X Z A.1 ≪≫ whiskerLeftIso X (A.2.β Z).symm ≪≫ (α_ X A.1 Z).symm

/-- Whiskering a module map on the left. -/
@[simps]
def whiskerLeftHom (X : C) {Y Z : FreeModule A} (f : Y ⟶ Z) :
    (⟨X ⊗ Y.of⟩ : FreeModule A) ⟶ ⟨X ⊗ Z.of⟩ where
  map := (α_ X Y.of A.1).hom ≫ X ◁ f.map ≫ (α_ X Z.of A.1).inv
  comm := by
    calc _ = 𝟙 _ ⊗≫ X ◁ (f.map ▷ A.1 ≫ (α_ Z.of A.1 A.1).hom ≫ Z.of ◁ mul A) ⊗≫
          𝟙 ((X ⊗ Z.of) ⊗ A.1) := by monoidal
      _ = _ := by rw [f.comm]; monoidal

/-- Whiskering a module map on the right: the map is conjugated by the exchange. -/
@[simps]
def whiskerRightHom {X Y : FreeModule A} (f : X ⟶ Y) (Z : C) :
    (⟨X.of ⊗ Z⟩ : FreeModule A) ⟶ ⟨Y.of ⊗ Z⟩ where
  map := (swap A X.of Z).hom ≫ f.map ▷ Z ≫ (swap A Y.of Z).inv
  comm := by
    set b := (A.2.β Z).hom
    set b' := (A.2.β Z).inv
    have hμ : Z ◁ mul A ≫ b' = (α_ Z A.1 A.1).inv ≫ b' ▷ A.1 ≫ (α_ A.1 Z A.1).hom ≫
        A.1 ◁ b' ≫ (α_ A.1 A.1 Z).inv ≫ mul A ▷ Z := by
      rw [← cancel_mono (A.2.β Z).hom]
      simp [b', CentralAlgebra.mul_half_braiding]
    symm
    calc _ = 𝟙 _ ⊗≫ X.of ◁ (Z ◁ mul A ≫ b') ⊗≫ f.map ▷ Z ⊗≫ Y.of ◁ b ⊗≫ 𝟙 _ := by
          simp [swap, b, b']; monoidal
      _ = 𝟙 _ ⊗≫ X.of ◁ b' ▷ A.1 ⊗≫ (X.of ⊗ A.1) ◁ b' ⊗≫
            ((α_ X.of A.1 A.1).hom ≫ X.of ◁ mul A ≫ f.map) ▷ Z ⊗≫ Y.of ◁ b ⊗≫ 𝟙 _ := by
          rw [hμ]; monoidal
      _ = 𝟙 _ ⊗≫ X.of ◁ b' ▷ A.1 ⊗≫ ((X.of ⊗ A.1) ◁ b' ≫ f.map ▷ (A.1 ⊗ Z)) ⊗≫
            Y.of ◁ (mul A ▷ Z ≫ b) ⊗≫ 𝟙 _ := by
          rw [← f.comm]; monoidal
      _ = 𝟙 _ ⊗≫ X.of ◁ b' ▷ A.1 ⊗≫ f.map ▷ Z ▷ A.1 ⊗≫ Y.of ◁ A.1 ◁ (b' ≫ b) ⊗≫
            Y.of ◁ b ▷ A.1 ⊗≫ Y.of ◁ Z ◁ mul A ⊗≫ 𝟙 _ := by
          rw [whisker_exchange, CentralAlgebra.mul_half_braiding]; monoidal
      _ = _ := by simp [swap, b, b']; monoidal

/-- A composite with an extension is an extension. -/
theorem extend_comp {X Y Z : FreeModule A} (f : X.of ⟶ Y.of ⊗ A.1) (g : Y ⟶ Z) :
    extend (X := X) f ≫ g = extend (f ≫ g.map) := by
  apply (homEquiv _ _).injective
  rw [homEquiv_apply, homEquiv_apply, restrict_extend]
  calc _ = restrict (extend (X := X) (Y := Y) f) ≫ g.map := by simp [restrict]
    _ = _ := by rw [restrict_extend]

/-- Whiskering an extension on the left. -/
theorem whiskerLeftHom_extend (X : C) {Y Z : FreeModule A} (f : Y.of ⟶ Z.of ⊗ A.1) :
    whiskerLeftHom X (extend f) = extend (X ◁ f ≫ (α_ X Z.of A.1).inv) := by
  ext
  simp only [whiskerLeftHom_map, extend_map]
  monoidal

/-- Whiskering an extension on the right. -/
theorem whiskerRightHom_extend {X Y : FreeModule A} (f : X.of ⟶ Y.of ⊗ A.1) (Z : C) :
    whiskerRightHom (extend f) Z = extend (f ▷ Z ≫ (swap A Y.of Z).inv) := by
  ext
  simp only [whiskerRightHom_map, extend_map, swap, Iso.trans_hom, Iso.trans_inv,
    whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  set b := (A.2.β Z).hom
  set b' := (A.2.β Z).inv
  calc _ = 𝟙 _ ⊗≫ (X.of ◁ b' ≫ f ▷ (A.1 ⊗ Z)) ⊗≫ Y.of ◁ (mul A ▷ Z ≫ b) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ f ▷ Z ▷ A.1 ⊗≫ Y.of ◁ A.1 ◁ (b' ≫ b) ⊗≫ Y.of ◁ b ▷ A.1 ⊗≫
          Y.of ◁ Z ◁ mul A ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, CentralAlgebra.mul_half_braiding]; monoidal
    _ = _ := by simp [b, b']; monoidal

/-- The two whiskerings commute: this is where commutativity of `A` is used. -/
theorem whiskerHom_exchange [IsCommMonObj A] {X Y X' Y' : FreeModule A} (f : X ⟶ Y) (g : X' ⟶ Y') :
    whiskerRightHom f X'.of ≫ whiskerLeftHom Y.of g =
      whiskerLeftHom X.of g ≫ whiskerRightHom f Y'.of := by
  obtain ⟨f, rfl⟩ := (homEquiv X Y).symm.surjective f
  obtain ⟨g, rfl⟩ := (homEquiv X' Y').symm.surjective g
  simp only [homEquiv_symm_apply, whiskerRightHom_extend, whiskerLeftHom_extend, extend_comp]
  congr 1
  simp only [extend_map, swap, Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
  calc _ = f ▷ X'.of ⊗≫ Y.of ◁ ((A.2.β X'.of).hom ≫ g ▷ A.1) ⊗≫
        (Y.of ⊗ Y'.of) ◁ mul A := by monoidal
    _ = f ▷ X'.of ⊗≫ Y.of ◁ (A.1 ◁ g ≫ (A.2.β (Y'.of ⊗ A.1)).hom) ⊗≫
          (Y.of ⊗ Y'.of) ◁ mul A := by rw [HalfBraiding.naturality]
    _ = 𝟙 _ ⊗≫ (f ▷ X'.of ≫ (Y.of ⊗ A.1) ◁ g) ⊗≫ Y.of ◁ (A.2.β Y'.of).hom ▷ A.1 ⊗≫
          (Y.of ⊗ Y'.of) ◁ ((A.2.β A.1).hom ≫ mul A) ⊗≫ 𝟙 _ := by
        rw [HalfBraiding.monoidal]; monoidal
    _ = _ := by rw [← whisker_exchange, CentralAlgebra.half_braiding_mul]; monoidal

instance : MonoidalCategoryStruct (FreeModule A) where
  tensorObj X Y := ⟨X.of ⊗ Y.of⟩
  whiskerLeft X _ _ f := whiskerLeftHom X.of f
  whiskerRight f Y := whiskerRightHom f Y.of
  tensorHom {_ Y X' _} f g := whiskerRightHom f X'.of ≫ whiskerLeftHom Y.of g
  tensorUnit := ⟨𝟙_ C⟩
  associator X Y Z :=
    { hom := ⟨(α_ X.of Y.of Z.of).hom ▷ A.1, by monoidal⟩
      inv := ⟨(α_ X.of Y.of Z.of).inv ▷ A.1, by monoidal⟩ }
  leftUnitor X :=
    { hom := ⟨(λ_ X.of).hom ▷ A.1, by monoidal⟩
      inv := ⟨(λ_ X.of).inv ▷ A.1, by monoidal⟩ }
  rightUnitor X :=
    { hom := ⟨(ρ_ X.of).hom ▷ A.1, by monoidal⟩
      inv := ⟨(ρ_ X.of).inv ▷ A.1, by monoidal⟩ }

/-- The generator of a tensor product. -/
@[simp]
theorem tensor_of (X Y : FreeModule A) : (X ⊗ Y).of = X.of ⊗ Y.of :=
  rfl

/-- The generator of the unit. -/
@[simp]
theorem tensorUnit_of : (𝟙_ (FreeModule A)).of = 𝟙_ C :=
  rfl

/-- Left whiskering, in `C`. -/
@[simp]
theorem whiskerLeft_map (X : FreeModule A) {Y Z : FreeModule A} (f : Y ⟶ Z) :
    (X ◁ f).map = (α_ X.of Y.of A.1).hom ≫ X.of ◁ f.map ≫ (α_ X.of Z.of A.1).inv :=
  rfl

/-- Right whiskering, in `C`. -/
@[simp]
theorem whiskerRight_map {X Y : FreeModule A} (f : X ⟶ Y) (Z : FreeModule A) :
    (f ▷ Z).map = (swap A X.of Z.of).hom ≫ f.map ▷ Z.of ≫ (swap A Y.of Z.of).inv :=
  rfl

/-- The associator, in `C`. -/
@[simp]
theorem associator_hom_map (X Y Z : FreeModule A) :
    (α_ X Y Z).hom.map = (α_ X.of Y.of Z.of).hom ▷ A.1 :=
  rfl

/-- The left unitor, in `C`. -/
@[simp]
theorem leftUnitor_hom_map (X : FreeModule A) : (λ_ X).hom.map = (λ_ X.of).hom ▷ A.1 :=
  rfl

/-- The right unitor, in `C`. -/
@[simp]
theorem rightUnitor_hom_map (X : FreeModule A) : (ρ_ X).hom.map = (ρ_ X.of).hom ▷ A.1 :=
  rfl

/-- Right whiskering by a product is iterated right whiskering. -/
theorem whiskerRightHom_tensor {X Y : FreeModule A} (f : X ⟶ Y) (Z W : FreeModule A) :
    (whiskerRightHom (whiskerRightHom f Z.of) W.of) ≫ (α_ Y Z W).hom =
      (α_ X Z W).hom ≫ whiskerRightHom f (Z.of ⊗ W.of) := by
  ext
  change _ ≫ (α_ _ _ _).hom ▷ A.1 = (α_ _ _ _).hom ▷ A.1 ≫ _
  simp only [whiskerRightHom_map, swap, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
  have h : A.2.β (Z.of ⊗ W.of) = (α_ A.1 Z.of W.of).symm ≪≫
      whiskerRightIso (A.2.β Z.of) W.of ≪≫ α_ Z.of A.1 W.of ≪≫
      whiskerLeftIso Z.of (A.2.β W.of) ≪≫ (α_ Z.of W.of A.1).symm := Iso.ext (by simp)
  rw [h]
  simp

variable [IsCommMonObj A]

instance : MonoidalCategory (FreeModule A) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    ext; simp [MonoidalCategoryStruct.tensorHom, swap]
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    have h₁ : whiskerRightHom (f₁ ≫ g₁) X₂.of =
        whiskerRightHom f₁ X₂.of ≫ whiskerRightHom g₁ X₂.of := by ext; simp [swap]
    have h₂ : whiskerLeftHom Z₁.of (f₂ ≫ g₂) =
        whiskerLeftHom Z₁.of f₂ ≫ whiskerLeftHom Z₁.of g₂ := by ext; simp
    change (whiskerRightHom f₁ X₂.of ≫ whiskerLeftHom Y₁.of f₂) ≫
      whiskerRightHom g₁ Y₂.of ≫ whiskerLeftHom Z₁.of g₂ =
        whiskerRightHom (f₁ ≫ g₁) X₂.of ≫ whiskerLeftHom Z₁.of (f₂ ≫ g₂)
    rw [h₁, h₂]
    simp only [Category.assoc]
    rw [← reassoc_of% whiskerHom_exchange g₁ f₂]
  whiskerLeft_id X Y := by ext; simp
  id_whiskerRight X Y := by ext; simp [swap]
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    have h₁ := whiskerRightHom_tensor f₁ X₂ X₃
    have h₂ : (whiskerRightHom (whiskerLeftHom Y₁.of f₂) X₃.of) ≫ (α_ Y₁ Y₂ X₃).hom =
        (α_ Y₁ X₂ X₃).hom ≫ whiskerLeftHom Y₁.of (whiskerRightHom f₂ X₃.of) := by
      ext
      change _ ≫ (α_ _ _ _).hom ▷ A.1 = (α_ _ _ _).hom ▷ A.1 ≫ _
      simp only [whiskerRightHom_map, whiskerLeftHom_map, swap, Iso.trans_hom, Iso.trans_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
      monoidal
    have h₃ : (whiskerLeftHom (Y₁.of ⊗ Y₂.of) f₃) ≫ (α_ Y₁ Y₂ Y₃).hom =
        (α_ Y₁ Y₂ X₃).hom ≫ whiskerLeftHom Y₁.of (whiskerLeftHom Y₂.of f₃) := by
      ext
      change _ ≫ (α_ _ _ _).hom ▷ A.1 = (α_ _ _ _).hom ▷ A.1 ≫ _
      simp only [whiskerLeftHom_map]
      monoidal
    change (whiskerRightHom (whiskerRightHom f₁ X₂.of ≫ whiskerLeftHom Y₁.of f₂) X₃.of ≫
      whiskerLeftHom (Y₁.of ⊗ Y₂.of) f₃) ≫ (α_ Y₁ Y₂ Y₃).hom =
        (α_ X₁ X₂ X₃).hom ≫ whiskerRightHom f₁ (X₂.of ⊗ X₃.of) ≫
          whiskerLeftHom Y₁.of (whiskerRightHom f₂ X₃.of ≫ whiskerLeftHom Y₂.of f₃)
    have e₁ {P Q R : FreeModule A} (u : P ⟶ Q) (v : Q ⟶ R) (Z : C) :
        whiskerRightHom (u ≫ v) Z = whiskerRightHom u Z ≫ whiskerRightHom v Z := by
      ext; simp [swap]
    have e₂ {P Q R : FreeModule A} (u : P ⟶ Q) (v : Q ⟶ R) (Z : C) :
        whiskerLeftHom Z (u ≫ v) = whiskerLeftHom Z u ≫ whiskerLeftHom Z v := by
      ext; simp
    rw [e₁, e₂]
    simp only [Category.assoc]
    rw [h₃, reassoc_of% h₂, reassoc_of% h₁]
  leftUnitor_naturality f := by
    ext
    simp
  rightUnitor_naturality {X Y} f := by
    ext
    have h : A.2.β (𝟙_ C) = ρ_ A.1 ≪≫ (λ_ A.1).symm :=
      Iso.ext (CentralAlgebra.half_braiding_tensorUnit A)
    simp [swap, h]
  pentagon W X Y Z := by
    ext
    simp only [comp_map, whiskerLeft_map, whiskerRight_map, associator_hom_map, tensor_of, swap,
      Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
      Iso.symm_inv]
    calc _ = 𝟙 _ ⊗≫ (W.of ⊗ X.of ⊗ Y.of) ◁ ((A.2.β Z.of).inv ≫ (A.2.β Z.of).hom) ⊗≫ 𝟙 _ := by
          monoidal
      _ = _ := by rw [Iso.inv_hom_id]; monoidal
  triangle X Y := by
    ext
    simp only [comp_map, whiskerLeft_map, whiskerRight_map, associator_hom_map, tensor_of,
      leftUnitor_hom_map, rightUnitor_hom_map, tensorUnit_of, swap,
      Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom,
      Iso.symm_inv]
    calc _ = 𝟙 _ ⊗≫ (X.of ⊗ Y.of) ◁ 𝟙 A.1 ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ X.of ◁ ((A.2.β Y.of).inv ≫ (A.2.β Y.of).hom) ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; monoidal
      _ = _ := by monoidal

variable (A)

/-- The free module functor. -/
@[simps]
def free : C ⥤ FreeModule A where
  obj X := ⟨X⟩
  map f := ⟨f ▷ A.1, by
    calc _ = 𝟙 _ ⊗≫ (f ▷ (A.1 ⊗ A.1) ≫ _ ◁ mul A) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [← whisker_exchange]; monoidal⟩

instance : (free A).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z => by
        refine hom_ext ?_
        change ((swap A X Z).hom ≫ f ▷ A.1 ▷ Z ≫ (swap A Y Z).inv) ≫ 𝟙 ((Y ⊗ Z) ⊗ A.1) =
          𝟙 ((X ⊗ Z) ⊗ A.1) ≫ f ▷ Z ▷ A.1
        simp only [Category.comp_id, Category.id_comp, swap, Iso.trans_hom, Iso.trans_inv,
          whiskerLeftIso_hom, whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
        calc _ = 𝟙 _ ⊗≫ (X ◁ (A.2.β Z).inv ≫ f ▷ (A.1 ⊗ Z)) ⊗≫ Y ◁ (A.2.β Z).hom ⊗≫ 𝟙 _ := by
              monoidal
          _ = 𝟙 _ ⊗≫ f ▷ (Z ⊗ A.1) ⊗≫ Y ◁ ((A.2.β Z).inv ≫ (A.2.β Z).hom) ⊗≫ 𝟙 _ := by
              rw [whisker_exchange]; monoidal
          _ = _ := by rw [Iso.inv_hom_id]; monoidal
      μIso_hom_natural_right := fun {X Y} Z f => by
        refine hom_ext ?_
        change ((α_ Z X A.1).hom ≫ Z ◁ f ▷ A.1 ≫ (α_ Z Y A.1).inv) ≫ 𝟙 ((Z ⊗ Y) ⊗ A.1) =
          𝟙 ((Z ⊗ X) ⊗ A.1) ≫ (Z ◁ f) ▷ A.1
        simp
      associativity := fun X Y Z => by
        refine hom_ext ?_
        change ((swap A (X ⊗ Y) Z).hom ≫ 𝟙 ((X ⊗ Y) ⊗ A.1) ▷ Z ≫ (swap A (X ⊗ Y) Z).inv) ≫
          𝟙 (((X ⊗ Y) ⊗ Z) ⊗ A.1) ≫ (α_ X Y Z).hom ▷ A.1 = (α_ X Y Z).hom ▷ A.1 ≫
            ((α_ X (Y ⊗ Z) A.1).hom ≫ X ◁ 𝟙 ((Y ⊗ Z) ⊗ A.1) ≫ (α_ X (Y ⊗ Z) A.1).inv) ≫
              𝟙 ((X ⊗ Y ⊗ Z) ⊗ A.1)
        simp [swap]
      left_unitality := fun X => by
        refine hom_ext ?_
        change (λ_ X).hom ▷ A.1 = ((swap A (𝟙_ C) X).hom ≫ 𝟙 (𝟙_ C ⊗ A.1) ▷ X ≫
          (swap A (𝟙_ C) X).inv) ≫ 𝟙 ((𝟙_ C ⊗ X) ⊗ A.1) ≫ (λ_ X).hom ▷ A.1
        simp [swap]
      right_unitality := fun X => by
        refine hom_ext ?_
        change (ρ_ X).hom ▷ A.1 = ((α_ X (𝟙_ C) A.1).hom ≫ X ◁ 𝟙 (𝟙_ C ⊗ A.1) ≫
          (α_ X (𝟙_ C) A.1).inv) ≫ 𝟙 ((X ⊗ 𝟙_ C) ⊗ A.1) ≫ (ρ_ X).hom ▷ A.1
        simp }

end FreeModule

end Canon
