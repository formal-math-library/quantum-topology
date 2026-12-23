import Canon.Other.Proofs.Lemmas.Category.CentralAlgebra.Basic
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# The linear and rigid structure of free modules

Free modules over a central commutative algebra form a linear category with biproducts, which is
rigid when the category is, and the free module functor is left adjoint to forgetting the action.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : Center C} [MonObj A]

open CentralAlgebra

namespace FreeModule

section Preadditive

variable [Preadditive C] [MonoidalPreadditive C]

instance {X Y : FreeModule A} : Zero (X ⟶ Y) :=
  ⟨⟨0, by simp⟩⟩

instance {X Y : FreeModule A} : Add (X ⟶ Y) :=
  ⟨fun f g => ⟨f.map + g.map, by simp [f.comm, g.comm]⟩⟩

/-- Right whiskering commutes with negation. -/
theorem neg_whiskerRight {X Y : C} (f : X ⟶ Y) (Z : C) : (-f) ▷ Z = -(f ▷ Z) :=
  (tensorRight Z).map_neg

instance {X Y : FreeModule A} : Neg (X ⟶ Y) :=
  ⟨fun f => ⟨-f.map, by simp [neg_whiskerRight, f.comm]⟩⟩

instance {X Y : FreeModule A} : Sub (X ⟶ Y) :=
  ⟨fun f g => ⟨f.map - g.map, by simp [sub_eq_add_neg, neg_whiskerRight, f.comm, g.comm]⟩⟩

instance {X Y : FreeModule A} : SMul ℕ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.map, by
    rw [show (n • f.map) ▷ A.1 = n • (f.map ▷ A.1) from (tensorRight A.1).map_nsmul]
    simp [f.comm]⟩⟩

instance {X Y : FreeModule A} : SMul ℤ (X ⟶ Y) :=
  ⟨fun n f => ⟨n • f.map, by
    rw [show (n • f.map) ▷ A.1 = n • (f.map ▷ A.1) from (tensorRight A.1).map_zsmul]
    simp [f.comm]⟩⟩

instance {X Y : FreeModule A} : AddCommGroup (X ⟶ Y) :=
  Function.Injective.addCommGroup Hom.map (fun _ _ h => hom_ext h) rfl (fun _ _ => rfl)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance : Preadditive (FreeModule A) where
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- The zero map, in `C`. -/
@[simp]
theorem zero_map {X Y : FreeModule A} : (0 : X ⟶ Y).map = 0 :=
  rfl

/-- A sum of maps, in `C`. -/
@[simp]
theorem add_map {X Y : FreeModule A} (f g : X ⟶ Y) : (f + g).map = f.map + g.map :=
  rfl

section Linear

variable (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C]

instance {X Y : FreeModule A} : SMul k (X ⟶ Y) :=
  ⟨fun a f => ⟨a • f.map, by simp [f.comm]⟩⟩

instance : Linear k (FreeModule A) where
  homModule _ _ := Function.Injective.module k
    { toFun := Hom.map, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (fun _ _ h => hom_ext h) fun _ _ => rfl
  smul_comp _ _ _ _ _ _ := hom_ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := hom_ext (Linear.comp_smul ..)

/-- A scalar multiple of a map, in `C`. -/
@[simp]
theorem smul_map {X Y : FreeModule A} (a : k) (f : X ⟶ Y) : (a • f).map = a • f.map :=
  rfl

/-- Maps out of a free module are linearly equivalent to maps out of its generator. -/
def homLinearEquiv (X Y : FreeModule A) : (X ⟶ Y) ≃ₗ[k] (X.of ⟶ Y.of ⊗ A.1) :=
  { homEquiv X Y with
    map_add' := fun f g => by simp [restrict]
    map_smul' := fun a f => by simp [restrict] }

variable [IsCommMonObj A]

instance : MonoidalPreadditive (FreeModule A) where
  whiskerLeft_zero := hom_ext (by simp)
  zero_whiskerRight := hom_ext (by simp)
  whiskerLeft_add _ _ := hom_ext (by simp)
  add_whiskerRight _ _ := hom_ext (by simp)

instance : MonoidalLinear k (FreeModule A) where
  whiskerLeft_smul _ _ _ _ _ := hom_ext (by simp)
  smul_whiskerRight _ _ _ _ _ := hom_ext (by simp)

end Linear

variable (A)

instance : (free A).Additive where
  map_add := hom_ext (MonoidalPreadditive.add_whiskerRight _ _)

instance (k : Type w) [Semiring k] [Linear k C] [MonoidalLinear k C] :
    Functor.Linear k (free A) where
  map_smul _ _ := hom_ext (MonoidalLinear.smul_whiskerRight _ _ _)

instance [HasFiniteBiproducts C] : HasFiniteBiproducts (FreeModule A) where
  out _ :=
    { has_biproduct := fun f =>
        HasBiproduct.mk
          { bicone := (free A).mapBicone (biproduct.bicone fun j => (f j).of)
            isBilimit := isBilimitOfPreserves (free A) (biproduct.isBilimit _) } }

end Preadditive

section Adjunction

variable (A)

/-- Forgetting the action. -/
@[simps]
def forget : FreeModule A ⥤ C where
  obj X := X.of ⊗ A.1
  map f := f.map

/-- The free module functor is left adjoint to forgetting the action. -/
def freeForgetAdjunction : free A ⊣ forget A :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y => homEquiv ⟨X⟩ Y
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        refine hom_ext ?_
        change (f ≫ g) ▷ A.1 ≫ (α_ _ _ _).hom ≫ Y.of ◁ mul A =
          f ▷ A.1 ≫ g ▷ A.1 ≫ (α_ _ _ _).hom ≫ Y.of ◁ mul A
        simp
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        change (ρ_ X).inv ≫ X ◁ one A ≫ f.map ≫ g.map = ((ρ_ X).inv ≫ X ◁ one A ≫ f.map) ≫ g.map
        erw [Category.assoc, Category.assoc] }

end Adjunction

section Rigid

variable [IsCommMonObj A]

/-- Free modules on objects with right duals have right duals. -/
instance [RightRigidCategory C] : RightRigidCategory (FreeModule A) where
  rightDual X :=
    { rightDual := ⟨X.ofᘁ⟩
      exact := mapExactPairing (free A) X.of X.ofᘁ }

/-- Free modules on objects with left duals have left duals. -/
instance [LeftRigidCategory C] : LeftRigidCategory (FreeModule A) where
  leftDual X :=
    { leftDual := ⟨(ᘁX.of : C)⟩
      exact := mapExactPairing (free A) (ᘁX.of : C) X.of }

/-- Free modules over a rigid category form a rigid category. -/
instance [RigidCategory C] : RigidCategory (FreeModule A) where

end Rigid

end FreeModule

end Canon
