import Canon.Other.Proofs.Category.Center.Pivotal
import Canon.Other.Proofs.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.PartialTrace
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Algebra.Module.LinearMap.End

/-!
# Rotations of the morphisms out of an object of the Drinfeld centre

For an object `X` of the centre of a pivotal category and a morphism `φ` that carries a block `U`
from one side of `W` to the other, the morphisms `X ⟶ W` of `C` are rotated by letting `U` pass `X`
by the half-braiding and closing it up. The adjoint of the backward rotation for the trace pairing
rotates the morphisms `W ⟶ X`.
-/

open CategoryTheory MonoidalCategory

namespace Canon.DrinfeldCenter

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- The rotation of the morphisms `X ⟶ W` that closes up `U` on the left. -/
def blockForward (X : DrinfeldCenter C) {U W : C} (φ : W ⊗ U ⟶ U ⊗ W) :
    Module.End k (X.1 ⟶ W) where
  toFun f := leftPartialTrace U ((X.2.β U).inv ≫ f ▷ U ≫ φ)
  map_add' f g := by simp [leftPartialTrace]
  map_smul' r f := by simp [leftPartialTrace]

/-- The rotation of the morphisms `X ⟶ W` that closes up `U` on the right. -/
def blockBackward (X : DrinfeldCenter C) {U W : C} (φ : U ⊗ W ⟶ W ⊗ U) :
    Module.End k (X.1 ⟶ W) where
  toFun f := rightPartialTrace U ((X.2.β U).hom ≫ U ◁ f ≫ φ)
  map_add' f g := by simp [rightPartialTrace]
  map_smul' r f := by simp [rightPartialTrace]

/-- The rotation of the morphisms `W ⟶ X` adjoint to `blockBackward`. -/
def blockCorotation (X : DrinfeldCenter C) {U W : C} (φ : U ⊗ W ⟶ W ⊗ U) :
    Module.End k (W ⟶ X.1) where
  toFun g := leftPartialTrace U (φ ≫ g ▷ U ≫ (X.2.β U).hom)
  map_add' f g := by simp [leftPartialTrace]
  map_smul' r f := by simp [leftPartialTrace]

variable {k}

/-- The corotation is natural in the object of the centre. -/
theorem blockCorotation_naturality {X X' : DrinfeldCenter C} {U W : C} (φ : U ⊗ W ⟶ W ⊗ U)
    (g : W ⟶ X.1) (f : X ⟶ X') :
    blockCorotation k X' φ (g ≫ f.f) = blockCorotation k X φ g ≫ f.f := by
  change leftPartialTrace U _ = leftPartialTrace U _ ≫ f.f
  rw [← Category.id_comp (leftPartialTrace U (φ ≫ g ▷ U ≫ (X.2.β U).hom) ≫ f.f),
    ← leftPartialTrace_naturality]
  simp [f.comm U]

/-- The backward rotation and the corotation are adjoint for the pairing by the trace. -/
theorem catTrace_blockBackward_comp [IsSpherical C] (X : DrinfeldCenter C) {U W : C}
    (φ : U ⊗ W ⟶ W ⊗ U) (f : X.1 ⟶ W) (g : W ⟶ X.1) :
    catTrace (blockBackward k X φ f ≫ g) = catTrace (f ≫ blockCorotation k X φ g) := by
  calc
    catTrace (blockBackward k X φ f ≫ g)
      = catTrace (rightPartialTrace U (((X.2.β U).hom ≫ U ◁ f ≫ φ) ≫ g ▷ U)) := by
        have h := rightPartialTrace_naturality (𝟙 X.1) ((X.2.β U).hom ≫ U ◁ f ≫ φ) g
        simp only [id_whiskerRight, Category.id_comp] at h
        rw [h]; rfl
    _ = catTrace ((X.2.β U).hom ≫ U ◁ f ≫ φ ≫ g ▷ U) := by
        rw [← catTrace_tensor_eq]; simp only [Category.assoc]
    _ = catTrace (U ◁ f ≫ φ ≫ g ▷ U ≫ (X.2.β U).hom) := by
        rw [catTrace_comp_comm]; simp only [Category.assoc]
    _ = catTrace (f ≫ blockCorotation k X φ g) := by
        rw [IsSpherical.trace_eq, IsSpherical.trace_eq, rightCatTrace_tensor_eq]
        congr 1
        have h := leftPartialTrace_naturality f (φ ≫ g ▷ U ≫ (X.2.β U).hom) (𝟙 X.1)
        simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id] at h
        rw [h]; rfl

end Canon.DrinfeldCenter
