/-
A monoidal category from an idempotent object of a semigroupal category.
-/
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Units from idempotent objects

In a semigroupal category an object `e` with `e ⊗ e ≅ e` whose two multiplication functors are
fully faithful is a unit: the unitors are determined by the isomorphism, and the triangle follows
from the pentagon.

* `TensorCat.Semigroupal D`: an associative tensor product with the pentagon.
* `TensorCat.Semigroupal.monoidalCategory`: the monoidal category.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- An associative tensor product with the pentagon. -/
structure Semigroupal (D : Type u) [Category.{v} D] where
  /-- The tensor product of objects. -/
  tensorObj : D → D → D
  /-- The tensor product of morphisms. -/
  tensorHom {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') : tensorObj X Y ⟶ tensorObj X' Y'
  /-- It preserves identities. -/
  tensorHom_id (X Y : D) : tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (tensorObj X Y)
  /-- It preserves composites. -/
  tensorHom_comp {X X' X'' Y Y' Y'' : D} (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y')
    (g' : Y' ⟶ Y'') : tensorHom (f ≫ f') (g ≫ g') = tensorHom f g ≫ tensorHom f' g'
  /-- The associator. -/
  assoc (X Y Z : D) : tensorObj (tensorObj X Y) Z ≅ tensorObj X (tensorObj Y Z)
  /-- It is natural. -/
  assoc_naturality {X X' Y Y' Z Z' : D} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    tensorHom (tensorHom f g) h ≫ (assoc X' Y' Z').hom =
      (assoc X Y Z).hom ≫ tensorHom f (tensorHom g h)
  /-- It satisfies the pentagon. -/
  pentagon (W X Y Z : D) :
    tensorHom (assoc W X Y).hom (𝟙 Z) ≫ (assoc W (tensorObj X Y) Z).hom ≫
        tensorHom (𝟙 W) (assoc X Y Z).hom =
      (assoc (tensorObj W X) Y Z).hom ≫ (assoc W X (tensorObj Y Z)).hom

namespace Semigroupal

variable {D : Type u} [Category.{v} D] (S : Semigroupal D)

/-- Multiplication on the left by an object. -/
@[simps]
def leftMul (X : D) : D ⥤ D where
  obj := S.tensorObj X
  map f := S.tensorHom (𝟙 X) f
  map_id Y := S.tensorHom_id X Y
  map_comp f g := by rw [← S.tensorHom_comp, Category.comp_id]

/-- Multiplication on the right by an object. -/
@[simps]
def rightMul (Y : D) : D ⥤ D where
  obj X := S.tensorObj X Y
  map f := S.tensorHom f (𝟙 Y)
  map_id X := S.tensorHom_id X Y
  map_comp f g := by rw [← S.tensorHom_comp, Category.comp_id]

/-- The tensor product of two isomorphisms. -/
@[simps!]
def tensorIso {X X' Y Y' : D} (f : X ≅ X') (g : Y ≅ Y') : S.tensorObj X Y ≅ S.tensorObj X' Y' where
  hom := S.tensorHom f.hom g.hom
  inv := S.tensorHom f.inv g.inv
  hom_inv_id := by rw [← S.tensorHom_comp, Iso.hom_inv_id, Iso.hom_inv_id, S.tensorHom_id]
  inv_hom_id := by rw [← S.tensorHom_comp, Iso.inv_hom_id, Iso.inv_hom_id, S.tensorHom_id]

instance (X : D) {Y Y' : D} (f : Y ⟶ Y') [IsIso f] : IsIso (S.tensorHom (𝟙 X) f) :=
  (S.tensorIso (Iso.refl X) (asIso f)).isIso_hom

variable {e : D} (u : S.tensorObj e e ≅ e)
  [(S.leftMul e).Full] [(S.leftMul e).Faithful] [(S.rightMul e).Full] [(S.rightMul e).Faithful]

/-- The left unitor of an idempotent object. -/
def leftUnitorIso (X : D) : S.tensorObj e X ≅ X :=
  (S.leftMul e).preimageIso ((S.assoc e e X).symm ≪≫ S.tensorIso u (Iso.refl X))

/-- The right unitor of an idempotent object. -/
def rightUnitorIso (X : D) : S.tensorObj X e ≅ X :=
  (S.rightMul e).preimageIso (S.assoc X e e ≪≫ S.tensorIso (Iso.refl X) u)

omit [(S.rightMul e).Full] [(S.rightMul e).Faithful] in
theorem map_leftUnitorIso (X : D) :
    S.tensorHom (𝟙 e) (S.leftUnitorIso u X).hom =
      (S.assoc e e X).inv ≫ S.tensorHom u.hom (𝟙 X) :=
  (S.leftMul e).map_preimage _

omit [(S.leftMul e).Full] [(S.leftMul e).Faithful] in
theorem map_rightUnitorIso (X : D) :
    S.tensorHom (S.rightUnitorIso u X).hom (𝟙 e) =
      (S.assoc X e e).hom ≫ S.tensorHom (𝟙 X) u.hom :=
  (S.rightMul e).map_preimage _

omit [(S.rightMul e).Full] [(S.rightMul e).Faithful] in
theorem leftUnitorIso_naturality {X Y : D} (f : X ⟶ Y) :
    S.tensorHom (𝟙 e) f ≫ (S.leftUnitorIso u Y).hom = (S.leftUnitorIso u X).hom ≫ f := by
  refine (S.leftMul e).map_injective ?_
  change S.tensorHom (𝟙 e) (S.tensorHom (𝟙 e) f ≫ (S.leftUnitorIso u Y).hom) =
    S.tensorHom (𝟙 e) ((S.leftUnitorIso u X).hom ≫ f)
  rw [← Category.id_comp (𝟙 e), S.tensorHom_comp, S.tensorHom_comp, Category.id_comp,
    map_leftUnitorIso, map_leftUnitorIso]
  rw [← cancel_epi (S.assoc e e X).hom, ← reassoc_of% S.assoc_naturality (𝟙 e) (𝟙 e) f]
  simp [S.tensorHom_id, ← S.tensorHom_comp]

omit [(S.leftMul e).Full] [(S.leftMul e).Faithful] in
theorem rightUnitorIso_naturality {X Y : D} (f : X ⟶ Y) :
    S.tensorHom f (𝟙 e) ≫ (S.rightUnitorIso u Y).hom = (S.rightUnitorIso u X).hom ≫ f := by
  refine (S.rightMul e).map_injective ?_
  change S.tensorHom (S.tensorHom f (𝟙 e) ≫ (S.rightUnitorIso u Y).hom) (𝟙 e) =
    S.tensorHom ((S.rightUnitorIso u X).hom ≫ f) (𝟙 e)
  rw [← Category.id_comp (𝟙 e), S.tensorHom_comp, S.tensorHom_comp, Category.id_comp,
    map_rightUnitorIso, map_rightUnitorIso]
  rw [reassoc_of% S.assoc_naturality f (𝟙 e) (𝟙 e)]
  simp [S.tensorHom_id, ← S.tensorHom_comp]

omit [(S.rightMul e).Full] [(S.rightMul e).Faithful] in
theorem leftUnitorIso_tensor (Y : D) :
    (S.leftUnitorIso u (S.tensorObj e Y)).hom = S.tensorHom (𝟙 e) (S.leftUnitorIso u Y).hom := by
  rw [← cancel_mono (S.leftUnitorIso u Y).hom]
  exact (S.leftUnitorIso_naturality u (S.leftUnitorIso u Y).hom).symm

theorem triangle (X Y : D) :
    (S.assoc X e Y).hom ≫ S.tensorHom (𝟙 X) (S.leftUnitorIso u Y).hom =
      S.tensorHom (S.rightUnitorIso u X).hom (𝟙 Y) := by
  have base : ∀ Z : D, (S.assoc X e (S.tensorObj e Z)).hom ≫
        S.tensorHom (𝟙 X) (S.leftUnitorIso u (S.tensorObj e Z)).hom =
      S.tensorHom (S.rightUnitorIso u X).hom (𝟙 (S.tensorObj e Z)) := by
    intro Z
    rw [← cancel_epi (S.assoc (S.tensorObj X e) e Z).hom, ← reassoc_of% S.pentagon X e e Z,
      ← S.tensorHom_comp, leftUnitorIso_tensor, map_leftUnitorIso, Category.id_comp,
      Iso.hom_inv_id_assoc, ← S.assoc_naturality, ← Category.assoc, ← S.tensorHom_comp,
      Category.id_comp, ← map_rightUnitorIso, S.assoc_naturality, S.tensorHom_id]
  rw [← cancel_epi (S.tensorHom (𝟙 (S.tensorObj X e)) (S.leftUnitorIso u Y).hom)]
  have h := congrArg (· ≫ S.tensorHom (𝟙 X) (S.leftUnitorIso u Y).hom) (base Y)
  simp only [Category.assoc, ← S.tensorHom_comp, Category.id_comp, Category.comp_id] at h
  rw [← S.tensorHom_id X e, reassoc_of% S.assoc_naturality (𝟙 X) (𝟙 e) (S.leftUnitorIso u Y).hom,
    S.tensorHom_id X e, ← S.tensorHom_comp, ← S.tensorHom_comp, ← leftUnitorIso_tensor]
  simp only [Category.id_comp, Category.comp_id]
  exact h

/-- The monoidal category with an idempotent object as unit. -/
@[instance_reducible]
def monoidalCategory : MonoidalCategory D :=
  letI : MonoidalCategoryStruct D :=
    { tensorObj := S.tensorObj
      whiskerLeft := fun X {_ _} f => S.tensorHom (𝟙 X) f
      whiskerRight := fun {_ _} f Y => S.tensorHom f (𝟙 Y)
      tensorHom := fun f g => S.tensorHom f g
      tensorUnit := e
      associator := S.assoc
      leftUnitor := S.leftUnitorIso u
      rightUnitor := S.rightUnitorIso u }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := S.tensorHom_id)
    (id_tensorHom := fun _ {_ _} _ => rfl)
    (tensorHom_id := fun {_ _} _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => (S.tensorHom_comp f₁ g₁ f₂ g₂).symm)
    (associator_naturality := S.assoc_naturality)
    (leftUnitor_naturality := S.leftUnitorIso_naturality u)
    (rightUnitor_naturality := S.rightUnitorIso_naturality u)
    (pentagon := S.pentagon)
    (triangle := S.triangle u)

end Semigroupal

end TensorCat

end
