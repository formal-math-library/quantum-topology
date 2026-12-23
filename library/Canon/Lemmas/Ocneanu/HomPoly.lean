/-
Polynomial maps with values in the hom spaces of a linear monoidal category: composition and
whiskering.
-/
import Canon.Lemmas.AlgebraicGeometry.PolyMap
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Polynomial maps into hom spaces

Composition of morphisms is bilinear and whiskering is linear, so composites and whiskerings of
polynomial maps into the hom spaces of a linear monoidal category are polynomial, with the
derivatives given by the Leibniz rule.
-/

namespace PolyMap

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {E : Type*} [AddCommGroup E] [Module k E]

/-- A derivative may be replaced by a linear map with the same values. -/
theorem HasPolyDeriv.congr_deriv {F : Type*} [AddCommGroup F] [Module k F] {p : E → F} {x : E}
    {L L' : E →ₗ[k] F} (hp : HasPolyDeriv k p x L) (h : ∀ δ, L δ = L' δ) :
    HasPolyDeriv k p x L' := by
  rwa [← LinearMap.ext h]

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Comp

variable {X Y Z : C} [Module.Finite k (X ⟶ Y)] {p : E → (X ⟶ Y)} {q : E → (Y ⟶ Z)}

/-- The composite of two polynomial maps into hom spaces is polynomial. -/
theorem IsPolyMap.homComp (hp : IsPolyMap k p) (hq : IsPolyMap k q) :
    IsPolyMap k (fun v => p v ≫ q v) :=
  IsPolyMap.bilin (Linear.comp X Y Z) hp hq

/-- The Leibniz rule for the composite of two maps into hom spaces. -/
theorem HasPolyDeriv.homComp {x : E} {L : E →ₗ[k] (X ⟶ Y)} {L' : E →ₗ[k] (Y ⟶ Z)}
    (hp : HasPolyDeriv k p x L) (hq : HasPolyDeriv k q x L') :
    HasPolyDeriv k (fun v => p v ≫ q v) x
      (Linear.rightComp k X (q x) ∘ₗ L + Linear.leftComp k Z (p x) ∘ₗ L') :=
  (HasPolyDeriv.bilin (Linear.comp X Y Z) hp hq).congr_deriv fun _ => rfl

end Comp

section Whisker

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

variable (k) in
/-- Right whiskering by an object, as a linear map of hom spaces. -/
def whiskerRightHom {X Y : C} (Z : C) : (X ⟶ Y) →ₗ[k] (X ⊗ Z ⟶ Y ⊗ Z) where
  toFun f := f ▷ Z
  map_add' f g := MonoidalPreadditive.add_whiskerRight f g
  map_smul' r f := MonoidalLinear.smul_whiskerRight r f Z

variable (k) in
/-- Left whiskering by an object, as a linear map of hom spaces. -/
def whiskerLeftHom (Z : C) {X Y : C} : (X ⟶ Y) →ₗ[k] (Z ⊗ X ⟶ Z ⊗ Y) where
  toFun f := Z ◁ f
  map_add' f g := MonoidalPreadditive.whiskerLeft_add f g
  map_smul' r f := MonoidalLinear.whiskerLeft_smul Z r f

/-- The linear map of right whiskering is right whiskering. -/
@[simp]
theorem whiskerRightHom_apply {X Y : C} (Z : C) (f : X ⟶ Y) : whiskerRightHom k Z f = f ▷ Z :=
  rfl

/-- The linear map of left whiskering is left whiskering. -/
@[simp]
theorem whiskerLeftHom_apply (Z : C) {X Y : C} (f : X ⟶ Y) : whiskerLeftHom k Z f = Z ◁ f :=
  rfl

variable {X Y : C} {p : E → (X ⟶ Y)}

/-- Right whiskering of a polynomial map into a hom space is polynomial. -/
theorem IsPolyMap.whiskerRight (hp : IsPolyMap k p) (Z : C) : IsPolyMap k (fun v => p v ▷ Z) :=
  (whiskerRightHom k Z).isPolyMap.comp hp

/-- Left whiskering of a polynomial map into a hom space is polynomial. -/
theorem IsPolyMap.whiskerLeft (Z : C) (hp : IsPolyMap k p) : IsPolyMap k (fun v => Z ◁ p v) :=
  (whiskerLeftHom k Z).isPolyMap.comp hp

/-- The derivative of a right whiskering. -/
theorem HasPolyDeriv.whiskerRight {x : E} {L : E →ₗ[k] (X ⟶ Y)} (hp : HasPolyDeriv k p x L)
    (Z : C) : HasPolyDeriv k (fun v => p v ▷ Z) x (whiskerRightHom k Z ∘ₗ L) :=
  HasPolyDeriv.comp (q := whiskerRightHom k Z) ((whiskerRightHom k Z).hasPolyDeriv (p x)) hp

/-- The derivative of a left whiskering. -/
theorem HasPolyDeriv.whiskerLeft (Z : C) {x : E} {L : E →ₗ[k] (X ⟶ Y)}
    (hp : HasPolyDeriv k p x L) :
    HasPolyDeriv k (fun v => Z ◁ p v) x (whiskerLeftHom k Z ∘ₗ L) :=
  HasPolyDeriv.comp (q := whiskerLeftHom k Z) ((whiskerLeftHom k Z).hasPolyDeriv (p x)) hp

end Whisker

end PolyMap
