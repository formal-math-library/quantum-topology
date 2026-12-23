/-
The algebra of a Hopf algebra object among complete filtered modules.
-/
import Canon.Lemmas.StatementNotions.CompleteHopf.HopfObject

/-!
# The algebra of a Hopf algebra object

The elements of an algebra object in the category of complete filtered modules form an algebra.  So
every Hopf algebra object in this category is the one of a complete Hopf algebra.

## Main definitions

* `StatementNotions.CompleteFilteredModule.Elements X`: the algebra of the elements of `X`.
* `StatementNotions.CompleteFilteredModule.completeHopfAlgebra X`: the complete Hopf algebra of the
  elements of a Hopf algebra object.

## Main results

* `StatementNotions.CompleteFilteredModule.isCompatible_squareModel`: its Hopf algebra object is `X`.
-/

universe u

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct MonObj

namespace StatementNotions.CompleteFilteredModule

variable {k : Type u} [CommRing k]

/-- The elements of a complete filtered module. -/
def Elements (X : CompleteFilteredModule k) : Type u := X

variable {X Y Z : CompleteFilteredModule k} [MonObj X] [MonObj Y]

variable (X) in
/-- The ring structure of an algebra object. -/
abbrev ring : Ring X where
  __ := X.addCommGroup
  mul x y := app μ[X] (pure x y)
  one := app η[X] (unitIso k 1)
  left_distrib x y z := by
    change app μ[X] (pure x (y + z)) = app μ[X] (pure x y) + app μ[X] (pure x z)
    rw [map_add, map_add]
  right_distrib x y z := by
    change app μ[X] (pure (x + y) z) = app μ[X] (pure x z) + app μ[X] (pure y z)
    rw [map_add, LinearMap.add_apply, map_add]
  zero_mul x := by
    change app μ[X] (pure 0 x) = 0
    rw [map_zero, LinearMap.zero_apply, map_zero]
  mul_zero x := by
    change app μ[X] (pure x 0) = 0
    rw [map_zero, map_zero]
  mul_assoc x y z := by
    have h := LinearMap.congr_fun (congrArg app (MonObj.mul_assoc X)) (pure (pure x y) z)
    rw [app_comp, app_comp, app_comp, app_whiskerRight, app_associator_hom, app_whiskerLeft] at h
    exact h
  one_mul x := by
    have h := LinearMap.congr_fun (congrArg app (MonObj.one_mul X)) (pure (unitIso k 1) x)
    rw [app_comp, app_whiskerRight, app_leftUnitor_hom, one_smul] at h
    exact h
  mul_one x := by
    have h := LinearMap.congr_fun (congrArg app (MonObj.mul_one X)) (pure x (unitIso k 1))
    rw [app_comp, app_whiskerLeft, app_rightUnitor_hom, one_smul] at h
    exact h

variable (X) in
/-- The algebra structure of an algebra object. -/
abbrev algebra : letI := ring X; Algebra k X :=
  letI := ring X
  Algebra.ofModule (fun c x y => by
      change app μ[X] (pure (c • x) y) = c • app μ[X] (pure x y)
      rw [map_smul, LinearMap.smul_apply, map_smul])
    fun c x y => by
      change app μ[X] (pure x (c • y)) = c • app μ[X] (pure x y)
      rw [map_smul, map_smul]

instance : Ring X.Elements := ring X

instance : Algebra k X.Elements := algebra X

variable (X) in
/-- The elements of an algebra object as elements of the module. -/
def elementsEquiv : X.Elements ≃ₗ[k] X where
  __ := Equiv.refl X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem elementsEquiv_mul (x y : X.Elements) :
    X.elementsEquiv (x * y) = app μ[X] (pure (X.elementsEquiv x) (X.elementsEquiv y)) := rfl

theorem elementsEquiv_one : X.elementsEquiv 1 = app η[X] (unitIso k 1) := rfl

/-- The homomorphism of algebras of a morphism of algebra objects. -/
def elementsMap (f : X ⟶ Y) [IsMonHom f] : X.Elements →ₐ[k] Y.Elements :=
  AlgHom.ofLinearMap (Y.elementsEquiv.symm.toLinearMap ∘ₗ app f ∘ₗ X.elementsEquiv.toLinearMap)
    (LinearMap.congr_fun (congrArg app (IsMonHom.one_hom f)) (unitIso k 1))
    fun x y => by
      have h := LinearMap.congr_fun (congrArg app (IsMonHom.mul_hom f))
        (pure (X.elementsEquiv x) (X.elementsEquiv y))
      rw [app_comp, app_comp, app_tensorHom] at h
      exact h

theorem elementsEquiv_elementsMap (f : X ⟶ Y) [IsMonHom f] (x : X.Elements) :
    Y.elementsEquiv (elementsMap f x) = app f (X.elementsEquiv x) := rfl

variable (X) in
/-- The filtration of the algebra of an algebra object. -/
def elementsFiltration (m : ℕ) : Submodule k X.Elements :=
  (X.filtration m).comap X.elementsEquiv.toLinearMap

instance : IsMonHom η[X] where
  mul_hom := by simp [unitors_equal]

instance [BimonObj Z] : IsMonHom (ComonObj.comul (X := Z)) where

variable (X) in
/-- The inclusion `x ↦ x ⊗ 1` of the left factor of the tensor square. -/
def elementsLeft : X.Elements →ₐ[k] (X ⊗ X : CompleteFilteredModule k).Elements :=
  elementsMap ((ρ_ X).inv ≫ X ◁ η[X])

variable (X) in
/-- The inclusion `x ↦ 1 ⊗ x` of the right factor of the tensor square. -/
def elementsRight : X.Elements →ₐ[k] (X ⊗ X : CompleteFilteredModule k).Elements :=
  elementsMap ((λ_ X).inv ≫ η[X] ▷ X)

variable (X) in
/-- The elements of an algebra object and of its tensor square. -/
def squareModel : SquareModel X.elementsFiltration (X ⊗ X).elementsFiltration X.elementsLeft
    X.elementsRight X where
  toObject := X.elementsEquiv
  toSquare := (X ⊗ X).elementsEquiv
  toObject_mem_iff' _ _ := Iff.rfl
  toSquare_mem_iff' _ _ := Iff.rfl
  toSquare_mul x y := by
    rw [elementsEquiv_mul, elementsLeft, elementsRight, elementsEquiv_elementsMap,
      elementsEquiv_elementsMap, app_comp, app_rightUnitor_inv, app_whiskerLeft, app_comp,
      app_leftUnitor_inv, app_whiskerRight, MonObj.tensorObj.mul_def, app_comp, app_tensorμ,
      app_tensorHom, ← elementsEquiv_one, ← elementsEquiv_mul, ← elementsEquiv_mul, mul_one,
      one_mul]

/-- **Every Hopf algebra object** among complete filtered modules is that of its elements. -/
theorem isCompatible_squareModel (X : CompleteFilteredModule k) [HopfObj X] :
    X.squareModel.IsCompatible (elementsMap ComonObj.comul) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- The complete Hopf algebra of the elements of a Hopf algebra object. -/
def completeHopfAlgebra (X : CompleteFilteredModule k) [HopfObj X] :
    CompleteHopfAlgebra X.elementsFiltration (X ⊗ X).elementsFiltration X.elementsLeft
      X.elementsRight (elementsMap ComonObj.comul) :=
  X.isCompatible_squareModel.toCompleteHopfAlgebra

end StatementNotions.CompleteFilteredModule
