import Canon.Lemmas.ClassicalLanglands.BunUnipotent.AffineTorsor

/-!
# Functions on a cover that are constant on the fibres

Let `P` be a scheme that is faithfully flat and locally of finite presentation over an affine
scheme.  A function on `P`, given by its values at the points of `P` in algebras, is a function on
the base if it is constant on the fibres.

## Main results

* `Algebra.TensorProduct.exists_algebraMap_eq`: descent of elements.
* `AlgebraicGeometry.exists_point_over`: points over faithfully flat algebras.
* `AlgebraicGeometry.exists_function_of_fibres`: descent of functions.
-/

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

/-- An element of a faithfully flat algebra with equal images in the tensor square comes from the
base. -/
theorem Algebra.TensorProduct.exists_algebraMap_eq {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [Module.FaithfullyFlat A B] {b : B} (h : b ⊗ₜ[A] (1 : B) = 1 ⊗ₜ b) :
    ∃ a, algebraMap A B a = b := by
  let C := LinearMap.range (Algebra.linearMap A B)
  have h' : (1 : B) ⊗ₜ[A] C.mkQ b = 1 ⊗ₜ 0 := by
    have := congrArg (C.mkQ.lTensor B) h
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul] at this
    rw [← this, show C.mkQ 1 = 0 from (Submodule.Quotient.mk_eq_zero C).2
      ⟨1, map_one (algebraMap A B)⟩, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  exact (Submodule.Quotient.mk_eq_zero C).1
    (Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) (B ⧸ C) h')

namespace AlgebraicGeometry

variable {k : CommRingCat.{u}}

/-- A faithfully flat scheme over an affine scheme has a point over a faithfully flat algebra. -/
theorem exists_point_over {A : Type u} [CommRing A] [Algebra k A] {P : Over (Spec k)}
    (π : P ⟶ overSpec A) [Flat π.left] [Surjective π.left] [LocallyOfFinitePresentation π.left] :
    ∃ (O : Type u) (_ : CommRing O) (_ : Algebra A O) (_ : Algebra k O) (_ : IsScalarTower k A O)
      (x : overSpec (k := k) O ⟶ P), Module.FaithfullyFlat A O ∧
        x ≫ π = overSpecMap (IsScalarTower.toAlgHom k A O) := by
  let P' : Over (Spec (CommRingCat.of A)) := Over.mk π.left
  have : Flat P'.hom := inferInstanceAs (Flat π.left)
  have : Surjective P'.hom := inferInstanceAs (Surjective π.left)
  have : LocallyOfFinitePresentation P'.hom := inferInstanceAs (LocallyOfFinitePresentation π.left)
  obtain ⟨O, hO, ⟨p⟩⟩ := exists_point_faithfullyFlat P'
  let _ : Algebra k O := ((algebraMap A O).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A O := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hp : p.left ≫ π.left = Spec.map (CommRingCat.ofHom (algebraMap A O)) := Over.w p
  exact ⟨O, inferInstance, inferInstance, inferInstance, this, Over.homMk p.left (by
    rw [← Over.w π]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)).trans
      (Over.w (overSpecMap (k := k) (IsScalarTower.toAlgHom k A O)))), hO, Over.OverMorphism.ext hp⟩

open Algebra.TensorProduct in
/-- **Functions constant on the fibres** of a faithfully flat map to an affine scheme come from the
base. -/
theorem exists_function_of_fibres {A : Type u} [CommRing A] [Algebra k A] {P : Over (Spec k)}
    (π : P ⟶ overSpec A) [Flat π.left] [Surjective π.left] [LocallyOfFinitePresentation π.left]
    (φ : ∀ (B : Type u) [CommRing B] [Algebra k B], (overSpec (k := k) B ⟶ P) → B)
    (hφ : ∀ {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] (f : B →ₐ[k] B')
      (x : overSpec (k := k) B ⟶ P), φ B' (overSpecMap f ≫ x) = f (φ B x))
    (hc : ∀ {B : Type u} [CommRing B] [Algebra k B] {x x' : overSpec (k := k) B ⟶ P},
      x ≫ π = x' ≫ π → φ B x = φ B x') :
    ∃ a : A, ∀ {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
      (x : overSpec (k := k) B ⟶ P), x ≫ π = overSpecMap f → φ B x = f a := by
  obtain ⟨O, _, _, _, _, x₀, hO, hx₀⟩ := exists_point_over π
  obtain ⟨a, ha⟩ := Algebra.TensorProduct.exists_algebraMap_eq (A := A) (b := φ O x₀) (by
    refine (hφ ((includeLeft : O →ₐ[A] O ⊗[A] O).restrictScalars k) x₀).symm.trans ((hc ?_).trans
      (hφ ((includeRight : O →ₐ[A] O ⊗[A] O).restrictScalars k) x₀))
    rw [Category.assoc, Category.assoc, hx₀, overSpecMap_comp, overSpecMap_comp]
    exact congrArg overSpecMap (AlgHom.ext fun r =>
      ((includeLeft : O →ₐ[A] O ⊗[A] O).commutes r).trans
        ((includeRight : O →ₐ[A] O ⊗[A] O).commutes r).symm))
  refine ⟨a, fun {B} _ _ f x hx => ?_⟩
  let _ : Algebra A B := f.toRingHom.toAlgebra
  have : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  refine Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := O) B ?_
  refine (hφ ((includeRight : B →ₐ[A] O ⊗[A] B).restrictScalars k) x).symm.trans ((hc ?_).trans
    ((hφ ((includeLeft : O →ₐ[A] O ⊗[A] B).restrictScalars k) x₀).trans ?_))
  · rw [Category.assoc, Category.assoc, hx₀, hx, overSpecMap_comp, overSpecMap_comp]
    exact congrArg overSpecMap (AlgHom.ext fun r =>
      ((includeRight : B →ₐ[A] O ⊗[A] B).commutes r).trans
        ((includeLeft : O →ₐ[A] O ⊗[A] B).commutes r).symm)
  · rw [← ha]
    exact ((includeLeft : O →ₐ[A] O ⊗[A] B).commutes a).trans
      ((includeRight : B →ₐ[A] O ⊗[A] B).commutes a).symm

end AlgebraicGeometry

end
