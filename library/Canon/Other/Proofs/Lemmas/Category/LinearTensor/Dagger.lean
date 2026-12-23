import Canon.Other.Proofs.Category.Unitary
import Canon.Other.Proofs.Lemmas.Category.LinearTensor.Monoidal

/-!
# Adjoints of morphisms in a tensor product of categories

Daggers of two `ℂ`-linear monoidal categories act componentwise on the category of pairs, as an
antilinear involution compatible with composition and tensor products.
-/

open CategoryTheory MonoidalCategory TensorProduct ComplexConjugate

noncomputable section

namespace Canon.LinearTensor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]

/-- The dagger as a conjugate-linear map. -/
def daggerMap (U : MonoidalUnitaryStructure C) (X Y : C) :
    (X ⟶ Y) →ₛₗ[starRingEnd ℂ] (Y ⟶ X) where
  toFun := U.dagger
  map_add' := U.dagger_add
  map_smul' := U.dagger_smul

variable (U : MonoidalUnitaryStructure C) (V : MonoidalUnitaryStructure D)

/-- The componentwise adjoint of a morphism of pairs. -/
def dagger {X Y : LinearTensor ℂ C D} (f : X ⟶ Y) : Y ⟶ X :=
  TensorProduct.map (daggerMap U X.fst Y.fst) (daggerMap V X.snd Y.snd) f

/-- The adjoint of a pure morphism is taken componentwise. -/
@[simp]
theorem dagger_homMk {X Y : LinearTensor ℂ C D} (a : X.fst ⟶ Y.fst) (b : X.snd ⟶ Y.snd) :
    dagger U V (homMk a b : X ⟶ Y) = homMk (U.dagger a) (V.dagger b) :=
  TensorProduct.map_tmul _ _ a b

/-- The adjoint is additive. -/
theorem dagger_add {X Y : LinearTensor ℂ C D} (f g : X ⟶ Y) :
    dagger U V (f + g) = dagger U V f + dagger U V g :=
  map_add (TensorProduct.map (daggerMap U X.fst Y.fst) (daggerMap V X.snd Y.snd)) f g

/-- The adjoint of zero vanishes. -/
@[simp]
theorem dagger_zero (X Y : LinearTensor ℂ C D) : dagger U V (0 : X ⟶ Y) = 0 :=
  map_zero (TensorProduct.map (daggerMap U X.fst Y.fst) (daggerMap V X.snd Y.snd))

/-- The adjoint conjugates scalars. -/
theorem dagger_smul {X Y : LinearTensor ℂ C D} (z : ℂ) (f : X ⟶ Y) :
    dagger U V (z • f) = conj z • dagger U V f :=
  map_smulₛₗ (TensorProduct.map (daggerMap U X.fst Y.fst) (daggerMap V X.snd Y.snd)) z f

/-- The adjoint of a sum. -/
theorem dagger_sum {X Y : LinearTensor ℂ C D} {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    dagger U V (∑ i ∈ s, f i) = ∑ i ∈ s, dagger U V (f i) :=
  map_sum (TensorProduct.map (daggerMap U X.fst Y.fst) (daggerMap V X.snd Y.snd)) f s

/-- The adjoint is an involution. -/
theorem dagger_dagger {X Y : LinearTensor ℂ C D} (f : X ⟶ Y) :
    dagger U V (dagger U V f) = f := by
  induction f using hom_induction with
  | zero => simp
  | homMk a b => simp [U.dagger_dagger, V.dagger_dagger]
  | add x y hx hy => rw [dagger_add, dagger_add, hx, hy]

/-- The adjoint reverses composition. -/
theorem dagger_comp {X Y Z : LinearTensor ℂ C D} (f : X ⟶ Y) (g : Y ⟶ Z) :
    dagger U V (f ≫ g) = dagger U V g ≫ dagger U V f := by
  induction f using hom_induction with
  | zero => simp
  | add x y hx hy => simp only [Preadditive.add_comp, dagger_add, Preadditive.comp_add, hx, hy]
  | homMk a b =>
    induction g using hom_induction with
    | zero => simp
    | add x y hx hy => simp only [Preadditive.comp_add, dagger_add, Preadditive.add_comp, hx, hy]
    | homMk c d => simp [U.dagger_comp, V.dagger_comp]

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C] [MonoidalPreadditive D] [MonoidalLinear ℂ D]

/-- The adjoint is compatible with tensor products. -/
theorem dagger_tensorHom {X Y X' Y' : LinearTensor ℂ C D} (f : X ⟶ Y) (g : X' ⟶ Y') :
    dagger U V (f ⊗ₘ g) = dagger U V f ⊗ₘ dagger U V g := by
  simp only [tensorHom_eq]
  induction f using hom_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply, dagger_zero]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, dagger_add, hx, hy]
  | homMk a b =>
    induction g using hom_induction with
    | zero => simp only [map_zero, dagger_zero]
    | add x y hx hy => simp only [map_add, dagger_add, hx, hy]
    | homMk c d =>
      simp only [tensorMap_homMk, dagger_homMk, U.dagger_tensorHom, V.dagger_tensorHom]

/-- Componentwise associators are unitary. -/
theorem dagger_associator (X Y Z : LinearTensor ℂ C D) :
    dagger U V (α_ X Y Z).hom = (α_ X Y Z).inv :=
  (dagger_homMk U V _ _).trans (congrArg₂ homMk (U.dagger_associator ..) (V.dagger_associator ..))

/-- Componentwise left unitors are unitary. -/
theorem dagger_leftUnitor (X : LinearTensor ℂ C D) : dagger U V (λ_ X).hom = (λ_ X).inv :=
  (dagger_homMk U V _ _).trans (congrArg₂ homMk (U.dagger_leftUnitor _) (V.dagger_leftUnitor _))

/-- Componentwise right unitors are unitary. -/
theorem dagger_rightUnitor (X : LinearTensor ℂ C D) : dagger U V (ρ_ X).hom = (ρ_ X).inv :=
  (dagger_homMk U V _ _).trans (congrArg₂ homMk (U.dagger_rightUnitor _) (V.dagger_rightUnitor _))

end Canon.LinearTensor

end
