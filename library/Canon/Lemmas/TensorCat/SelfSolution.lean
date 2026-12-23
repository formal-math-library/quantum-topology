import Canon.Lemmas.TensorCat.SelfConjugate
import Canon.Lemmas.TensorCat.Unitary

/-!
# The laws of a standard solution for a unitary fusion category acting on itself

A unitary fusion category `C` acts on itself by its tensor product. For objects `X`, `Y` of `C`
and morphisms `R̄ : 𝟙 ⟶ X ⊗ Y`, `R : 𝟙 ⟶ Y ⊗ X`, the functor `selfConj C Y : c ↦ c ⊗ Y` with the
families `selfCup R̄` and `selfCap R` satisfies the laws of a dual of `X` with a standard solution
of the conjugate equations, as soon as `R̄` and `R` satisfy the corresponding equations in `C`.
Each lemma is one clause of
`TensorCat.IsStandardSolution C X (selfConj C Y) (selfCup Rbar) (selfCap R) d`, stated
without importing `Canon.LambdaLattice.Associated`, where that predicate is defined.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] {X Y : C}

/-- The functor `selfConj C Y`, tensoring with `Y` on the right, commutes with the dagger. -/
theorem selfConj_map_dagger (Y : C) {m m' : C} (f : m ⟶ m') :
    (selfConj C Y).map (dagger f) = dagger ((selfConj C Y).map f) := by
  change dagger f ▷ Y = dagger (f ▷ Y)
  exact (IsUnitaryFusion.dagger_whiskerRight f Y).symm

/-- The dagger of the lax linear structure of `selfConj C Y` is its oplax linear structure: both are
associators, which are unitary. -/
theorem dagger_μₗ_selfConj (Y c m : C) :
    dagger (μₗ (selfConj C Y) c m) = δₗ (selfConj C Y) c m := by
  change dagger (α_ c m Y).inv = (α_ c m Y).hom
  exact IsUnitaryFusion.dagger_associator_inv c m Y

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] in
/-- The component of `selfCup Rbar` at a tensor product `c ⊗ c'` is `c` whiskered with the component
at `c'`, followed by the lax linear structure of `selfConj C Y` and the image of an inverse
associator. -/
theorem selfCup_app_tensor (Rbar : 𝟙_ C ⟶ X ⊗ Y) (c c' : C) :
    (selfCup Rbar).app (c ⊗ c') = c ◁ (selfCup Rbar).app c' ≫
      μₗ (selfConj C Y) c (c' ⊙ₗ X) ≫ (selfConj C Y).map (αₗ c c' X).inv := by
  change (ρ_ (c ⊗ c')).inv ≫ (c ⊗ c') ◁ Rbar ≫ (α_ (c ⊗ c') X Y).inv =
    c ◁ ((ρ_ c').inv ≫ c' ◁ Rbar ≫ (α_ c' X Y).inv) ≫ (α_ c (c' ⊗ X) Y).inv ≫
      (α_ c c' X).inv ▷ Y
  monoidal

omit [Preadditive C] [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsUnitaryFusion C] in
/-- The component of `selfCap R` at `c ⊗ m` is `c` acting on the component at `m`, followed by an
inverse associator and the lax linear structure of `selfConj C Y` acting on `X`. -/
theorem selfCap_app_action (R : 𝟙_ C ⟶ Y ⊗ X) (c m : C) :
    (selfCap R).app (c ⊙ₗ m) = c ⊴ₗ (selfCap R).app m ≫
      (αₗ c ((selfConj C Y).obj m) X).inv ≫ μₗ (selfConj C Y) c m ⊵ₗ X := by
  change (ρ_ (c ⊗ m)).inv ≫ (c ⊗ m) ◁ R ≫ (α_ (c ⊗ m) Y X).inv =
    c ◁ ((ρ_ m).inv ≫ m ◁ R ≫ (α_ m Y X).inv) ≫ (α_ c (m ⊗ Y) X).inv ≫
      (α_ c m Y).inv ▷ X
  monoidal

/-- The dagger of the morphism `c ⟶ (c ⊗ X) ⊗ Y` made from `g : 𝟙 ⟶ X ⊗ Y` (the components of
`selfCup g` and of `selfCap g`): the associator, then `c ⊗ g†`, then the right unitor. -/
theorem dagger_rightUnitor_inv_whiskerLeft_associator_inv (g : 𝟙_ C ⟶ X ⊗ Y) (c : C) :
    dagger ((ρ_ c).inv ≫ c ◁ g ≫ (α_ c X Y).inv) =
      (α_ c X Y).hom ≫ c ◁ dagger g ≫ (ρ_ c).hom := by
  rw [dagger_comp, dagger_comp, IsUnitaryFusion.dagger_associator_inv,
    IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_rightUnitor_inv, Category.assoc]

/-- If `(R̄† ⊗ X) ∘ (X ⊗ R)` is the identity of `X`, up to the unitors and the associator, then the
component of `selfCap R` at `c ⊗ X`, followed by the dagger of the component of `selfCup Rbar` at
`c` acting on `X`, is the identity of `c ⊗ X`. -/
theorem selfCap_comp_dagger_selfCup (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X)
    (h : (ρ_ X).inv ≫ X ◁ R ≫ (α_ X Y X).inv ≫ dagger Rbar ▷ X ≫ (λ_ X).hom = 𝟙 X) (c : C) :
    (selfCap R).app (c ⊙ₗ X) ≫ dagger ((selfCup Rbar).app c) ⊵ₗ X = 𝟙 (c ⊙ₗ X) := by
  change ((ρ_ (c ⊗ X)).inv ≫ (c ⊗ X) ◁ R ≫ (α_ (c ⊗ X) Y X).inv) ≫
    dagger ((ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv) ▷ X = 𝟙 (c ⊗ X)
  rw [dagger_rightUnitor_inv_whiskerLeft_associator_inv]
  have key : ((ρ_ (c ⊗ X)).inv ≫ (c ⊗ X) ◁ R ≫ (α_ (c ⊗ X) Y X).inv) ≫
      ((α_ c X Y).hom ≫ c ◁ dagger Rbar ≫ (ρ_ c).hom) ▷ X =
      c ◁ ((ρ_ X).inv ≫ X ◁ R ≫ (α_ X Y X).inv ≫ dagger Rbar ▷ X ≫ (λ_ X).hom) := by
    monoidal
  rw [key, h, whiskerLeft_id]

/-- If `(R† ⊗ Y) ∘ (Y ⊗ R̄)` is the identity of `Y`, up to the unitors and the associator, then the
component of `selfCup Rbar` at `m ⊗ Y`, followed by the image under `selfConj C Y` of the dagger of
the component of `selfCap R` at `m`, is the identity of `m ⊗ Y`. -/
theorem selfCup_comp_dagger_selfCap (Rbar : 𝟙_ C ⟶ X ⊗ Y) (R : 𝟙_ C ⟶ Y ⊗ X)
    (h : (ρ_ Y).inv ≫ Y ◁ Rbar ≫ (α_ Y X Y).inv ≫ dagger R ▷ Y ≫ (λ_ Y).hom = 𝟙 Y) (m : C) :
    (selfCup Rbar).app ((selfConj C Y).obj m) ≫ (selfConj C Y).map (dagger ((selfCap R).app m)) =
      𝟙 ((selfConj C Y).obj m) := by
  change ((ρ_ (m ⊗ Y)).inv ≫ (m ⊗ Y) ◁ Rbar ≫ (α_ (m ⊗ Y) X Y).inv) ≫
    dagger ((ρ_ m).inv ≫ m ◁ R ≫ (α_ m Y X).inv) ▷ Y = 𝟙 (m ⊗ Y)
  rw [dagger_rightUnitor_inv_whiskerLeft_associator_inv]
  have key : ((ρ_ (m ⊗ Y)).inv ≫ (m ⊗ Y) ◁ Rbar ≫ (α_ (m ⊗ Y) X Y).inv) ≫
      ((α_ m Y X).hom ≫ m ◁ dagger R ≫ (ρ_ m).hom) ▷ Y =
      m ◁ ((ρ_ Y).inv ≫ Y ◁ Rbar ≫ (α_ Y X Y).inv ≫ dagger R ▷ Y ≫ (λ_ Y).hom) := by
    monoidal
  rw [key, h, whiskerLeft_id]

omit [DaggerCategory C] [IsUnitaryFusion C] in
/-- Whiskering a scalar multiple of the identity of the unit object, between the inverse of the
right unitor and the right unitor, gives the same multiple of the identity. -/
theorem rightUnitor_inv_whiskerLeft_smul_rightUnitor_hom (t : ℂ) (c : C) :
    (ρ_ c).inv ≫ c ◁ (t • 𝟙 (𝟙_ C)) ≫ (ρ_ c).hom = t • 𝟙 c := by
  have hP : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB ℂ
  have hL : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  rw [MonoidalLinear.whiskerLeft_smul, whiskerLeft_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]

/-- If `R̄† ∘ R̄` is `t` times the identity of the unit, every component of `selfCup Rbar` followed
by its dagger is `t` times the identity. -/
theorem selfCup_comp_dagger (Rbar : 𝟙_ C ⟶ X ⊗ Y) (t : ℂ)
    (h : Rbar ≫ dagger Rbar = t • 𝟙 (𝟙_ C)) (c : C) :
    (selfCup Rbar).app c ≫ dagger ((selfCup Rbar).app c) = t • 𝟙 c := by
  change ((ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv) ≫
    dagger ((ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv) = t • 𝟙 c
  rw [dagger_rightUnitor_inv_whiskerLeft_associator_inv]
  have key : ((ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv) ≫
      (α_ c X Y).hom ≫ c ◁ dagger Rbar ≫ (ρ_ c).hom =
      (ρ_ c).inv ≫ c ◁ (Rbar ≫ dagger Rbar) ≫ (ρ_ c).hom := by
    simp
  rw [key, h, rightUnitor_inv_whiskerLeft_smul_rightUnitor_hom]

/-- If `R̄† ∘ (f ⊗ Y) ∘ R̄` is `t` times the identity of the unit, then the component at `c` of
`selfCup Rbar`, the image under `selfConj C Y` of `c ⊗ f` and the dagger of the component compose to
`t` times the identity of `c`. -/
theorem selfCup_comp_map_comp_dagger (Rbar : 𝟙_ C ⟶ X ⊗ Y) (f : X ⟶ X) (t : ℂ)
    (h : Rbar ≫ f ▷ Y ≫ dagger Rbar = t • 𝟙 (𝟙_ C)) (c : C) :
    (selfCup Rbar).app c ≫ (selfConj C Y).map (c ⊴ₗ f) ≫ dagger ((selfCup Rbar).app c) =
      t • 𝟙 c := by
  change ((ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv) ≫ (c ◁ f) ▷ Y ≫
    dagger ((ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv) = t • 𝟙 c
  rw [dagger_rightUnitor_inv_whiskerLeft_associator_inv]
  have key : ((ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv) ≫ (c ◁ f) ▷ Y ≫
      (α_ c X Y).hom ≫ c ◁ dagger Rbar ≫ (ρ_ c).hom =
      (ρ_ c).inv ≫ c ◁ (Rbar ≫ f ▷ Y ≫ dagger Rbar) ≫ (ρ_ c).hom := by
    simp
  rw [key, h, rightUnitor_inv_whiskerLeft_smul_rightUnitor_hom]

/-- If `R† ∘ (Y ⊗ f) ∘ R` is `t` times the identity of the unit, then the component of `selfCap R`
at `m`, the action of `f` on `m ⊗ Y` and the dagger of the component compose to `t` times the
identity of `m`. -/
theorem selfCap_comp_action_comp_dagger (R : 𝟙_ C ⟶ Y ⊗ X) (f : X ⟶ X) (t : ℂ)
    (h : R ≫ Y ◁ f ≫ dagger R = t • 𝟙 (𝟙_ C)) (m : C) :
    (selfCap R).app m ≫ (selfConj C Y).obj m ⊴ₗ f ≫ dagger ((selfCap R).app m) = t • 𝟙 m := by
  change ((ρ_ m).inv ≫ m ◁ R ≫ (α_ m Y X).inv) ≫ (m ⊗ Y) ◁ f ≫
    dagger ((ρ_ m).inv ≫ m ◁ R ≫ (α_ m Y X).inv) = t • 𝟙 m
  rw [dagger_rightUnitor_inv_whiskerLeft_associator_inv]
  have key : ((ρ_ m).inv ≫ m ◁ R ≫ (α_ m Y X).inv) ≫ (m ⊗ Y) ◁ f ≫
      (α_ m Y X).hom ≫ m ◁ dagger R ≫ (ρ_ m).hom =
      (ρ_ m).inv ≫ m ◁ (R ≫ Y ◁ f ≫ dagger R) ≫ (ρ_ m).hom := by
    simp
  rw [key, h, rightUnitor_inv_whiskerLeft_smul_rightUnitor_hom]

/-- The dagger of `selfCup Rbar` followed by `selfCup Rbar`, for the counter-proofs: it is
`c ⊗ (R̄† ≫ R̄)` up to the associator. -/
theorem dagger_selfCup_comp (Rbar : 𝟙_ C ⟶ X ⊗ Y) (c : C) :
    dagger ((selfCup Rbar).app c) ≫ (selfCup Rbar).app c =
      (α_ c X Y).hom ≫ c ◁ (dagger Rbar ≫ Rbar) ≫ (α_ c X Y).inv := by
  change dagger ((ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv) ≫
    (ρ_ c).inv ≫ c ◁ Rbar ≫ (α_ c X Y).inv = _
  rw [dagger_rightUnitor_inv_whiskerLeft_associator_inv]
  simp

end TensorCat
