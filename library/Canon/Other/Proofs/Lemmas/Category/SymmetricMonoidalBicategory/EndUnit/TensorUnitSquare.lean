import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorFunctor

/-!
# A composite of endomorphisms of the unit as their tensor product

Along the unitor of `1 ⊗ 1` the composite of two endomorphisms of the unit is their tensor product,
naturally in both.

## Main definitions

* `SymmetricMonoidalBicategory.tensorUnitSquare`.

## Main results

* `SymmetricMonoidalBicategory.isNatural_tensorUnitSquare`.
-/

namespace Canon.SymmetricMonoidalBicategory

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData BicatSquare

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]

/-- The composite of two endomorphisms of the unit lies over their tensor product. -/
abbrev tensorUnitSquare (u v : (unit : B) ⟶ unit) :
    BicatSquare (rightUnitor (unit : B)).hom (rightUnitor (unit : B)).hom (u ≫ v)
      (tensorHom u v) :=
  BicatSquare.changeSides (Iso.refl (u ≫ v))
    (tensorComp u (𝟙 unit) (𝟙 unit) v ≪≫ tensorIso (ρ_ u) (λ_ v))
    (BicatSquare.comp (rightUnitorNat u) (unitSquareSnd v))

/-- The squares are natural in both endomorphisms. -/
theorem isNatural_tensorUnitSquare {u u' v v' : (unit : B) ⟶ unit} (η : u ⟶ u') (θ : v ⟶ v') :
    IsNatural (tensorUnitSquare u v) (tensorUnitSquare u' v') (η ▷ v ≫ u' ◁ θ)
      (tensorHom₂ η θ) := by
  refine ((isNatural_rightUnitorNat η).comp (isNatural_unitSquareSnd θ)).changeSides
    (by simp) ?_
  simp only [Iso.trans_hom, Category.assoc]
  rw [reassoc_of% (HomFunctor.tensorComp_natural η (𝟙 (𝟙 unit)) (𝟙 (𝟙 unit)) θ)]
  congr 1
  change tensorHom₂ (ρ_ u).hom (λ_ v).hom ≫ tensorHom₂ η θ =
    _ ≫ tensorHom₂ (ρ_ u').hom (λ_ v').hom
  rw [← HomFunctor.tensorHom₂_comp, ← HomFunctor.tensorHom₂_comp]
  simp

end Canon.SymmetricMonoidalBicategory
