/-
The hexagons of a braided crossed category with a twisted associativity constraint.
-/
import Canon.TensorCat.Picard.LiftedExtension

/-!
# The hexagons after a twist of the associativity constraint

Multiply the associativity constraint of a braided `G`-crossed category at degrees `g`, `h`, `l`
by `ω g h l`, keep the braiding, multiply the tensor structures of the translations by
`translationTensorScalar ω` and divide their composition isomorphisms by `translationCompScalar ω`.
Both hexagons then still commute.

* `TensorCat.BraidedGCrossed.hexagon_forward_twisted`: the first hexagon.
* `TensorCat.BraidedGCrossed.hexagon_reverse_twisted`: the second hexagon.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat.BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (S : BraidedGCrossed k G C) (ω : G → G → G → kˣ)

/-- The first hexagon commutes after the twist. -/
theorem hexagon_forward_twisted {g h l : G} {X Y Z : C} (hX : S.grading.component g X) :
    ((ω g h l : k) • (α_ X Y Z).hom) ≫ (S.braiding g X hX (Y ⊗ Z)).hom ≫
        ((((translationTensorScalar ω g h l)⁻¹ : kˣ) : k) • δ (S.action.F g) Y Z ▷ X) ≫
          ((ω (g * h * g⁻¹) (g * l * g⁻¹) g : k) •
            (α_ ((S.action.F g).obj Y) ((S.action.F g).obj Z) X).hom) =
      (S.braiding g X hX Y).hom ▷ Z ≫
        ((ω (g * h * g⁻¹) g l : k) • (α_ ((S.action.F g).obj Y) X Z).hom) ≫
          (S.action.F g).obj Y ◁ (S.braiding g X hX Z).hom := by
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [S.hexagon_forward g X hX Y Z]
  congr 1
  simp only [translationTensorScalar, ← Units.val_mul, mul_inv_rev, inv_inv]
  refine congrArg Units.val (Additive.ofMul.injective ?_)
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- The second hexagon commutes after the twist. -/
theorem hexagon_reverse_twisted {g h l : G} {X Y Z : C} (hX : S.grading.component g X)
    (hY : S.grading.component h Y) :
    ((((ω g h l)⁻¹ : kˣ) : k) • (α_ X Y Z).inv) ≫
        (S.braiding (g * h) (X ⊗ Y) (S.grading.tensor_mem hX hY) Z).hom ≫
        ((translationCompScalar ω g h l : k) • (S.action.γ g h).inv.app Z) ▷ (X ⊗ Y) ≫
        ((((ω (g * (h * l * h⁻¹) * g⁻¹) g h)⁻¹ : kˣ) : k) •
          (α_ ((S.action.F g).obj ((S.action.F h).obj Z)) X Y).inv) =
      X ◁ (S.braiding h Y hY Z).hom ≫
        ((((ω g (h * l * h⁻¹) h)⁻¹ : kˣ) : k) • (α_ X ((S.action.F h).obj Z) Y).inv) ≫
        (S.braiding g X hX ((S.action.F h).obj Z)).hom ▷ Y := by
  simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, smul_smul]
  rw [S.hexagon_reverse g h X Y hX hY Z]
  congr 1
  simp only [translationCompScalar, ← Units.val_mul]
  refine congrArg Units.val (Additive.ofMul.injective ?_)
  simp only [ofMul_mul, ofMul_inv]
  abel

end TensorCat.BraidedGCrossed

end
