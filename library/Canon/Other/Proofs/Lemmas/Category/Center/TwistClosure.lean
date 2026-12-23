import Canon.Other.Proofs.Category.Center.Ribbon
import Canon.Other.Proofs.Category.TensorPower
import Canon.Other.Proofs.Lemmas.Category.PartialTrace

/-!
# Closed strands crossed by an object of the centre

When a strand of the object `V` crosses an object `Y` of the centre and is closed up after a
morphism `Y.1 ⟶ V`, one obtains the balancing of `Y`; closing `n` strands gives its `n`-th power.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategory C]

/-- Closing up a unit factor on the right changes nothing. -/
theorem rightPartialTrace_unit_whiskerRight {X Y : C} (f : X ⟶ Y) :
    rightPartialTrace (𝟙_ C) (f ▷ 𝟙_ C) = f := by
  have e : rightPartialTrace (𝟙_ C) (𝟙 (𝟙_ C ⊗ 𝟙_ C)) = 𝟙 (𝟙_ C) := by
    rw [← catDim_unit, ← catTrace_id, catTrace_eq_rightPartialTrace]; simp
  have hY : rightPartialTrace (𝟙_ C) (𝟙 (Y ⊗ 𝟙_ C)) = 𝟙 Y := by
    have h₁ : rightPartialTrace (𝟙_ C) (𝟙 ((Y ⊗ 𝟙_ C) ⊗ 𝟙_ C)) = 𝟙 (Y ⊗ 𝟙_ C) := by
      simpa [e] using rightPartialTrace_whiskerLeft Y (𝟙_ C) (𝟙 (𝟙_ C ⊗ 𝟙_ C))
    calc
      _ = rightPartialTrace (𝟙_ C)
          ((ρ_ Y).inv ▷ 𝟙_ C ≫ 𝟙 ((Y ⊗ 𝟙_ C) ⊗ 𝟙_ C) ≫ (ρ_ Y).hom ▷ 𝟙_ C) := by simp
      _ = 𝟙 Y := by rw [rightPartialTrace_naturality, h₁]; simp
  calc
    _ = rightPartialTrace (𝟙_ C) (f ▷ 𝟙_ C ≫ 𝟙 (Y ⊗ 𝟙_ C) ≫ 𝟙 Y ▷ 𝟙_ C) := by
      congr 1; simp
    _ = f := by rw [rightPartialTrace_naturality, hY]; simp

namespace DrinfeldCenter

/-- The pivotal evaluation at an object of the centre: balance, cross, evaluate. -/
theorem pivotalEvaluation_fst (Y : DrinfeldCenter C) :
    pivotalEvaluation Y.1 =
      (balancing Y).hom.f ▷ Y.1ᘁ ≫ (Y.2.β (Y.1)ᘁ).hom ≫ ε_ Y.1 (Y.1)ᘁ := by
  have hd := congrArg (fun t => t.f) (drinfeldMorphism_whiskerRight_comp_evaluation Y)
  change (drinfeldMorphism Y).f ▷ (Y.1)ᘁ ≫ ε_ (Y.1)ᘁ ((Y.1)ᘁ)ᘁ =
    (Y.2.β (Y.1)ᘁ).hom ≫ ε_ Y.1 (Y.1)ᘁ at hd
  have hp := congrArg (fun t => t.f) (balancing_comp_drinfeldMorphism Y)
  change (balancing Y).hom.f ≫ (drinfeldMorphism Y).f = (PivotalCategory.pivotalIso Y.1).hom at hp
  rw [pivotalEvaluation, ← hp, ← hd]
  exact comp_whiskerRight_assoc _ _ _ _

/-- Closing up the half-braiding of an object of the centre with itself gives its balancing. -/
theorem rightPartialTrace_halfBraiding (Y : DrinfeldCenter C) :
    rightPartialTrace Y.1 (Y.2.β Y.1).hom = (balancing Y).hom.f := by
  have n := (balancing Y).hom.comm Y.1
  have h2 := Y.2.naturality (η_ Y.1 (Y.1ᘁ : C))
  rw [halfBraiding_unit Y.2, Y.2.monoidal] at h2
  rw [rightPartialTrace_eq, pivotalEvaluation_fst]
  calc
    _ = 𝟙 _ ⊗≫ Y.1 ◁ η_ Y.1 (Y.1ᘁ : C) ⊗≫
        ((Y.2.β Y.1).hom ≫ Y.1 ◁ (balancing Y).hom.f) ▷ Y.1ᘁ ⊗≫
          Y.1 ◁ (Y.2.β (Y.1)ᘁ).hom ⊗≫ Y.1 ◁ ε_ Y.1 (Y.1)ᘁ ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (Y.1 ◁ η_ Y.1 (Y.1ᘁ : C) ≫ (balancing Y).hom.f ▷ (Y.1 ⊗ Y.1ᘁ)) ⊗≫
        (Y.2.β Y.1).hom ▷ Y.1ᘁ ⊗≫ Y.1 ◁ (Y.2.β (Y.1)ᘁ).hom ⊗≫
          Y.1 ◁ ε_ Y.1 (Y.1)ᘁ ⊗≫ 𝟙 _ := by rw [← n]; monoidal
    _ = (balancing Y).hom.f ⊗≫ (Y.1 ◁ η_ Y.1 (Y.1ᘁ : C) ≫
          ((α_ _ _ _).inv ≫ (Y.2.β Y.1).hom ▷ Y.1ᘁ ≫ (α_ _ _ _).hom ≫
            Y.1 ◁ (Y.2.β (Y.1)ᘁ).hom ≫ (α_ _ _ _).inv)) ⊗≫
              Y.1 ◁ ε_ Y.1 (Y.1)ᘁ ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
    _ = (balancing Y).hom.f ⊗≫
        (η_ Y.1 (Y.1ᘁ : C) ▷ Y.1 ⊗≫ Y.1 ◁ ε_ Y.1 (Y.1)ᘁ) ⊗≫ 𝟙 _ := by rw [h2]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- Closing up a strand of `V` crossed by `Y`, with `g` inserted, balances `Y` before `g`. -/
theorem rightPartialTrace_halfBraiding_comp (Y : DrinfeldCenter C) {V : C} (g : Y.1 ⟶ V) :
    rightPartialTrace V ((Y.2.β V).hom ≫ V ◁ g) = (balancing Y).hom.f ≫ g := by
  rw [rightPartialTrace_slide (Y.2.β V).hom g, Y.2.naturality,
    show (Y.2.β Y.1).hom ≫ g ▷ Y.1 = 𝟙 _ ▷ Y.1 ≫ (Y.2.β Y.1).hom ≫ g ▷ Y.1 by simp,
    rightPartialTrace_naturality, rightPartialTrace_halfBraiding, Category.id_comp]

/-- Adding a strand `V` to the strands `W` crossed by `Y` adds one balancing. -/
theorem rightPartialTrace_halfBraiding_step (Y : DrinfeldCenter C) {V : C} (g : Y.1 ⟶ V) {W : C}
    (φ : W ⊗ V ⟶ V ⊗ W) :
    rightPartialTrace (V ⊗ W) ((Y.2.β (V ⊗ W)).hom ≫ (V ⊗ W) ◁ g ≫ (α_ V W V).hom ≫ V ◁ φ) =
      (balancing Y).hom.f ≫ rightPartialTrace W ((Y.2.β W).hom ≫ W ◁ g ≫ φ) := by
  have e : (α_ Y.1 V W).hom ≫
      ((Y.2.β (V ⊗ W)).hom ≫ (V ⊗ W) ◁ g ≫ (α_ V W V).hom ≫ V ◁ φ) ≫ (α_ V V W).inv =
      (Y.2.β V).hom ▷ W ≫ ((α_ V Y.1 W).hom ≫ V ◁ ((Y.2.β W).hom ≫ W ◁ g ≫ φ) ≫
        (α_ V V W).inv) ≫ 𝟙 (V ⊗ V) ▷ W := by
    rw [Y.2.monoidal]
    simp
  rw [rightPartialTrace_tensor, e, rightPartialTrace_naturality, rightPartialTrace_whiskerLeft,
    Category.comp_id, rightPartialTrace_halfBraiding_comp]

/-- Closing up `n` strands of `V` crossed by `Y`, with `g` inserted, balances `Y` `n` times. -/
theorem rightPartialTrace_halfBraiding_tensorPow (Y : DrinfeldCenter C) {V : C} (g : Y.1 ⟶ V)
    (n : ℕ) :
    rightPartialTrace (tensorPow V n)
        ((Y.2.β (tensorPow V n)).hom ≫ tensorPow V n ◁ g ≫ (tensorPowSuccIso V n).hom) =
      ((End.of (balancing Y).hom ^ n : End Y) : Y ⟶ Y).f ≫ g := by
  induction n with
  | zero =>
    change rightPartialTrace (𝟙_ C)
      ((Y.2.β (𝟙_ C)).hom ≫ 𝟙_ C ◁ g ≫ (λ_ V).hom ≫ (ρ_ V).inv) = _
    have e : (Y.2.β (𝟙_ C)).hom ≫ 𝟙_ C ◁ g ≫ (λ_ V).hom ≫ (ρ_ V).inv = g ▷ 𝟙_ C := by
      rw [halfBraiding_unit Y.2]
      simp
    rw [e, rightPartialTrace_unit_whiskerRight, pow_zero]
    exact (Category.id_comp g).symm
  | succ n ih =>
    refine (rightPartialTrace_halfBraiding_step Y g (tensorPowSuccIso V n).hom).trans ?_
    rw [ih, pow_succ]
    exact (Category.assoc _ _ _).symm

end DrinfeldCenter

end Canon
