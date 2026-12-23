/-
The 6j-symbol cut on four legs, and transpositions as turns and half twists.
-/
import Canon.Lemmas.TensorCat.Shadow.Perfect
import Canon.Lemmas.TensorCat.Shadow.Transpositions

/-!
# The contraction of two letters H

The tetrahedral graph is cut on four legs into two pairs of nodes, each joined along one leg: with
dual families on the four legs the 6j-symbol is the sum of the products of their values.  In the
second pair the germ with the inner leg is turned.  Every permutation of three legs by the
normalised transpositions is a turn, or the half twist of one times the three roots.

## Main results

* `TensorCat.Shadow.mergeInner_eq_turn`, `TensorCat.Shadow.pairVectors_quadCap_turn`.
* `TensorCat.Shadow.normalisedSixJ_eq_sum`: the cut of the tetrahedral graph.
* `TensorCat.Shadow.swapFirst_swapLast`, `TensorCat.Shadow.swapFirst_eq_halfTwist`,
  `TensorCat.Shadow.swapLast_eq_halfTwist`.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorNetwork

universe w v u

namespace TensorCat.Shadow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- Turning commutes with a morphism on the factors that stay. -/
theorem turn_comp {X W W' : C} (f : 𝟙_ C ⟶ X ⊗ W) (u : W ⟶ W') :
    turn θ (f ≫ X ◁ u) = turn θ f ≫ u ▷ X := by
  simp only [turn, Category.assoc]
  congr 1
  dsimp only [Functor.id_obj]
  rw [whisker_exchange_assoc, BraidedCategory.braiding_naturality_right]

/-- Two vectors joined along the middle leg of the first are, turned, the two joined along the
last leg of the first turned. -/
theorem mergeInner_eq_turn (hθ : IsTwist θ) {A B M M' P Q : C} (c : M ⊗ M' ⟶ 𝟙_ C)
    (f : 𝟙_ C ⟶ A ⊗ (M ⊗ B)) (g : 𝟙_ C ⟶ M' ⊗ (P ⊗ Q)) :
    mergeInner c f g = turn θ (mergeEdge c (turn θ (f ≫ (α_ A M B).inv)) g) ⊗≫ 𝟙 _ := by
  let u : A ⊗ M ⟶ A ⊗ (P ⊗ Q) := A ◁ (𝟙 M ⊗≫ M ◁ g ⊗≫ c ▷ (P ⊗ Q) ⊗≫ 𝟙 (P ⊗ Q))
  have h : ∀ h : 𝟙_ C ⟶ B ⊗ (A ⊗ M), mergeEdge c h g = h ≫ B ◁ u := by
    intro h
    simp only [mergeEdge, u, tensorHom_def]
    monoidal
  rw [h, turn_comp, turn_turn hθ]
  simp only [mergeInner, u]
  monoidal

/-- Turning is adjoint to turning for four nested caps. -/
theorem pairVectors_quadCap_turn {X X' Y Y' Z Z' U U' : C} {cX : X ⊗ X' ⟶ 𝟙_ C}
    (hX : IsBalancedCap θ cX) (cY : Y ⊗ Y' ⟶ 𝟙_ C) (cZ : Z ⊗ Z' ⟶ 𝟙_ C) (cU : U ⊗ U' ⟶ 𝟙_ C)
    (f : 𝟙_ C ⟶ X ⊗ (Y ⊗ (Z ⊗ U))) (h : 𝟙_ C ⟶ X' ⊗ (U' ⊗ (Z' ⊗ Y'))) :
    pairVectors (quadCap cX cY cZ cU) f (turn θ h ⊗≫ 𝟙 (U' ⊗ (Z' ⊗ (Y' ⊗ X')))) =
      pairVectors (quadCap cY cZ cU cX) (turn θ f ⊗≫ 𝟙 (Y ⊗ (Z ⊗ (U ⊗ X)))) h := by
  have e := pairVectors_turn hX (nestCap cY (nestCap cZ cU)) f
    (h ≫ X' ◁ (α_ U' Z' Y').inv)
  rw [turn_comp] at e
  refine Eq.trans ?_ (e.trans ?_)
  · simp only [pairVectors, quadCap, nestCap, tensorHom_def]
    monoidal
  · simp only [pairVectors, quadCap, nestCap, tensorHom_def]
    monoidal

variable [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {ι : Type*} {V : ι → C} {r : ι → k}

/-- The other product of the two transpositions turns two legs together. -/
theorem swapFirst_swapLast (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
    (hr : ∀ i, r i ≠ 0) {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    swapFirst k V r (swapLast k V r f) =
      turn θ (f ≫ (α_ (legObj V x) (legObj V y) (legObj V z)).inv) := by
  have e : swapLast k V r (swapFirst k V r
      (turn θ (f ≫ (α_ (legObj V x) (legObj V y) (legObj V z)).inv) :
        multiplicitySpace V z x y)) = f := by
    rw [swapLast_swapFirst hθ h hr, turn_turn hθ.1, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  conv_lhs => rw [← e]
  rw [swapLast_swapLast hθ h hr, swapFirst_swapFirst hθ h hr]

/-- The transposition of the first two legs is the half twist of a turn. -/
theorem swapFirst_eq_halfTwist (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
    (hr : ∀ i, r i ≠ 0) {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    swapFirst k V r f = (r x.1 * r y.1 * r z.1) •
      halfTwist (turn θ (f ≫ (α_ (legObj V x) (legObj V y) (legObj V z)).inv)) := by
  have e := swapFirst_swapLast_swapFirst hr (swapFirst k V r (swapLast k V r f))
  rw [swapFirst_swapFirst hθ h hr, swapLast_swapLast hθ h hr, swapFirst_swapLast hθ h hr] at e
  rw [e, show r z.1 * r x.1 * r y.1 = r x.1 * r y.1 * r z.1 by ring]

/-- The transposition of the last two legs is the half twist of a turn. -/
theorem swapLast_eq_halfTwist (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i))
    (hr : ∀ i, r i ≠ 0) {x y z : ι × Bool} (f : multiplicitySpace V x y z) :
    swapLast k V r f = (r x.1 * r y.1 * r z.1) •
      halfTwist (turn θ f ≫ (α_ (legObj V y) (legObj V z) (legObj V x)).hom) := by
  have e := swapFirst_swapLast_swapFirst hr (swapLast k V r (swapFirst k V r f))
  rw [swap_braid hr, swapLast_swapLast hθ h hr, swapFirst_swapFirst hθ h hr,
    swapLast_swapFirst hθ h hr] at e
  rw [e, show r y.1 * r z.1 * r x.1 = r x.1 * r y.1 * r z.1 by ring]

/-- **The tetrahedral graph cut on four legs**: dual families on the legs `a, b, d, e` expand the
6j-symbol into the products of the values of two letters H. -/
theorem normalisedSixJ_eq_sum [IsFusion k C] (hθ : IsRibbon θ)
    (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
    {a b c d e f : ι × Bool}
    {κ : Type*} [Fintype κ]
    {u : κ → (𝟙_ C ⟶ legObj V a ⊗ (legObj V b ⊗ (legObj V d ⊗ legObj V e)))}
    {u' : κ → (𝟙_ C ⟶ legObj V (negLeg e) ⊗ (legObj V (negLeg d) ⊗
      (legObj V (negLeg b) ⊗ legObj V (negLeg a))))}
    (hu : IsDualPair (pairForm k (quadCap (legPairing θ V a) (legPairing θ V b) (legPairing θ V d)
      (legPairing θ V e))) u u')
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k θ V f₀ f₁ f₂ f₃ =
      ∑ i, pairForm k (quadCap (legPairing θ V a) (legPairing θ V b) (legPairing θ V d)
          (legPairing θ V e)) (mergeEdge (legPairing θ V c) f₀ f₁) (u' i) *
        pairForm k (quadCap (legPairing θ V b) (legPairing θ V d) (legPairing θ V e)
          (legPairing θ V a)) (turn θ (u i) ⊗≫ 𝟙 _)
          (mergeEdge (legPairing θ V f) (swapFirst k V r (swapLast k V r f₂)) f₃) := by
  rw [normalisedSixJ_eq_pairVectors, ← pairForm_apply, sum_pairForm_mul_pairForm k hu]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [mergeInner_eq_turn hθ.1, ← swapFirst_swapLast hθ h hr, pairForm_apply, pairForm_apply]
  exact congrArg (endScalar k)
    (pairVectors_quadCap_turn (isBalancedCap_legPairing V hθ a) _ _ _ _ _)

end TensorCat.Shadow
