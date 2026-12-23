/-
The pairing of multiplicity spaces and the 6j-symbol as nested caps.
-/
import Canon.Lemmas.TensorCat.RibbonDual
import Canon.Lemmas.TensorCat.Shadow.Caps
import Canon.TensorCat.Shadow.TetrahedralSymbol

/-!
# Legs as caps

The cap of two opposite legs passes the twist along and is the turned cap of the opposite pair.
The pairing of two germs is the pairing against three nested caps.  The 6j-symbol is the pairing
against four nested caps of the vectors that two pairs of nodes make on four legs, the cut of the
planar tetrahedral graph.

## Main definitions

* `TensorCat.Shadow.tripleCap`, `TensorCat.Shadow.quadCap`: three and four nested caps.
* `TensorCat.Shadow.mergeEdge`: two vectors joined along the last leg of the first and the first
  of the second.
* `TensorCat.Shadow.mergeInner`: two vectors joined along the middle leg of the first.

## Main results

* `TensorCat.Shadow.multiplicityPairing_eq_pairVectors`,
  `TensorCat.Shadow.normalisedSixJ_eq_pairVectors`.
-/

noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat.Shadow

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Three nested caps, the last one innermost. -/
def tripleCap {X X' Y Y' Z Z' : C} (cX : X ⊗ X' ⟶ 𝟙_ C) (cY : Y ⊗ Y' ⟶ 𝟙_ C)
    (cZ : Z ⊗ Z' ⟶ 𝟙_ C) : (X ⊗ (Y ⊗ Z)) ⊗ (Z' ⊗ (Y' ⊗ X')) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ nestCap cX (nestCap cY cZ)

/-- Four nested caps, the last one innermost. -/
def quadCap {X X' Y Y' Z Z' U U' : C} (cX : X ⊗ X' ⟶ 𝟙_ C) (cY : Y ⊗ Y' ⟶ 𝟙_ C)
    (cZ : Z ⊗ Z' ⟶ 𝟙_ C) (cU : U ⊗ U' ⟶ 𝟙_ C) :
    (X ⊗ (Y ⊗ (Z ⊗ U))) ⊗ (U' ⊗ (Z' ⊗ (Y' ⊗ X'))) ⟶ 𝟙_ C :=
  𝟙 _ ⊗≫ nestCap cX (nestCap cY (nestCap cZ cU))

/-- Two vectors joined by a cap of the last leg of the first and the first of the second. -/
def mergeEdge {A B M M' P Q : C} (c : M ⊗ M' ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ A ⊗ (B ⊗ M))
    (g : 𝟙_ C ⟶ M' ⊗ (P ⊗ Q)) : 𝟙_ C ⟶ A ⊗ (B ⊗ (P ⊗ Q)) :=
  (λ_ (𝟙_ C)).inv ≫ (f ⊗ₘ g) ⊗≫ A ◁ B ◁ c ▷ (P ⊗ Q) ⊗≫ 𝟙 (A ⊗ (B ⊗ (P ⊗ Q)))

/-- Two vectors joined by a cap of the middle leg of the first and the first of the second. -/
def mergeInner {A B M M' P Q : C} (c : M ⊗ M' ⟶ 𝟙_ C) (f : 𝟙_ C ⟶ A ⊗ (M ⊗ B))
    (g : 𝟙_ C ⟶ M' ⊗ (P ⊗ Q)) : 𝟙_ C ⟶ A ⊗ (P ⊗ (Q ⊗ B)) :=
  f ≫ A ◁ ((𝟙 M ⊗≫ M ◁ g ⊗≫ c ▷ (P ⊗ Q) ⊗≫ 𝟙 (P ⊗ Q)) ▷ B) ⊗≫ 𝟙 (A ⊗ (P ⊗ (Q ⊗ B)))

/-- Bending a leg of a vector commutes with what follows on the other legs. -/
theorem bend_comp {X X' W W' : C} (c : X ⊗ X' ⟶ 𝟙_ C) (g : 𝟙_ C ⟶ X' ⊗ W) (u : W ⟶ W') :
    ((ρ_ X).inv ≫ X ◁ g ≫ (α_ _ _ _).inv ≫ c ▷ W ≫ (λ_ W).hom) ≫ u =
      (ρ_ X).inv ≫ X ◁ (g ≫ X' ◁ u) ≫ (α_ _ _ _).inv ≫ c ▷ W' ≫ (λ_ W').hom := by
  calc
    _ = (ρ_ X).inv ≫ X ◁ g ≫ (α_ _ _ _).inv ≫ (c ▷ W ≫ 𝟙_ C ◁ u) ≫ (λ_ W').hom := by monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {ι : Type*} (V : ι → C)

/-- The cap of two opposite legs passes the twist along. -/
theorem isBalancedCap_legPairing (hθ : IsRibbon θ) (x : ι × Bool) :
    IsBalancedCap θ (legPairing θ V x) := by
  obtain ⟨i, _ | _⟩ := x
  · exact IsRibbon.whiskerRight_app_comp_evaluation hθ (V i) ((V i)ᘁ : C)
  · have h := IsRibbon.whiskerRight_app_comp_evaluation hθ (V i) ((V i)ᘁ : C)
    show θ.hom.app (V i) ▷ ((V i)ᘁ : C) ≫ θ.hom.app (V i) ▷ ((V i)ᘁ : C) ≫
        (β_ (V i) ((V i)ᘁ : C)).hom ≫ ε_ (V i) ((V i)ᘁ : C) =
      V i ◁ θ.hom.app ((V i)ᘁ : C) ≫ θ.hom.app (V i) ▷ ((V i)ᘁ : C) ≫
        (β_ (V i) ((V i)ᘁ : C)).hom ≫ ε_ (V i) ((V i)ᘁ : C)
    dsimp only [Functor.id_obj] at h ⊢
    conv_rhs => rw [whisker_exchange_assoc, BraidedCategory.braiding_naturality_right_assoc, h,
      ← BraidedCategory.braiding_naturality_left_assoc]

omit ι in
/-- The cap of a forward leg is the evaluation turned. -/
theorem turnCap_legPairing_false {ι : Type*} (V : ι → C) (i : ι) :
    turnCap θ (legPairing θ V (i, false)) = legPairing θ V (i, true) :=
  rfl

/-- The evaluation is the cap of a forward leg turned. -/
theorem turnCap_legPairing_true (hθ : IsTwist θ) (i : ι) :
    turnCap θ (legPairing θ V (i, true)) = legPairing θ V (i, false) :=
  turnCap_turnCap hθ (legPairing θ V (i, false))

variable (k : Type w) [Field k] [Preadditive C] [Linear k C]

/-- The pairing of opposite germs is the pairing against three nested caps. -/
theorem multiplicityPairing_eq_pairVectors (θ : 𝟭 C ≅ 𝟭 C) {x y z : ι × Bool}
    (f : multiplicitySpace V x y z)
    (g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)) :
    multiplicityPairing k θ V f g =
      endScalar k (pairVectors
        (tripleCap (legPairing θ V x) (legPairing θ V y) (legPairing θ V z)) f g) := by
  refine congrArg (endScalar k) ?_
  simp only [pairVectors, tripleCap, nestCap, bendLeg, capLeg, tensorHom_def]
  monoidal

/-- The 6j-symbol is the pairing, against four nested caps, of the two merged pairs of nodes. -/
theorem normalisedSixJ_eq_pairVectors (θ : 𝟭 C ≅ 𝟭 C) {a b c d e f : ι × Bool}
    (f₀ : multiplicitySpace V a b c) (f₁ : multiplicitySpace V (negLeg c) d e)
    (f₂ : multiplicitySpace V (negLeg e) f (negLeg a))
    (f₃ : multiplicitySpace V (negLeg f) (negLeg d) (negLeg b)) :
    normalisedSixJ k θ V f₀ f₁ f₂ f₃ =
      endScalar k (pairVectors
        (quadCap (legPairing θ V a) (legPairing θ V b) (legPairing θ V d) (legPairing θ V e))
        (mergeEdge (legPairing θ V c) f₀ f₁) (mergeInner (legPairing θ V f) f₂ f₃)) := by
  refine congrArg (endScalar k) ?_
  simp only [bendLeg]
  have key : ∀ {P Q R S : C} (A B D : C) (p : P ⟶ Q) (q : Q ⟶ R) (t : A ⊗ (B ⊗ (D ⊗ R)) ⟶ S),
      A ◁ B ◁ D ◁ p ≫ A ◁ B ◁ D ◁ q ≫ t = A ◁ B ◁ D ◁ (p ≫ q) ≫ t := by simp
  rw [key, bend_comp]
  simp only [pairVectors, quadCap, nestCap, mergeEdge, mergeInner, capLeg, tensorHom_def]
  monoidal

end TensorCat.Shadow
