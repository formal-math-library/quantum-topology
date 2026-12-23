/-
A branch of a plane tree read across the edge wound once more around it.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorCross
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.Winding
import Canon.Lemmas.StringNet.EdgeMoveFlip

/-!
# The twist on the values of plane trees

The edges `P` and `Q` around the same branch cut a plane tree into a 2-cell with the sides `P`,
the branch, `Q'` and one with the sides `P'`, the rest of the tree, `Q`.  Merged along `Q` and
merged along `P` they are the two trees with the edge `P`, respectively `Q`, around the branch.
The second value is the first followed by the inverse twist of the branch.

## Main results

* `crossPair_wound`: the two values.
* `turnEquiv_comp_halfBraiding`: a strand carried once around is the inverse twist.
-/

universe v u

noncomputable section

open CategoryTheory MonoidalCategory TensorCat StringNet
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C]

/-- **The branch across the wound edge.** The vertex `φ` on the legs `P b Q'` and the vertex `δ`
on the legs `P' R Q`, merged along either edge and carried across the branch: the second value is
the first with the strand of the branch carried once around. -/
theorem crossPair_wound (b : Center C) {P P' Q Q' R : C} (eP : P ⊗ P' ⟶ 𝟙_ C)
    (eQ : Q ⊗ Q' ⟶ 𝟙_ C) (φ : 𝟙_ C ⟶ P ⊗ (b.1 ⊗ Q')) (δ : 𝟙_ C ⟶ P' ⊗ (R ⊗ Q)) :
    turnEquiv ((b.1 ⊗ Q') ⊗ R) Q
          (δ ≫ contractLeg (bentPairing eP) φ ▷ (R ⊗ Q) ≫ (α_ _ R Q).inv) ≫
        Q ◁ (α_ b.1 Q' R).hom ≫ crossPair b eQ R =
      turnEquiv R b.1
        ((turnEquiv (P' ⊗ R) Q (δ ≫ (α_ P' R Q).inv) ≫
            contractLeg eQ (turnEquiv (P ⊗ b.1) Q' (φ ≫ (α_ P b.1 Q').inv)) ▷ (P' ⊗ R) ≫
            (α_ P b.1 (P' ⊗ R)).hom ≫ crossPair b eP R) ≫ (b.2.β R).hom) := by
  set n := contractLeg eP δ
  set θ₁ := contractLeg (bentPairing eQ) (turnEquiv (P' ⊗ R) Q (δ ≫ (α_ P' R Q).inv))
  have hc : n ▷ Q' ≫ (α_ R Q Q').hom ≫ R ◁ eQ ≫ (ρ_ R).hom =
      P ◁ θ₁ ≫ (α_ P P' R).inv ≫ eP ▷ R ≫ (λ_ R).hom := by
    have h := contractLeg_triangle eQ eP (turnEquiv (P' ⊗ R) Q (δ ≫ (α_ P' R Q).inv))
    rwa [turnEquiv_turnEquiv, Category.assoc, Iso.inv_hom_id, Category.comp_id] at h
  let c : Q ⊗ (b.1 ⊗ Q') ⟶ b.1 :=
    (α_ Q b.1 Q').inv ≫ (b.2.β Q).inv ▷ Q' ≫ (α_ b.1 Q Q').hom ≫ b.1 ◁ eQ ≫ (ρ_ b.1).hom
  have hn : δ ≫ contractLeg (bentPairing eP) φ ▷ (R ⊗ Q) =
      turnEquiv (R ⊗ Q) (b.1 ⊗ Q') (φ ≫ n ▷ (b.1 ⊗ Q')) :=
    (turnEquiv_contractLeg eP δ φ).symm
  have hm : turnEquiv (P' ⊗ R) Q (δ ≫ (α_ P' R Q).inv) ≫
      contractLeg eQ (turnEquiv (P ⊗ b.1) Q' (φ ≫ (α_ P b.1 Q').inv)) ▷ (P' ⊗ R) =
      (φ ≫ (α_ P b.1 Q').inv) ≫ (P ⊗ b.1) ◁ θ₁ := by
    apply (turnEquiv (P ⊗ b.1) (P' ⊗ R)).injective
    rw [turnEquiv_contractLeg]
    conv_rhs => rw [← id_tensorHom, turnEquiv_comp_tensorHom, tensorHom_id]
  have h₂ : φ ≫ P ◁ b.1 ◁ θ₁ ≫ crossPair b eP R =
      ((φ ≫ n ▷ (b.1 ⊗ Q') ≫ (α_ R Q (b.1 ⊗ Q')).hom) ≫ (𝟙 R ⊗ₘ c)) ≫ (b.2.β R).inv := by
    calc
      _ = φ ⊗≫ ((P ⊗ b.1) ◁ θ₁ ≫ (b.2.β P).inv ▷ (P' ⊗ R)) ⊗≫
            b.1 ◁ eP ▷ R ⊗≫ 𝟙 _ := by
        dsimp only [crossPair]; monoidal
      _ = φ ⊗≫ (b.2.β P).inv ▷ Q' ⊗≫
            b.1 ◁ (P ◁ θ₁ ≫ (α_ P P' R).inv ≫ eP ▷ R ≫ (λ_ R).hom) := by
        rw [whisker_exchange]; monoidal
      _ = φ ⊗≫ ((b.2.β P).inv ≫ b.1 ◁ n) ▷ Q' ⊗≫ b.1 ◁ R ◁ eQ ⊗≫ 𝟙 _ := by
        rw [← hc]; monoidal
      _ = φ ⊗≫ (n ▷ b.1 ≫ (b.2.β (R ⊗ Q)).inv) ▷ Q' ⊗≫ b.1 ◁ R ◁ eQ ⊗≫ 𝟙 _ := by
        rw [comp_halfBraiding_inv]
      _ = φ ⊗≫ n ▷ (b.1 ⊗ Q') ⊗≫ R ◁ (b.2.β Q).inv ▷ Q' ⊗≫
            ((b.2.β R).inv ▷ (Q ⊗ Q') ≫ (b.1 ⊗ R) ◁ eQ) ⊗≫ 𝟙 _ := by
        rw [halfBraiding_tensor_inv']; monoidal
      _ = _ := by
        rw [← whisker_exchange, id_tensorHom]
        dsimp only [c]
        monoidal
  have hα : (α_ P b.1 Q').inv ≫ (P ⊗ b.1) ◁ θ₁ ≫ (α_ P b.1 (P' ⊗ R)).hom =
      P ◁ b.1 ◁ θ₁ := by
    simp
  rw [reassoc_of% hm, reassoc_of% hα]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, Iso.inv_hom_id, Category.comp_id,
    ← Category.assoc (n ▷ _), ← Category.assoc φ, turnEquiv_comp_tensorHom, reassoc_of% hn,
    turnEquiv_tensor, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    turnEquiv_turnEquiv, Category.assoc]
  refine congrArg (turnEquiv R (Q ⊗ (b.1 ⊗ Q')) _ ≫ ·) ?_
  rw [tensorHom_id]
  dsimp only [crossPair, c]
  monoidal

/-- A strand of the centre carried once around, after its half-braiding, is the inverse twist. -/
theorem turnEquiv_comp_halfBraiding
    (hθ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (a : DrinfeldCenter C) (R : C) (v : 𝟙_ C ⟶ (DrinfeldCenter.forget C).obj a ⊗ R) :
    turnEquiv R ((DrinfeldCenter.forget C).obj a) (v ≫ (DrinfeldCenter.halfBraiding a R).hom) =
      v ≫ (DrinfeldCenter.forget C).map
        ((pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality).inv.app a) ▷ R := by
  refine Eq.trans (congrArg (turnEquiv R _) ?_) (turnEquiv_turnEquiv _ R _)
  rw [turnEquiv_eq_twist_comp_halfBraiding hθ a R, Category.assoc]
  refine congrArg (v ≫ ·) ?_
  rw [← comp_whiskerRight_assoc, ← Functor.map_comp, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, id_whiskerRight, Category.id_comp]

end ShortProofs.TuraevViroExtended
