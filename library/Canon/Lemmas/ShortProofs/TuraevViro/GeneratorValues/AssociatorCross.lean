/-
Two nested branches of a plane tree and two branches side by side.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.SurfaceValues.TreeCarry
import Canon.Lemmas.StringNet.EdgeMoveFlip

/-!
# The associator on the values of plane trees

An edge `L` of a plane tree with the branch `b` and an edge `A` with the branch `r` side by side,
and an edge `B` with the branch `b` inside the edge `A` with the branches `b` and `r`, are the two
erasures of the decomposition with the three edges and a triangle between them.  The values of
the trees on the two merged vertices differ by the associator of the Drinfeld centre.

## Main results

* `turnEquiv_comp_pairing`: a turned vertex paired on its last leg.
* `contractLeg_triangle`: the two mates of the triangle agree under the pairings.
* `crossPair_nested_eq_adjacent`: the two values.
-/

universe v u

open CategoryTheory MonoidalCategory StringNet

namespace ShortProofs.TuraevViroExtended

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **The nested and the adjacent branches**: carried across the branches, a vertex `φ` on the
legs `A B` and a vertex `θ` on the legs `L' A` that agree under the pairings give the same value,
up to the associator of the branches. -/
theorem crossPair_nested_eq_adjacent (b r : Center C) {A A' B B' L L' : C}
    (eA : A ⊗ A' ⟶ 𝟙_ C) (eB : B ⊗ B' ⟶ 𝟙_ C) (eL : L ⊗ L' ⟶ 𝟙_ C) (φ : L ⟶ A ⊗ B)
    (θ : B' ⟶ L' ⊗ A)
    (hc : φ ▷ B' ≫ (α_ A B B').hom ≫ A ◁ eB ≫ (ρ_ A).hom =
      L ◁ θ ≫ (α_ L L' A).inv ≫ eL ▷ A ≫ (λ_ A).hom) (W : C) :
    φ ▷ (b.1 ⊗ (B' ⊗ (r.1 ⊗ (A' ⊗ W)))) ≫ (α_ A B _).hom ≫
        A ◁ (crossPair b eB (r.1 ⊗ (A' ⊗ W)) ≫ (α_ b.1 r.1 (A' ⊗ W)).inv) ≫
        crossPair (b ⊗ r) eA W ≫ (α_ b.1 r.1 W).hom =
      L ◁ b.1 ◁ (θ ▷ (r.1 ⊗ (A' ⊗ W)) ≫ (α_ L' A _).hom) ≫
        crossPair b eL (A ⊗ (r.1 ⊗ (A' ⊗ W))) ≫ b.1 ◁ crossPair r eA W := by
  have ht : ((b ⊗ r).2.β A).inv = (α_ A b.1 r.1).inv ≫ (b.2.β A).inv ▷ r.1 ≫
      (α_ b.1 A r.1).hom ≫ b.1 ◁ (r.2.β A).inv ≫ (α_ b.1 r.1 A).inv := by
    apply Iso.inv_ext
    simp [Center.tensor_β]
  have e₁ : (b ⊗ r).1 = b.1 ⊗ r.1 := rfl
  dsimp only [crossPair, Center.tensor_fst] at *
  rw [ht]
  calc
    _ = 𝟙 _ ⊗≫ φ ▷ (b.1 ⊗ (B' ⊗ (r.1 ⊗ (A' ⊗ W)))) ⊗≫
          A ◁ (b.2.β B).inv ▷ (B' ⊗ (r.1 ⊗ (A' ⊗ W))) ⊗≫
          (((A ⊗ b.1) ◁ eB ≫ (b.2.β A).inv ▷ (𝟙_ C)) ▷ (r.1 ⊗ (A' ⊗ W))) ⊗≫
          b.1 ◁ ((r.2.β A).inv ▷ (A' ⊗ W)) ⊗≫ (b.1 ⊗ r.1) ◁ eA ▷ W ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((φ ▷ b.1 ≫ (b.2.β (A ⊗ B)).inv) ▷ (B' ⊗ (r.1 ⊗ (A' ⊗ W)))) ⊗≫
          (b.1 ⊗ A) ◁ eB ▷ (r.1 ⊗ (A' ⊗ W)) ⊗≫
          b.1 ◁ ((r.2.β A).inv ▷ (A' ⊗ W)) ⊗≫ (b.1 ⊗ r.1) ◁ eA ▷ W ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, halfBraiding_tensor_inv']
      monoidal
    _ = 𝟙 _ ⊗≫ (b.2.β L).inv ▷ (B' ⊗ (r.1 ⊗ (A' ⊗ W))) ⊗≫
          b.1 ◁ ((φ ▷ B' ≫ (α_ A B B').hom ≫ A ◁ eB ≫ (ρ_ A).hom) ▷ (r.1 ⊗ (A' ⊗ W))) ⊗≫
          b.1 ◁ ((r.2.β A).inv ▷ (A' ⊗ W)) ⊗≫ (b.1 ⊗ r.1) ◁ eA ▷ W ⊗≫ 𝟙 _ := by
      rw [whiskerRight_halfBraiding_inv]
      monoidal
    _ = 𝟙 _ ⊗≫ ((b.2.β L).inv ▷ B' ≫ (b.1 ⊗ L) ◁ θ) ▷ (r.1 ⊗ (A' ⊗ W)) ⊗≫
          b.1 ◁ (eL ▷ A) ▷ (r.1 ⊗ (A' ⊗ W)) ⊗≫
          b.1 ◁ ((r.2.β A).inv ▷ (A' ⊗ W)) ⊗≫ (b.1 ⊗ r.1) ◁ eA ▷ W ⊗≫ 𝟙 _ := by
      rw [hc]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- The pairing of `Q` with `P` bent to the other side. -/
noncomputable abbrev bentPairing {P Q : C} (ev : Q ⊗ P ⟶ 𝟙_ C) : P ⊗ Q ⟶ 𝟙_ C :=
  ((λ_ P).inv ≫ pivotalCoevaluation Q ▷ P ≫ (α_ (Qᘁ : C) Q P).hom ≫ (Qᘁ : C) ◁ ev ≫
    (ρ_ (Qᘁ : C)).hom) ▷ Q ≫ ε_ Q (Qᘁ : C)

/-- A turned vertex paired on its last leg is the mate of the vertex under the bent pairing. -/
theorem turnEquiv_comp_pairing {P Q W : C} (ev : Q ⊗ P ⟶ 𝟙_ C) (ψ : 𝟙_ C ⟶ Q ⊗ W) :
    (λ_ P).inv ≫ turnEquiv Q W ψ ▷ P ≫ (α_ W Q P).hom ≫ W ◁ ev ≫ (ρ_ W).hom =
      contractLeg (bentPairing ev) ψ := by
  rw [turnEquiv_apply]
  dsimp only [contractLeg, bentPairing, Pivotal.bendLeft]
  set m := (λ_ P).inv ≫ pivotalCoevaluation Q ▷ P ≫ (α_ (Qᘁ : C) Q P).hom ≫ (Qᘁ : C) ◁ ev ≫
    (ρ_ (Qᘁ : C)).hom with hm
  calc
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation Q ▷ P ⊗≫
          (((ρ_ (Qᘁ : C)).inv ≫ (Qᘁ : C) ◁ ψ ≫ (α_ (Qᘁ : C) Q W).inv ≫
            ε_ Q (Qᘁ : C) ▷ W ≫ (λ_ W).hom) ▷ (Q ⊗ P) ≫ W ◁ ev) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (m ▷ (𝟙_ C) ≫ (Qᘁ : C) ◁ ψ) ⊗≫ ε_ Q (Qᘁ : C) ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, hm]
      monoidal
    _ = _ := by
      rw [← whisker_exchange, comp_whiskerRight]
      monoidal

/-- **The two mates of the triangle.** The vertex of a triangle read from `B` and, turned, from
`L'` gives mates that agree under the pairings of `B` and of `L`. -/
theorem contractLeg_triangle {A B B' L L' : C} (eB : B ⊗ B' ⟶ 𝟙_ C) (eL : L ⊗ L' ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ B ⊗ (L' ⊗ A)) :
    contractLeg eL (turnEquiv B (L' ⊗ A) ψ ≫ (α_ L' A B).hom) ▷ B' ≫ (α_ A B B').hom ≫
        A ◁ eB ≫ (ρ_ A).hom =
      L ◁ contractLeg (bentPairing eB) ψ ≫ (α_ L L' A).inv ≫ eL ▷ A ≫ (λ_ A).hom := by
  rw [← turnEquiv_comp_pairing]
  calc
    _ = 𝟙 _ ⊗≫ L ◁ (turnEquiv B (L' ⊗ A) ψ ▷ B') ⊗≫
          (eL ▷ (A ⊗ (B ⊗ B')) ≫ (𝟙_ C) ◁ A ◁ eB) ⊗≫ 𝟙 _ := by
      dsimp only [contractLeg]
      monoidal
    _ = _ := by
      rw [← whisker_exchange]
      monoidal

end ShortProofs.TuraevViroExtended
