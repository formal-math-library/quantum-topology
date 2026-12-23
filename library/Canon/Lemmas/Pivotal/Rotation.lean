/-
Rotation of morphisms through two-sided duals, and the planar identities behind the
Altschüler–Bruguières sliding ("Haar") lemma.
-/
import Canon.Lemmas.Pivotal.Trace

/-!
# Rotating morphisms through two-sided duals

Let `X'` and `Y'` be two-sided duals of `X` and `Y` (`ExactPairing X X'`, `ExactPairing X' X`,
and likewise for `Y`). No compatibility between the two pairings of an object is assumed.

* `Pivotal.rotateOut : (X ⟶ U ⊗ Y) ≃ (Y' ⟶ X' ⊗ U)` and
  `Pivotal.rotateIn : (U ⊗ Y ⟶ X) ≃ (X' ⊗ U ⟶ Y')` bend the `Y` strand down to the right and
  the `X` strand up to the left; both are composites of Mathlib's `tensorRightHomEquiv` and
  `tensorLeftHomEquiv`.
* `Pivotal.rightTrace_leftPartialTrace`: closing the left strand and then the right strand of an
  endomorphism of `A ⊗ B` equals closing the right strand and then the left one.
* `Pivotal.leftTrace_comp_eq_rightTrace_rotate`: for `i : X ⟶ U ⊗ Y` and `p : U ⊗ Y ⟶ X` the
  left trace of `i ≫ p` on `X` is the right trace of `rotateOut i ≫ rotateIn p` on `Y'`.
* `Pivotal.rightPartialTrace_conj`: the partial trace over `Y` of `V ◁ p ≫ b ≫ W ◁ i` is `b`
  with its `X` strand closed around `rotateIn p ≫ rotateOut i`.

These are the graphical steps in the proof of Lemma 8.20.3 of Etingof–Gelaki–Nikshych–Ostrik,
*Tensor Categories* (there for the mirror-image convention).
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Exchange of partial traces: for an endomorphism `e` of `A ⊗ B`, closing the `A` strand on
the left and then the `B` strand on the right gives the same endomorphism of the unit as
closing `B` on the right and then `A` on the left. -/
theorem rightTrace_leftPartialTrace (A A' B B' : C) [ExactPairing A A'] [ExactPairing A' A]
    [ExactPairing B B'] [ExactPairing B' B] (e : A ⊗ B ⟶ A ⊗ B) :
    rightTrace B B' (leftPartialTrace A A' e) = leftTrace A A' (rightPartialTrace B B' e) := by
  dsimp only [rightTrace, leftTrace, leftPartialTrace, rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ B B' ≫ η_ A' A ▷ (B ⊗ B')) ⊗≫ A' ◁ e ▷ B' ⊗≫
        (ε_ A A' ▷ (B ⊗ B') ≫ 𝟙_ C ◁ ε_ B' B) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ A' A ▷ 𝟙_ C ≫ (A' ⊗ A) ◁ η_ B B') ⊗≫ A' ◁ e ▷ B' ⊗≫
        ((A' ⊗ A) ◁ ε_ B' B ≫ ε_ A A' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, whisker_exchange]
    _ = _ := by
      monoidal

section

variable (X X' Y Y' U : C) [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

/-- Rotation of `i : X ⟶ U ⊗ Y` into `Y' ⟶ X' ⊗ U`: bend the `Y` strand down on the right
(pairing `(Y', Y)`) and the `X` strand up on the left (pairing `(X', X)`). -/
def rotateOut : (X ⟶ U ⊗ Y) ≃ (Y' ⟶ X' ⊗ U) :=
  (tensorRightHomEquiv X Y' Y U).symm.trans (tensorLeftHomEquiv Y' X' X U)

/-- Rotation of `p : U ⊗ Y ⟶ X` into `X' ⊗ U ⟶ Y'`: bend the `Y` strand up on the right
(pairing `(Y, Y')`) and the `X` strand down on the left (pairing `(X, X')`). -/
def rotateIn : (U ⊗ Y ⟶ X) ≃ (X' ⊗ U ⟶ Y') :=
  (tensorRightHomEquiv U Y Y' X).trans (tensorLeftHomEquiv U X X' Y').symm

variable {X X' Y Y' U}

/-- A composite `X ⟶ U ⊗ Y ⟶ X` is the right partial trace over `Y'` of the composite of the
two morphisms with their `Y` strands bent. -/
theorem comp_eq_rightPartialTrace (i : X ⟶ U ⊗ Y) (p : U ⊗ Y ⟶ X) :
    i ≫ p = rightPartialTrace Y' Y
      ((tensorRightHomEquiv X Y' Y U).symm i ≫ tensorRightHomEquiv U Y Y' X p) := by
  conv_lhs => rw [← (tensorRightHomEquiv X Y' Y U).apply_symm_apply i,
    ← (tensorRightHomEquiv U Y Y' X).symm_apply_apply p]
  generalize (tensorRightHomEquiv X Y' Y U).symm i = iR
  generalize tensorRightHomEquiv U Y Y' X p = pR
  simp [tensorRightHomEquiv, rightPartialTrace]

/-- The composite of the rotated morphisms `Y' ⟶ X' ⊗ U ⟶ Y'` is the left partial trace over
`X` of the composite of the two morphisms with their `Y` strands bent. -/
theorem rotateOut_comp_rotateIn (i : X ⟶ U ⊗ Y) (p : U ⊗ Y ⟶ X) :
    rotateOut X X' Y Y' U i ≫ rotateIn X X' Y Y' U p = leftPartialTrace X X'
      ((tensorRightHomEquiv X Y' Y U).symm i ≫ tensorRightHomEquiv U Y Y' X p) := by
  simp [rotateOut, rotateIn, tensorLeftHomEquiv, leftPartialTrace]

/-- The left trace of `i ≫ p` on `X` equals the right trace of the rotated composite
`rotateOut i ≫ rotateIn p` on `Y'`. -/
theorem leftTrace_comp_eq_rightTrace_rotate (i : X ⟶ U ⊗ Y) (p : U ⊗ Y ⟶ X) :
    leftTrace X X' (i ≫ p) =
      rightTrace Y' Y (rotateOut X X' Y Y' U i ≫ rotateIn X X' Y Y' U p) := by
  rw [comp_eq_rightPartialTrace (Y' := Y') i p, rotateOut_comp_rotateIn,
    rightTrace_leftPartialTrace]

/-- Normal form of the left-hand side of `rightPartialTrace_conj`. -/
theorem rightPartialTrace_conj_aux (iR : X ⊗ Y' ⟶ U) (pR : U ⟶ X ⊗ Y') {V W : C}
    (b : V ⊗ X ⟶ W ⊗ X) :
    rightPartialTrace Y Y' ((α_ V U Y).hom ≫
        V ◁ (pR ▷ Y ≫ (α_ X Y' Y).hom ≫ X ◁ ε_ Y Y' ≫ (ρ_ X).hom) ≫ b ≫
        W ◁ ((ρ_ X).inv ≫ X ◁ η_ Y' Y ≫ (α_ X Y' Y).inv ≫ iR ▷ Y) ≫ (α_ W U Y).inv) =
      V ◁ pR ⊗≫ b ▷ Y' ⊗≫ W ◁ iR := by
  dsimp only [rightPartialTrace]
  calc
    _ = 𝟙 _ ⊗≫ V ◁ (U ◁ η_ Y Y' ≫ pR ▷ (Y ⊗ Y')) ⊗≫ (V ⊗ X) ◁ ε_ Y Y' ▷ Y' ⊗≫ b ▷ Y' ⊗≫
        (W ⊗ X) ◁ η_ Y' Y ▷ Y' ⊗≫ W ◁ (iR ▷ (Y ⊗ Y') ≫ U ◁ ε_ Y' Y) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ V ◁ (pR ▷ 𝟙_ C ≫ (X ⊗ Y') ◁ η_ Y Y') ⊗≫ (V ⊗ X) ◁ ε_ Y Y' ▷ Y' ⊗≫ b ▷ Y' ⊗≫
        (W ⊗ X) ◁ η_ Y' Y ▷ Y' ⊗≫ W ◁ ((X ⊗ Y') ◁ ε_ Y' Y ≫ iR ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange pR (η_ Y Y'), ← whisker_exchange iR (ε_ Y' Y)]
    _ = V ◁ pR ⊗≫ (V ⊗ X) ◁ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ⊗≫ b ▷ Y' ⊗≫
        (W ⊗ X) ◁ (η_ Y' Y ▷ Y' ⊗≫ Y' ◁ ε_ Y' Y) ⊗≫ W ◁ iR := by
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'', ExactPairing.evaluation_coevaluation'']
      monoidal

/-- The planar identity behind the sliding lemma: for `i : X ⟶ U ⊗ Y`, `p : U ⊗ Y ⟶ X` and a
morphism `b : V ⊗ X ⟶ W ⊗ X`, the right partial trace over `Y` of `V ◁ p ≫ b ≫ W ◁ i` is `b`
with its `X` strand closed on the right around the rotated composite
`rotateIn p ≫ rotateOut i : X' ⊗ U ⟶ X' ⊗ U`. -/
theorem rightPartialTrace_conj (i : X ⟶ U ⊗ Y) (p : U ⊗ Y ⟶ X) {V W : C} (b : V ⊗ X ⟶ W ⊗ X) :
    rightPartialTrace Y Y' ((α_ V U Y).hom ≫ V ◁ p ≫ b ≫ W ◁ i ≫ (α_ W U Y).inv) =
      𝟙 _ ⊗≫ V ◁ η_ X X' ▷ U ⊗≫ b ▷ (X' ⊗ U) ⊗≫
        (W ⊗ X) ◁ (rotateIn X X' Y Y' U p ≫ rotateOut X X' Y Y' U i) ⊗≫
        W ◁ ε_ X' X ▷ U ⊗≫ 𝟙 _ := by
  have hi := (tensorRightHomEquiv X Y' Y U).apply_symm_apply i
  have hp := (tensorRightHomEquiv U Y Y' X).symm_apply_apply p
  generalize (tensorRightHomEquiv X Y' Y U).symm i = iR at hi
  generalize tensorRightHomEquiv U Y Y' X p = pR at hp
  subst hi hp
  simp only [rotateOut, rotateIn, Equiv.trans_apply, Equiv.symm_apply_apply,
    Equiv.apply_symm_apply]
  dsimp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  rw [rightPartialTrace_conj_aux]
  symm
  calc
    _ = 𝟙 _ ⊗≫ V ◁ η_ X X' ▷ U ⊗≫
        (b ▷ (X' ⊗ U) ≫ (W ⊗ X) ◁ (X' ◁ pR ≫ (α_ X' X Y').inv ≫ ε_ X X' ▷ Y' ≫ (λ_ Y').hom)) ⊗≫
        (W ⊗ X) ◁ ((λ_ Y').inv ≫ η_ X' X ▷ Y' ≫ (α_ X' X Y').hom ≫ X' ◁ iR) ⊗≫
        W ◁ ε_ X' X ▷ U ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ X X' ▷ U ⊗≫
        ((V ⊗ X) ◁ (X' ◁ pR ≫ (α_ X' X Y').inv ≫ ε_ X X' ▷ Y' ≫ (λ_ Y').hom) ≫ b ▷ Y') ⊗≫
        (W ⊗ X) ◁ ((λ_ Y').inv ≫ η_ X' X ▷ Y' ≫ (α_ X' X Y').hom ≫ X' ◁ iR) ⊗≫
        W ◁ ε_ X' X ▷ U ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange b]
    _ = 𝟙 _ ⊗≫ V ◁ (η_ X X' ▷ U ≫ (X ⊗ X') ◁ pR) ⊗≫ V ◁ X ◁ ε_ X X' ▷ Y' ⊗≫ b ▷ Y' ⊗≫
        (W ⊗ X) ◁ η_ X' X ▷ Y' ⊗≫ W ◁ ((X ⊗ X') ◁ iR ≫ ε_ X' X ▷ U) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ V ◁ (𝟙_ C ◁ pR ≫ η_ X X' ▷ (X ⊗ Y')) ⊗≫ V ◁ X ◁ ε_ X X' ▷ Y' ⊗≫ b ▷ Y' ⊗≫
        (W ⊗ X) ◁ η_ X' X ▷ Y' ⊗≫ W ◁ (ε_ X' X ▷ (X ⊗ Y') ≫ 𝟙_ C ◁ iR) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange (η_ X X') pR, whisker_exchange (ε_ X' X) iR]
    _ = V ◁ pR ⊗≫ V ◁ (η_ X X' ▷ X ⊗≫ X ◁ ε_ X X') ▷ Y' ⊗≫ b ▷ Y' ⊗≫
        W ◁ (X ◁ η_ X' X ⊗≫ ε_ X' X ▷ X) ▷ Y' ⊗≫ W ◁ iR := by
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.coevaluation_evaluation'']
      monoidal

end

end Pivotal
