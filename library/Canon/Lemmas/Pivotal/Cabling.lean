import Canon.Lemmas.Pivotal.Braided
import Canon.Lemmas.Pivotal.Twist

/-!
# Cabling: a strand that winds several times through a loop

In a braided monoidal category let `f` be an endomorphism of `V ⊗ W`.  Closing the strand `W`
and letting a strand `A` run once around `V ⊗ W` gives an endomorphism
`Pivotal.loopTrace A V W W' f` of `A ⊗ V`.  Adding a new strand `V` on the left that first
crosses the old first strand turns `f` into `Pivotal.cableStep V W f`, an endomorphism of
`V ⊗ (V ⊗ W)`.

* `Pivotal.loopTrace_cableStep`: the loop trace of `cableStep V W f` over `V ⊗ W` is the loop
  trace of `f` over `W`, followed by the partial trace of the braiding of `V` with itself and by
  one more double braiding of `A` and `V`.
* `Pivotal.rightPartialTrace_braiding_self`: for the pairing twisted by an automorphism `t`
  of `V`, the partial trace of the braiding of `V` with itself is `t`.
* `Pivotal.leftPartialTrace_braiding_self`: the same for the partial trace on the left, when
  the evaluation of `V` absorbs the inverse braiding as it does for a ribbon structure
  (`Pivotal.braiding_inv_comp_evaluation_of_twist`).

Iterating the first statement computes the closure of a cyclic braid on `n` parallel strands
`V` encircled by `A`: the strand `V` winds `n` times through the loop.  This is the graphical
step in the formula of Bantay, Ng and Schauenburg for the Frobenius–Schur indicators of a
modular category.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- A new strand `V` is added on the left of an endomorphism `f` of `V ⊗ W`: it crosses the
first strand of `V ⊗ W`, and `f` is applied to the new strand, now in second place, and `W`. -/
def cableStep (V W : C) (f : V ⊗ W ⟶ V ⊗ W) : V ⊗ (V ⊗ W) ⟶ V ⊗ (V ⊗ W) :=
  (α_ V V W).inv ≫ (β_ V V).hom ▷ W ≫ (α_ V V W).hom ≫ V ◁ f

/-- The endomorphism of `A ⊗ V` obtained from an endomorphism `f` of `V ⊗ W` by the double
braiding of `A` with `V ⊗ W` and the closure of the strand `W`, for a two-sided dual `W'` of
`W`. -/
def loopTrace (A V W W' : C) [ExactPairing W W'] [ExactPairing W' W] (f : V ⊗ W ⟶ V ⊗ W) :
    A ⊗ V ⟶ A ⊗ V :=
  rightPartialTrace W W' ((α_ A V W).hom ≫ A ◁ f ≫ monodromy A (V ⊗ W) ≫ (α_ A V W).inv)

/-- The morphism under the partial trace in `loopTrace A V (V ⊗ W) _ (cableStep V W f)`,
rewritten with the morphism under the partial trace in `loopTrace A V W _ f` carried along the
bystander strand `V`. -/
theorem cableStep_comp_monodromy (A V W : C) (f : V ⊗ W ⟶ V ⊗ W) :
    (α_ (A ⊗ V) V W).hom ≫ ((α_ A V (V ⊗ W)).hom ≫ A ◁ cableStep V W f ≫
        monodromy A (V ⊗ (V ⊗ W)) ≫ (α_ A V (V ⊗ W)).inv) ≫ (α_ (A ⊗ V) V W).inv =
      (β_ (A ⊗ V) V).hom ▷ W ≫ ((α_ V (A ⊗ V) W).hom ≫
        V ◁ ((α_ A V W).hom ≫ A ◁ f ≫ monodromy A (V ⊗ W) ≫ (α_ A V W).inv) ≫
          (α_ V (A ⊗ V) W).inv) ≫ ((α_ V A V).inv ≫ (β_ V A).hom ▷ V) ▷ W := by
  have hm := monodromy_tensor A V (V ⊗ W)
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (β_ V V).hom ▷ W ⊗≫ (A ⊗ V) ◁ f ⊗≫
          ((α_ A V (V ⊗ W)).hom ≫ monodromy A (V ⊗ (V ⊗ W)) ≫ (α_ A V (V ⊗ W)).inv) ⊗≫ 𝟙 _ := by
      dsimp only [cableStep]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ V V).hom ▷ W ⊗≫ ((A ⊗ V) ◁ f ≫ (β_ A V).hom ▷ (V ⊗ W)) ⊗≫
          V ◁ monodromy A (V ⊗ W) ⊗≫ (β_ V A).hom ▷ (V ⊗ W) ⊗≫ 𝟙 _ := by
      rw [hm]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (β_ V V).hom ▷ W ⊗≫ ((β_ A V).hom ▷ (V ⊗ W) ≫ (V ⊗ A) ◁ f) ⊗≫
          V ◁ monodromy A (V ⊗ W) ⊗≫ (β_ V A).hom ▷ (V ⊗ W) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
    _ = _ := by
      rw [braiding_tensor_left_hom]; monoidal

/-- One more winding: the loop trace of `cableStep V W f` over `V ⊗ W` (with the tensor
pairings) is the loop trace of `f` over `W`, then the partial trace of the braiding of `V` with
itself on the strand `V`, then the double braiding of `A` and `V`. -/
theorem loopTrace_cableStep (A V V' W W' : C) [ExactPairing V V'] [ExactPairing V' V]
    [ExactPairing W W'] [ExactPairing W' W] (f : V ⊗ W ⟶ V ⊗ W) :
    loopTrace A V (V ⊗ W) (W' ⊗ V') (cableStep V W f) =
      loopTrace A V W W' f ≫ A ◁ rightPartialTrace V V' (β_ V V).hom ≫ monodromy A V := by
  dsimp only [loopTrace]
  rw [rightPartialTrace_tensor, cableStep_comp_monodromy, rightPartialTrace_comp_left,
    rightPartialTrace_comp_right, rightPartialTrace_whiskerLeft,
    ← braiding_naturality_left_assoc, rightPartialTrace_comp_left]
  congr 1
  have h : (β_ (A ⊗ V) V).hom ≫ (α_ V A V).inv ≫ (β_ V A).hom ▷ V =
      ((α_ A V V).hom ≫ A ◁ (β_ V V).hom ≫ (α_ A V V).inv) ≫ monodromy A V ▷ V := by
    simp [monodromy]
  rw [h, rightPartialTrace_comp_right, rightPartialTrace_whiskerLeft]

/-- The curl is the twist: for the pairing `(V', V)` obtained from `(V, V')` by the braiding
and an automorphism `t` of `V`, the partial trace of the braiding of `V` with itself is `t`. -/
theorem rightPartialTrace_braiding_self (V V' : C) [ExactPairing V V'] (t : V ≅ V) :
    @rightPartialTrace C _ _ V V' _ (twistedSwap V V' t) V V (β_ V V).hom = t.hom := by
  let _ := twistedSwap V V' t
  dsimp only [rightPartialTrace]
  rw [twistedSwap_evaluation]
  dsimp only [swapEvaluation]
  have ht : (β_ V V).hom ≫ V ◁ t.hom = t.hom ▷ V ≫ (β_ V V).hom := by
    simp
  have hhex : (β_ V V).hom ▷ V' ≫ (α_ V V V').hom ≫ V ◁ (β_ V V').hom =
      (α_ V V V').hom ≫ (β_ V (V ⊗ V')).hom ≫ (α_ V V' V).hom :=
    (BraidedCategory.hexagon_forward V V V').symm
  have hnat : V ◁ η_ V V' ≫ (β_ V (V ⊗ V')).hom = (β_ V (𝟙_ C)).hom ≫ η_ V V' ▷ V :=
    BraidedCategory.braiding_naturality_right V (η_ V V')
  have hzig := ExactPairing.evaluation_coevaluation V V'
  calc
    _ = 𝟙 _ ⊗≫ V ◁ η_ V V' ⊗≫ ((β_ V V).hom ≫ V ◁ t.hom) ▷ V' ⊗≫
          V ◁ (β_ V V').hom ⊗≫ V ◁ ε_ V V' ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ η_ V V' ≫ t.hom ▷ (V ⊗ V')) ⊗≫
          ((β_ V V).hom ▷ V' ≫ (α_ V V V').hom ≫ V ◁ (β_ V V').hom) ⊗≫
          V ◁ ε_ V V' ⊗≫ 𝟙 _ := by
      rw [ht]; monoidal
    _ = t.hom ≫ (𝟙 _ ⊗≫ (V ◁ η_ V V' ≫ (β_ V (V ⊗ V')).hom) ⊗≫
          V ◁ ε_ V V' ⊗≫ 𝟙 _) := by
      rw [whisker_exchange, hhex]; monoidal
    _ = t.hom ≫ (𝟙 _ ⊗≫ (η_ V V' ▷ V ≫ (α_ V V' V).hom ≫ V ◁ ε_ V V') ⊗≫ 𝟙 _) := by
      rw [hnat, braiding_tensorUnit_right]; monoidal
    _ = _ := by
      rw [hzig]; monoidal

/-- If an endomorphism `s` of a dual `X'` of `X` and an automorphism `t` of `X` satisfy, under
the evaluation, `s` after the double braiding `= t⁻¹` and `s = t` (as the components of a ribbon
structure at `X'` and `X` do), then the evaluation preceded by the inverse braiding is the
evaluation preceded by the braiding and `t` twice. -/
theorem braiding_inv_comp_evaluation_of_twist (X X' : C) [ExactPairing X X'] (t : X ≅ X)
    (s : X' ⟶ X')
    (h1 : s ▷ X ≫ monodromy X' X ≫ ε_ X X' = X' ◁ t.inv ≫ ε_ X X')
    (h2 : s ▷ X ≫ ε_ X X' = X' ◁ t.hom ≫ ε_ X X') :
    (β_ X' X).inv ≫ ε_ X X' = t.hom ▷ X' ≫ t.hom ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by
  dsimp only [monodromy] at h1
  have e1 : (β_ X' X).inv ≫ X' ◁ t.inv ≫ ε_ X X' = (β_ X X').hom ≫ s ▷ X ≫ ε_ X X' := by
    rw [← h1]
    simp
  have e2 : t.inv ▷ X' ≫ (β_ X' X).inv ≫ ε_ X X' = t.hom ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by
    rw [braiding_naturality_left_assoc, ← h2, ← e1, braiding_inv_naturality_left_assoc]
  calc
    _ = (t.hom ≫ t.inv) ▷ X' ≫ (β_ X' X).inv ≫ ε_ X X' := by
      rw [Iso.hom_inv_id, id_whiskerRight, Category.id_comp]
    _ = _ := by
      rw [comp_whiskerRight, Category.assoc, e2]

/-- The curl on the left: for the pairing of `V'` with `V` twisted by an automorphism `t` of
`V`, the left partial trace of the braiding of `V` with itself is `t`, provided the evaluation
of `V` preceded by the inverse braiding is the evaluation preceded by the braiding and `t`
twice. -/
theorem leftPartialTrace_braiding_self (V V' : C) [ExactPairing V V'] (t : V ≅ V)
    (h : (β_ V' V).inv ≫ ε_ V V' = t.hom ▷ V' ≫ t.hom ▷ V' ≫ (β_ V V').hom ≫ ε_ V V') :
    @leftPartialTrace C _ _ V V' _ (twistedSwap V V' t) V V (β_ V V).hom = t.hom := by
  let _ := twistedSwap V V' t
  have hev : ε_ V' V = t.hom ▷ V' ≫ (β_ V V').hom ≫ ε_ V V' := twistedSwap_evaluation V V' t
  have h1 : (α_ V' V V).hom ≫ V' ◁ (β_ V V).hom ≫ (α_ V' V V).inv =
      (β_ (V' ⊗ V) V).hom ≫ (α_ V V' V).inv ≫ (β_ V' V).inv ▷ V := by
    rw [braiding_tensor_left_hom]; simp
  have h2 : η_ V' V ▷ V ≫ (β_ (V' ⊗ V) V).hom = (β_ (𝟙_ C) V).hom ≫ V ◁ η_ V' V :=
    braiding_naturality_left (η_ V' V) V
  have h3 : (β_ V' V).inv ▷ V ≫ ε_ V V' ▷ V = t.hom ▷ V' ▷ V ≫ ε_ V' V ▷ V := by
    rw [← comp_whiskerRight, h, ← hev, comp_whiskerRight]
  have hzig := ExactPairing.coevaluation_evaluation V' V
  dsimp only [leftPartialTrace]
  calc
    _ = (λ_ V).inv ≫ η_ V' V ▷ V ≫ ((α_ V' V V).hom ≫ V' ◁ (β_ V V).hom ≫ (α_ V' V V).inv) ≫
          ε_ V V' ▷ V ≫ (λ_ V).hom := by
      simp only [Category.assoc]
    _ = (λ_ V).inv ≫ (η_ V' V ▷ V ≫ (β_ (V' ⊗ V) V).hom) ≫ (α_ V V' V).inv ≫
          ((β_ V' V).inv ▷ V ≫ ε_ V V' ▷ V) ≫ (λ_ V).hom := by
      rw [h1]; simp only [Category.assoc]
    _ = 𝟙 _ ⊗≫ (V ◁ η_ V' V ≫ t.hom ▷ (V' ⊗ V)) ⊗≫ ε_ V' V ▷ V ⊗≫ 𝟙 _ := by
      rw [h2, h3, braiding_tensorUnit_left]; monoidal
    _ = t.hom ≫ (𝟙 _ ⊗≫ (V ◁ η_ V' V ≫ (α_ V V' V).inv ≫ ε_ V' V ▷ V) ⊗≫ 𝟙 _) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by
      rw [hzig]; monoidal

end Pivotal
