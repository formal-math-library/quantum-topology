import Canon.Other.Proofs.Lemmas.Category.DoubleDual
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Objects with chosen duals on both sides

An object `U` with exact pairings `(U, U')` and `(U', U)` has two loops at each endomorphism. It
is balanced when the two loops agree. Balanced objects are closed under tensor products, and a
morphism can be moved around the loops at the cost of replacing it by the morphism whose right
mate is its left mate, or the other way round.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.TwoSidedDual

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Mates

variable {V V' U U' : C}

/-- The right mate of a morphism for chosen exact pairings. -/
def rightMate [ExactPairing V V'] [ExactPairing U U'] (f : V ⟶ U) : U' ⟶ V' :=
  @rightAdjointMate C _ _ V U ⟨V'⟩ ⟨U'⟩ f

/-- The left mate of a morphism for chosen exact pairings. -/
def leftMate [ExactPairing V' V] [ExactPairing U' U] (f : V ⟶ U) : U' ⟶ V' :=
  @leftAdjointMate C _ _ V U ⟨V'⟩ ⟨U'⟩ f

/-- The morphism with a given right mate. -/
def ofRightMate [ExactPairing V V'] [ExactPairing U U'] (h : U' ⟶ V') : V ⟶ U :=
  @untranspose C _ _ V U ⟨V'⟩ ⟨U'⟩ h

@[reassoc]
theorem rightMate_comp_evaluation [ExactPairing V V'] [ExactPairing U U'] (f : V ⟶ U) :
    rightMate (V' := V') (U' := U') f ▷ V ≫ ε_ V V' = U' ◁ f ≫ ε_ U U' :=
  @rightAdjointMate_comp_evaluation C _ _ V U ⟨V'⟩ ⟨U'⟩ f

@[reassoc]
theorem coevaluation_comp_rightMate [ExactPairing V V'] [ExactPairing U U'] (f : V ⟶ U) :
    η_ U U' ≫ U ◁ rightMate (V' := V') (U' := U') f = η_ V V' ≫ f ▷ V' :=
  @coevaluation_comp_rightAdjointMate C _ _ V U ⟨V'⟩ ⟨U'⟩ f

@[reassoc]
theorem leftMate_comp_evaluation [ExactPairing V' V] [ExactPairing U' U] (f : V ⟶ U) :
    V ◁ leftMate (V' := V') (U' := U') f ≫ ε_ V' V = f ▷ U' ≫ ε_ U' U :=
  @leftAdjointMate_comp_evaluation C _ _ V U ⟨V'⟩ ⟨U'⟩ f

@[reassoc]
theorem coevaluation_comp_leftMate [ExactPairing V' V] [ExactPairing U' U] (f : V ⟶ U) :
    η_ U' U ≫ leftMate (V' := V') (U' := U') f ▷ U = η_ V' V ≫ V' ◁ f :=
  @coevaluation_comp_leftAdjointMate C _ _ V U ⟨V'⟩ ⟨U'⟩ f

theorem rightMate_ofRightMate [ExactPairing V V'] [ExactPairing U U'] (h : U' ⟶ V') :
    rightMate (ofRightMate (V := V) (U := U) h) = h :=
  @rightAdjointMate_untranspose C _ _ V U ⟨V'⟩ ⟨U'⟩ h

theorem ofRightMate_rightMate [ExactPairing V V'] [ExactPairing U U'] (f : V ⟶ U) :
    ofRightMate (rightMate (V' := V') (U' := U') f) = f :=
  @untranspose_rightAdjointMate C _ _ V U ⟨V'⟩ ⟨U'⟩ f

/-- A morphism into the first object of an exact pairing is determined by its evaluation. -/
theorem hom_leftDual_ext [ExactPairing V' V] {Z : C} {m m' : Z ⟶ V'}
    (h : V ◁ m ≫ ε_ V' V = V ◁ m' ≫ ε_ V' V) : m = m' := by
  have key : ∀ φ : Z ⟶ V', (tensorLeftHomEquiv Z V' V (𝟙_ C)) (V ◁ φ ≫ ε_ V' V) =
      φ ≫ (ρ_ V').inv := fun φ =>
    @tensorLeftHomEquiv_whiskerLeft_comp_evaluation C _ _ Z V ⟨V'⟩ φ
  rw [← cancel_mono (ρ_ V').inv, ← key m, ← key m', h]

/-- The morphism `V ⟶ U` whose right mate is the left mate of a given one. -/
def turn [ExactPairing V V'] [ExactPairing V' V] [ExactPairing U U'] [ExactPairing U' U]
    (f : V ⟶ U) : V ⟶ U :=
  ofRightMate (leftMate (V' := V') (U' := U') f)

theorem rightMate_turn [ExactPairing V V'] [ExactPairing V' V] [ExactPairing U U']
    [ExactPairing U' U] (f : V ⟶ U) :
    rightMate (turn (V' := V') (U' := U') f) = leftMate (V' := V') (U' := U') f :=
  rightMate_ofRightMate _

/-- A morphism whose right mate is the left mate of `f` is the turn of `f`. -/
theorem eq_turn [ExactPairing V V'] [ExactPairing V' V] [ExactPairing U U'] [ExactPairing U' U]
    {f g : V ⟶ U} (h : rightMate (V' := V') (U' := U') g = leftMate f) :
    g = turn (V' := V') (U' := U') f := by
  rw [turn, ← h, ofRightMate_rightMate]

end Mates

section Loops

variable {V U : C}

/-- The loop at an endomorphism closed on the right: the strand of the dual is to the right. -/
def loopLeft (U' : C) [ExactPairing U U'] [ExactPairing U' U] (m : U ⟶ U) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ U U' ≫ m ▷ U' ≫ ε_ U' U

/-- The loop at an endomorphism closed on the left: the strand of the dual is to the left. -/
def loopRight (U' : C) [ExactPairing U U'] [ExactPairing U' U] (m : U ⟶ U) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ U' U ≫ U' ◁ m ≫ ε_ U U'

/-- An object with chosen two-sided dual is balanced if its two loops agree. -/
def IsBalanced (U U' : C) [ExactPairing U U'] [ExactPairing U' U] : Prop :=
  ∀ m : U ⟶ U, loopLeft U' m = loopRight U' m

variable (V' U' : C) [ExactPairing V V'] [ExactPairing V' V] [ExactPairing U U']
  [ExactPairing U' U]

theorem loopLeft_turn_comp (f : V ⟶ U) (g : U ⟶ V) :
    loopLeft V' (turn (V' := V') (U' := U') f ≫ g) = loopLeft U' (g ≫ f) := by
  rw [loopLeft, loopLeft, comp_whiskerRight, Category.assoc,
    ← coevaluation_comp_rightMate_assoc (V' := V') (U' := U'), rightMate_turn,
    whisker_exchange_assoc, leftMate_comp_evaluation, comp_whiskerRight, Category.assoc]

theorem loopRight_comp (f : V ⟶ U) (g : U ⟶ V) :
    loopRight V' (f ≫ g) = loopRight U' (g ≫ turn (V' := V') (U' := U') f) := by
  rw [loopRight, loopRight, whiskerLeft_comp, Category.assoc,
    ← coevaluation_comp_leftMate_assoc (V' := V') (U' := U'), ← whisker_exchange_assoc,
    ← rightMate_turn, rightMate_comp_evaluation, whiskerLeft_comp, Category.assoc]

end Loops

section Tensor

variable {a a' b b' : C} [ExactPairing a a'] [ExactPairing a' a] [ExactPairing b b']
  [ExactPairing b' b]

variable (b') in
/-- The endomorphism of `a` obtained by closing `b` on the right. -/
def closeRight (m : a ⊗ b ⟶ a ⊗ b) : a ⟶ a :=
  𝟙 _ ⊗≫ a ◁ η_ b b' ⊗≫ m ▷ b' ⊗≫ a ◁ ε_ b' b ⊗≫ 𝟙 _

variable (a') in
/-- The endomorphism of `b` obtained by closing `a` on the left. -/
def closeLeft (m : a ⊗ b ⟶ a ⊗ b) : b ⟶ b :=
  𝟙 _ ⊗≫ η_ a' a ▷ b ⊗≫ a' ◁ m ⊗≫ ε_ a a' ▷ b ⊗≫ 𝟙 _

theorem loopLeft_tensor (m : a ⊗ b ⟶ a ⊗ b) :
    loopLeft (b' ⊗ a') m = loopLeft a' (closeRight b' m) := by
  dsimp only [loopLeft, closeRight]
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  monoidal

theorem loopRight_tensor (m : a ⊗ b ⟶ a ⊗ b) :
    loopRight (b' ⊗ a') m = loopRight b' (closeLeft a' m) := by
  dsimp only [loopRight, closeLeft]
  rw [ExactPairing.tensor_coevaluation, ExactPairing.tensor_evaluation]
  monoidal

theorem loopRight_closeRight (m : a ⊗ b ⟶ a ⊗ b) :
    loopRight a' (closeRight b' m) = loopLeft b' (closeLeft a' m) := by
  calc
    _ = 𝟙 _ ⊗≫ (η_ a' a ▷ 𝟙_ C ≫ (a' ⊗ a) ◁ η_ b b') ⊗≫ a' ◁ m ▷ b' ⊗≫
        ((a' ⊗ a) ◁ ε_ b' b ≫ ε_ a a' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      dsimp only [loopRight, closeRight]; monoidal
    _ = _ := by
      rw [← whisker_exchange, whisker_exchange (f := ε_ a a')]
      dsimp only [loopLeft, closeLeft]; monoidal

/-- A tensor product of balanced objects is balanced. -/
theorem IsBalanced.tensor (ha : IsBalanced a a') (hb : IsBalanced b b') :
    IsBalanced (a ⊗ b) (b' ⊗ a') := fun m => by
  rw [loopLeft_tensor, ha, loopRight_closeRight, hb, ← loopRight_tensor]

end Tensor

section Adjunction

variable {a a' c c' d d' : C} [ExactPairing a a'] [ExactPairing a' a] [ExactPairing c c']
  [ExactPairing c' c] [ExactPairing d d'] [ExactPairing d' d]

variable (a') in
/-- The morphism `a' ⊗ c ⟶ d` adjoint to a morphism `c ⟶ a ⊗ d`. -/
def bendLeft (f : c ⟶ a ⊗ d) : a' ⊗ c ⟶ d :=
  (tensorLeftHomEquiv c a a' d).symm f

omit [ExactPairing a' a] [ExactPairing d' d] in
theorem bendLeft_comp_evaluation (f : c ⟶ a ⊗ d) :
    d' ◁ bendLeft a' f ≫ ε_ d d' =
      𝟙 _ ⊗≫ (d' ⊗ a') ◁ f ≫ ε_ (a ⊗ d) (d' ⊗ a') := by
  rw [ExactPairing.tensor_evaluation]
  dsimp only [bendLeft, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

omit [ExactPairing c' c] [ExactPairing d' d] in
theorem rightMate_bendLeft (f : c ⟶ a ⊗ d) :
    rightMate (V' := c' ⊗ a) (U' := d') (bendLeft a' f) =
      tensorRightHomEquiv d' a' a c' (rightMate (V' := c') (U' := d' ⊗ a') f) := by
  refine hom_rightDual_ext (X := a' ⊗ c) ?_
  rw [rightMate_comp_evaluation, bendLeft_comp_evaluation,
    ← rightMate_comp_evaluation (V' := c') (U' := d' ⊗ a') f]
  generalize rightMate (V' := c') (U' := d' ⊗ a') f = m
  symm
  calc
    _ = 𝟙 _ ⊗≫ d' ◁ η_ a' a ▷ (a' ⊗ c) ⊗≫
        (m ▷ (a ⊗ a') ≫ c' ◁ ε_ a' a) ▷ c ⊗≫ ε_ c c' := by
      rw [ExactPairing.tensor_evaluation]
      dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
      monoidal
    _ = 𝟙 _ ⊗≫ d' ◁ (η_ a' a ▷ a' ⊗≫ a' ◁ ε_ a' a) ▷ c ⊗≫ m ▷ c ⊗≫ ε_ c c' := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

omit [ExactPairing c c'] [ExactPairing d d'] in
theorem leftMate_bendLeft (f : c ⟶ a ⊗ d) :
    leftMate (V' := c' ⊗ a) (U' := d') (bendLeft a' f) =
      tensorRightHomEquiv d' a' a c' (leftMate (V' := c') (U' := d' ⊗ a') f) := by
  refine hom_leftDual_ext (V := a' ⊗ c) ?_
  rw [leftMate_comp_evaluation]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (a' ⊗ c ⊗ d') ◁ η_ a' a ⊗≫
        a' ◁ (c ◁ leftMate (V' := c') (U' := d' ⊗ a') f ≫ ε_ c' c) ▷ a ⊗≫ ε_ a a' := by
      rw [ExactPairing.tensor_evaluation]
      dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk]
      monoidal
    _ = 𝟙 _ ⊗≫ a' ◁ ((c ⊗ d') ◁ η_ a' a ≫ (f ▷ d') ▷ (a' ⊗ a)) ⊗≫
        a' ◁ (a ◁ ε_ d' d ▷ a') ▷ a ⊗≫ a' ◁ ε_ a' a ▷ a ⊗≫ ε_ a a' := by
      rw [leftMate_comp_evaluation, ExactPairing.tensor_evaluation]
      monoidal
    _ = 𝟙 _ ⊗≫ a' ◁ f ▷ d' ⊗≫
        a' ◁ a ◁ ((d ⊗ d') ◁ η_ a' a ≫ ε_ d' d ▷ (a' ⊗ a)) ⊗≫
        a' ◁ ε_ a' a ▷ a ⊗≫ ε_ a a' := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a' ◁ f ▷ d' ⊗≫ a' ◁ a ◁ ε_ d' d ⊗≫
        a' ◁ (a ◁ η_ a' a ⊗≫ ε_ a' a ▷ a) ⊗≫ ε_ a a' := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ a' ◁ f ▷ d' ⊗≫
        ((a' ⊗ a) ◁ ε_ d' d ≫ ε_ a a' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [coevaluation_evaluation'']; monoidal
    _ = _ := by
      rw [whisker_exchange]
      dsimp only [bendLeft, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk]
      monoidal

/-- Bending commutes with turning. -/
theorem bendLeft_turn (f : c ⟶ a ⊗ d) :
    bendLeft a' (turn (V' := c') (U' := d' ⊗ a') f) =
      turn (V' := c' ⊗ a) (U' := d') (bendLeft a' f) := by
  refine eq_turn ?_
  rw [rightMate_bendLeft, rightMate_turn, leftMate_bendLeft]

end Adjunction

end Canon.TwoSidedDual
