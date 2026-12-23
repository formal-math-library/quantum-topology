import Canon.Lemmas.MainEquivalence.Deformations.MapsWithCoefficients
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Traces of maps with coefficients

A map `X ⟶ X ⊗ L` of an object with a dual has a trace, a map `𝟙 ⟶ L`.  It does not depend on the
order of two factors, and braided functors keep it.  So the trace of an operator that lowers a
filtration, followed by a map with coefficients that is natural for the filtration, is zero.

## Main definitions and results

* `SatakeTheory.MainEquivalence.coefficientTrace`: the trace.
* `SatakeTheory.MainEquivalence.coefficientTrace_comp`: two factors.
* `SatakeTheory.MainEquivalence.coefficientTrace_withCoefficients`: braided functors.
* `SatakeTheory.MainEquivalence.coefficientTrace_eq_zero_of_filtration`: operators that lower a
  filtration.
-/

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- The trace of a map with coefficients. -/
def coefficientTrace {X L : C} (X' : C) [ExactPairing X X'] (f : X ⟶ X ⊗ L) : 𝟙_ C ⟶ L :=
  η_ X X' ≫ f ▷ X' ≫ (β_ (X ⊗ L) X').hom ≫ (α_ X' X L).inv ≫ ε_ X X' ▷ L ≫ (λ_ L).hom

/-- **The trace of a composite** does not depend on the order. -/
theorem coefficientTrace_comp {X Y L : C} (X' Y' : C) [ExactPairing X X'] [ExactPairing Y Y']
    (g : X ⟶ Y) (h : Y ⟶ X ⊗ L) :
    coefficientTrace X' (g ≫ h) = coefficientTrace Y' (h ≫ g ▷ L) := by
  obtain ⟨g', h₁, h₂⟩ : ∃ g' : Y' ⟶ X', η_ Y Y' ≫ Y ◁ g' = η_ X X' ≫ g ▷ X' ∧
      g' ▷ X ≫ ε_ X X' = Y' ◁ g ≫ ε_ Y Y' :=
    let _ : HasRightDual X := ⟨X'⟩
    let _ : HasRightDual Y := ⟨Y'⟩
    ⟨gᘁ, coevaluation_comp_rightAdjointMate g, rightAdjointMate_comp_evaluation g⟩
  unfold coefficientTrace
  rw [comp_whiskerRight, assoc, ← reassoc_of% h₁, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right_assoc, comp_whiskerRight, assoc,
    BraidedCategory.braiding_naturality_left_assoc (g ▷ L),
    BraidedCategory.braiding_naturality_left_assoc h]
  rw [associator_inv_naturality_left_assoc, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, h₂, comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left_assoc h]

/-- Maps with coefficients that correspond along an isomorphism have one trace. -/
theorem coefficientTrace_eq_of_iso {X Y L : C} (X' Y' : C) [ExactPairing X X'] [ExactPairing Y Y']
    (e : X ≅ Y) {f : X ⟶ X ⊗ L} {g : Y ⟶ Y ⊗ L} (h : f ≫ e.hom ▷ L = e.hom ≫ g) :
    coefficientTrace X' f = coefficientTrace Y' g := by
  rw [← e.hom_inv_id_assoc f, coefficientTrace_comp X' Y', assoc, h, e.inv_hom_id_assoc]

/-- Braided functors keep traces. -/
theorem coefficientTrace_withCoefficients {A : Type*} [Category* A] [MonoidalCategory A]
    [BraidedCategory A] (W : A ⥤ C) [W.Braided] {V E : A} (V' : A) [ExactPairing V V'] {L : C}
    (h : V ⟶ V ⊗ E) (a : W.obj E ⟶ L) :
    letI := Functor.Monoidal.mapExactPairing W V V'
    coefficientTrace (W.obj V') (withCoefficients W h a) =
      ε W ≫ W.map (coefficientTrace V' h) ≫ a := by
  let := Functor.Monoidal.mapExactPairing W V V'
  have h₁ : η_ (W.obj V) (W.obj V') = ε W ≫ W.map (η_ V V') ≫ δ W V V' := rfl
  have h₂ : ε_ (W.obj V) (W.obj V') = μ W V' V ≫ W.map (ε_ V V') ≫ η W := rfl
  simp only [coefficientTrace, withCoefficients, h₁, h₂, Functor.map_comp,
    Functor.Monoidal.map_whiskerRight, Functor.Monoidal.map_associator_inv,
    Functor.Monoidal.map_leftUnitor, Functor.map_braiding, assoc, comp_whiskerRight,
    Functor.Monoidal.μ_δ_assoc]
  rw [BraidedCategory.braiding_naturality_left_assoc (W.obj V ◁ a),
    BraidedCategory.braiding_naturality_left_assoc (δ W V E),
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

variable [Preadditive C] [MonoidalPreadditive C]

/-- The trace of zero. -/
theorem coefficientTrace_zero {X L : C} (X' : C) [ExactPairing X X'] :
    coefficientTrace X' (0 : X ⟶ X ⊗ L) = 0 := by
  simp [coefficientTrace]

/-- The trace of a sum. -/
theorem coefficientTrace_add {X L : C} (X' : C) [ExactPairing X X'] (f g : X ⟶ X ⊗ L) :
    coefficientTrace X' (f + g) = coefficientTrace X' f + coefficientTrace X' g := by
  simp [coefficientTrace]

/-- **The trace of an operator that lowers a filtration**, followed by a map with coefficients that
is natural for the filtration, is zero. -/
theorem coefficientTrace_eq_zero_of_filtration {L : C} {F F' : ℕ → C}
    [∀ i, ExactPairing (F i) (F' i)] {j : ∀ i, F (i + 1) ⟶ F i} {b : ∀ i, F i ⟶ F (i + 1)}
    {x : ∀ i, F i ⟶ F i ⊗ L} (hb : ∀ i, j i ≫ b i = b (i + 1) ≫ j (i + 1))
    (hx : ∀ i, j i ≫ x i = x (i + 1) ≫ j i ▷ L) {n : ℕ} (hn : b n = 0) :
    coefficientTrace (F' 0) (b 0 ≫ j 0 ≫ x 0) = 0 := by
  have h (i : ℕ) : coefficientTrace (F' 0) (b 0 ≫ j 0 ≫ x 0) =
      coefficientTrace (F' i) (b i ≫ j i ≫ x i) := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [ih, hx, ← assoc, ← coefficientTrace_comp (F' (i + 1)), ← assoc, hb, assoc]
  rw [h n, hn, Limits.zero_comp, coefficientTrace_zero]

end SatakeTheory.MainEquivalence

end
