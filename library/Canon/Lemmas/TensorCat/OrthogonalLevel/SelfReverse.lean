/-
The even part of a category of orthogonal type at equal rank and level is its own reverse.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedModel
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedParameters
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.CompletedRules
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Determination
import Canon.Lemmas.TensorCat.SymplecticLevel.SelfReverse

/-!
# Equal rank and level

* `TensorCat.OrthogonalLevel.sq_eq_neg_one_of_isFusionTriple`: the parameters of the orthogonal
  label set at equal rank and level have `r² = -1`;
* `TensorCat.OrthogonalLevel.isBraidedEquivalent_component_one_revBraided`: in a categorification
  labelled by the completed label set the even part is braided equivalent to its reverse.
-/

open CategoryTheory MonoidalCategory TubaWenzl

namespace TensorCat.OrthogonalLevel

universe w v u

/-- The fusion triples of the orthogonal label set at equal rank and level have `r² = -1`. -/
theorem sq_eq_neg_one_of_isFusionTriple {N : ℕ} (hN : 3 ≤ N) {q r γ : ℂ}
    (h : IsFusionTriple (labelSet true true N N) q r γ) : r ^ 2 = -1 := by
  have key : ∀ q r : ℂ, IsFusionParameter (labelSet true true N N) q r → r ^ 2 = -1 := by
    intro q r h
    obtain ⟨l, hl, hb, hb'⟩ := exists_bounds_of_isFusionParameter hN hN h
    have hl2 : l = 2 * (N - 1) := by
      rw [order_eq_exponent_add hl hb hb', ← two_mul]
      rfl
    subst hl2
    have hq : (q ^ 2) ^ (N - 1) = -1 := by
      have h2 := hl.pow (by omega) (mul_comm 2 (N - 1))
      exact h2.eq_neg_one_of_two_right
    rcases hb.eq_pow.2.2.1 with hr | hr
    · rw [hr, ← hq, ← pow_mul, ← pow_mul, mul_comm]; rfl
    · rw [hr, neg_sq, ← hq, ← pow_mul, ← pow_mul, mul_comm]; rfl
  rcases h.2.2.2.2.2 with hp | hp
  · exact key q r hp
  · simpa using key _ _ hp

/-- **The even part is its own reverse.** -/
theorem isBraidedEquivalent_component_one_revBraided {N : ℕ} (hN : 3 ≤ N) {A : Type w} [Ring A]
    {B : Set A} (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) {X : YoungDiagram → 𝒞.C}
    (hX : IsBoxRuleLabelling (completedLabels N N) X)
    (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C)
    (hγ : ∀ μ ∈ completedLabels N N, γ.component (boxParity μ) (X μ)) :
    IsBraidedEquivalent ℂ (γ.component 1).FullSubcategory
      (RevBraided (γ.component 1).FullSubcategory) := by
  have h3 := forall_card_three_mem_labelSet (o := true) (o' := true) hN hN
  obtain ⟨h₂, h₁₁⟩ := two_mem_labelSet h3
  have hsub : labelSet true true N N ⊆ completedLabels N N :=
    labelSet_true_true N N ▸ orthogonalLabels_subset_completedLabels N N
  have h3' : ∀ μ : YoungDiagram, μ.card = 3 → μ ∈ completedLabels N N :=
    fun μ hμ => hsub (h3 μ hμ)
  obtain ⟨q, r, g, hok, he⟩ := exists_isFusionTriple_of_completedLabels h3 𝒞 X hX
  have hq1 : g * q ≠ -g * q⁻¹ := fun heq => by
    have := 𝒞.isTensor.toIsMultitensor
    refine IsBoxRuleLabelling.eigenvalue_ne ℂ hX (hsub h₂) (hsub h₁₁) (Or.inr (Or.inr
      ⟨h3' _ (by decide), h3' _ (by decide), h3' _ (by decide)⟩)) he ?_
    linear_combination heq
  refine Exists.elim (SymplecticLevel.exists_reversingFunctor_of_transpose
    (isConnectedBelow_completedLabels hN hN) (transpose_preimage_completedLabels N)
    (hsub h₂) (hsub h₁₁) 𝒞 hX γ hγ (sq_eq_neg_one_of_isFusionTriple hN hok) hok.1 hq1 he
    fun 𝒞' X' hX' he' => ?_) fun F ⟨_, _, _, _, hF, hβ, _⟩ =>
      SymplecticLevel.isBraidedEquivalent_component_one_of_functor γ F hF hβ
  exact fusion_equivalence h3 (isConnectedBelow_completedLabels hN hN) hsub
    (exists_reference_completed.{w, v, u} (hasCompletedRules h3) h3) 𝒞 𝒞' hX hX' hok he he'

end TensorCat.OrthogonalLevel
