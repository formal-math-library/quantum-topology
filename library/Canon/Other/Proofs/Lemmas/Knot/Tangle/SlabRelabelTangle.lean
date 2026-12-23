import Canon.Other.Proofs.Lemmas.Knot.Tangle.FramedMotion
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabRelabel
import Canon.Other.Proofs.Lemmas.Knot.TangleReidemeister.ImageEq

/-!
# Points and turns of renumbered and reversed components

The tangle of a renumbered and reversed straight band has the points of that of the band, and the
turns of a field against the blackboard field do not depend on the numbering or the directions of
the components.
-/

noncomputable section

open scoped Real ComplexConjugate
open Set Complex Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Reversing a loop and reflecting it in the imaginary axis keeps its winding. -/
lemma HasLogShift.neg_conj_comp_sub {f : ℝ → ℂ} {k : ℤ} (h : HasLogShift f k) (a : ℝ) :
    HasLogShift (fun t => -conj (f (a - t))) k := by
  obtain ⟨θ, hθ, eθ, pθ⟩ := h
  refine ⟨fun t => conj (θ (a - t)) + π * I, (continuous_conj.comp (hθ.comp (by fun_prop))).add
    continuous_const, fun t => ?_, fun t => ?_⟩
  · rw [exp_add, exp_conj, eθ, exp_pi_mul_I]
    ring
  · have := congrArg conj (pθ (a - (t + 1)))
    rw [show a - (t + 1) + 1 = a - t by ring] at this
    simp only [map_add, map_mul, map_intCast, map_ofNat, conj_ofReal, conj_I] at this
    linear_combination -this

/-- Reversing the velocity reflects the normal coordinate in the imaginary axis. -/
lemma frontNormalCoord_neg (v w : E) : frontNormalCoord (-v) w = -conj (frontNormalCoord v w) := by
  simp only [frontNormalCoord, map_div₀, conj_ofReal, PiLp.neg_apply, neg_sq, ← neg_div]
  congr 1
  apply Complex.ext <;> simp <;> ring

namespace Tangle

variable {n m n' m' : ℕ} {T : Tangle n m} {T' : Tangle n' m'}

/-- The turns do not depend on the numbering or the directions of the components. -/
theorem HasTurns.relabel (σ : Fin T.numArcs ≃ Fin T'.numArcs)
    (τ : Fin T.numCircles ≃ Fin T'.numCircles) (r : Fin T.numArcs → Bool)
    (r' : Fin T.numCircles → Bool) {γ W : T'.Component → ℝ → E} {F : ℤ} (h : HasTurns γ W F) :
    HasTurns (T := T) (relabelCurve σ τ r r' γ) (relabelCurve σ τ r r' W) F := by
  obtain ⟨f, hf, rfl⟩ := h
  refine ⟨fun c => f (c.map σ τ), fun c => ?_, (σ.sumCongr τ).sum_comp f⟩
  rcases c with i | i
  · show HasLogShift _ (f (.inl (σ i)))
    cases hr : r i
    · have e : ∀ δ : T'.Component → ℝ → E, relabelCurve σ τ r r' δ (.inl i) = δ (.inl (σ i)) :=
        fun δ => funext fun u => by simp [relabelCurve, relabelTime, hr]
      rw [show turnLoop (T := T) (relabelCurve σ τ r r' γ) (relabelCurve σ τ r r' W) (.inl i) =
        turnLoop γ W (.inl (σ i)) from funext fun t => by simp only [turnLoop, e]]
      exact hf _
    · have e : ∀ δ : T'.Component → ℝ → E,
          relabelCurve σ τ r r' δ (.inl i) = fun u => δ (.inl (σ i)) (1 - u) :=
        fun δ => funext fun u => by simp [relabelCurve, relabelTime, hr]
      convert (hf (.inl (σ i))).neg_conj_comp_sub (1 / 2) using 2 with t
      simp only [turnLoop, e, deriv_comp_const_sub, frontNormalCoord_neg]
      have h0 := Int.fract_nonneg t
      have h1 := Int.fract_lt_one t
      by_cases hle : Int.fract t ≤ 1 / 2
      · have e : Int.fract (1 / 2 - t) = 1 / 2 - Int.fract t :=
          Int.fract_eq_iff.2 ⟨by linarith, by linarith, -⌊t⌋, by
            rw [← Int.self_sub_floor]; push_cast; ring⟩
        rw [if_pos hle, if_pos (by rw [e]; linarith), e,
          show 2 * (1 / 2 - Int.fract t) = 1 - 2 * Int.fract t by ring]
      · have e : Int.fract (1 / 2 - t) = 3 / 2 - Int.fract t :=
          Int.fract_eq_iff.2 ⟨by linarith, by linarith, -⌊t⌋ - 1, by
            rw [← Int.self_sub_floor]; push_cast; ring⟩
        rw [if_neg hle, if_neg (by rw [e]; linarith), conj_I, neg_neg]
  · show HasLogShift _ (f (.inr (τ i)))
    cases hr : r' i
    · have e : ∀ δ : T'.Component → ℝ → E, relabelCurve σ τ r r' δ (.inr i) = δ (.inr (τ i)) :=
        fun δ => funext fun u => by simp [relabelCurve, relabelTime, hr]
      rw [show turnLoop (T := T) (relabelCurve σ τ r r' γ) (relabelCurve σ τ r r' W) (.inr i) =
        turnLoop γ W (.inr (τ i)) from funext fun t => by simp only [turnLoop, e]]
      exact hf _
    · have e : ∀ δ : T'.Component → ℝ → E,
          relabelCurve σ τ r r' δ (.inr i) = fun u => δ (.inr (τ i)) (-u) :=
        fun δ => funext fun u => by simp [relabelCurve, relabelTime, hr]
      convert (hf (.inr (τ i))).neg_conj_comp_sub 0 using 2 with t
      simp only [turnLoop, e, deriv_comp_neg, frontNormalCoord_neg, zero_sub]

end Tangle

/-- A renumbered and reversed straight band draws the same points. -/
theorem IsStraightBand.image_tangle_relabel {n m a l a' l' : ℕ} {σ : Fin a ≃ Fin a'}
    {τ : Fin l ≃ Fin l'} {r : Fin a → Bool} {r' : Fin l → Bool}
    {e : Fin a' × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a' ⊕ Fin l' → ℝ → E}
    (h : IsStraightBand e γ W) :
    (h.relabel (σ := σ) (τ := τ) (r := r) (r' := r')).tangle.image = h.tangle.image := by
  simp only [Tangle.image_eq_iUnion_Icc]
  refine Eq.trans (iUnion_congr fun c => ?_)
    ((σ.sumCongr τ).surjective.iUnion_comp fun c => h.tangle.curve c '' Icc 0 1)
  rcases c with (i : Fin a) | (i : Fin l)
  · show relabelCurve σ τ r r' γ (.inl i) '' Icc 0 1 = γ (.inl (σ i)) '' Icc 0 1
    cases hr : r i
    · rw [show relabelCurve σ τ r r' γ (.inl i) = γ (.inl (σ i)) from
        funext fun t => by simp [relabelCurve, relabelTime, hr]]
    · rw [show relabelCurve σ τ r r' γ (.inl i) = γ (.inl (σ i)) ∘ fun t : ℝ => 1 - t from
        funext fun t => by simp [relabelCurve, relabelTime, hr], image_comp, image_const_sub_Icc]
      norm_num
  · show (h.relabel (σ := σ) (τ := τ) (r := r) (r' := r')).tangle.circle i '' Icc 0 1 =
      h.tangle.circle (τ i) '' Icc 0 1
    refine Eq.trans (Eq.trans (Tangle.range_circle _).symm ?_) (Tangle.range_circle _)
    show range (relabelCurve σ τ r r' γ (.inr i)) = range (γ (.inr (τ i)))
    cases hr : r' i
    · exact congrArg range (funext fun t => by simp [relabelCurve, relabelTime, hr])
    · rw [show relabelCurve σ τ r r' γ (.inr i) = γ (.inr (τ i)) ∘ fun t : ℝ => -t from
        funext fun t => by simp [relabelCurve, relabelTime, hr], neg_surjective.range_comp]

end Canon
