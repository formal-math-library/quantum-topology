import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Basic
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass

/-!
# The loop of the local model as a braid word

The middle of three points which runs round its neighbours along the four circles of the local
model of a Y-graph is joined to the track of a braid word of a conjugate of the Borromean braid:
a square of a generator is moved linearly to a turn of the middle point round that neighbour.

## Main results

* `Canon.YGraphModel.exists_word_circleLoop`: the word and the family.
-/

noncomputable section

open Set Function Real
open scoped ContDiff commutatorElement

namespace Canon.YGraphModel

open BraidGroup BraidWord StrandSystem

/-- On the way from the difference of two points exchanged twice to a turn round the circle the
difference does not vanish. -/
theorem not_difference_eq_zero {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    ¬ ((1 - u) * (1 - 2 * (smoothTransition (2 * s) - smoothTransition (2 * s - 1))) +
          u * cos (2 * π * smoothTransition s) = 0 ∧
        (1 - u) * (layerBump (2 * s) - layerBump (2 * s - 1)) +
          u * sin (2 * π * smoothTransition s) = 0) := by
  rintro ⟨hX, hY⟩
  rcases le_or_gt s 0 with h₀ | h₀
  · simp [smoothTransition.zero_of_nonpos h₀, smoothTransition.zero_of_nonpos
      (show 2 * s ≤ 0 by linarith), smoothTransition.zero_of_nonpos
      (show 2 * s - 1 ≤ 0 by linarith)] at hX
  rcases le_or_gt 1 s with h₁ | h₁
  · simp [smoothTransition.one_of_one_le h₁, smoothTransition.one_of_one_le
      (show 1 ≤ 2 * s by linarith), smoothTransition.one_of_one_le
      (show 1 ≤ 2 * s - 1 by linarith)] at hX
  have hn := smoothTransition.nonneg s
  have hl := smoothTransition.le_one s
  have turn : u ≠ 1 := by
    rintro rfl
    nlinarith [sin_sq_add_cos_sq (2 * π * smoothTransition s)]
  have hv : 0 < 1 - u := sub_pos.2 (lt_of_le_of_ne hu.2 turn)
  rcases lt_trichotomy s (1 / 2) with h | h | h
  · rw [layerBump_outside (Or.inl (show 2 * s - 1 ≤ 0 by linarith)), sub_zero] at hY
    have hs : 0 ≤ sin (2 * π * smoothTransition s) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [smoothTransition_lt_half h, pi_pos])
    nlinarith [mul_pos hv (layerBump_pos (show 0 < 2 * s by linarith) (by linarith)),
      mul_nonneg hu.1 hs]
  · subst h
    rw [show cos (2 * π * smoothTransition (1 / 2)) = -1 by
      rw [smoothTransition_half, show 2 * π * (1 / 2) = π by ring, cos_pi]] at hX
    norm_num at hX
    linarith
  · have hT : 1 / 2 ≤ smoothTransition s :=
      smoothTransition_half ▸ smoothTransition.monotone h.le
    rw [layerBump_outside (Or.inr (show 1 ≤ 2 * s by linarith)), zero_sub] at hY
    have hs : sin (2 * π * smoothTransition s) ≤ 0 := by
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    nlinarith [mul_pos hv (layerBump_pos (show 0 < 2 * s - 1 by linarith) (by linarith)),
      mul_nonpos_of_nonneg_of_nonpos hu.1 hs]

/-- The square of a generator moves linearly, keeping the points apart, to the turn of the middle
point round that neighbour. -/
theorem injective_square (i : Fin (3 - 1)) (b : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    Injective fun q => (1 - u) • (BraidWord.track [(i, b), (i, b)]).point q (2 * s) +
      u • middlePoint (turnLoop (if (i : ℕ) = 0 then 1 else 3) (if b then 1 else -1)) q s := by
  have key := not_difference_eq_zero hu s
  have hP₀ : smoothTransition (2 * s - 1) ≤ smoothTransition (2 * s) :=
    smoothTransition.monotone (by linarith)
  have hP₁ : smoothTransition (2 * s) - smoothTransition (2 * s - 1) ≤ 1 := by
    linarith [smoothTransition.le_one (2 * s), smoothTransition.nonneg (2 * s - 1)]
  have hC := neg_one_le_cos (2 * π * smoothTransition s)
  have hC' := cos_le_one (2 * π * smoothTransition s)
  obtain ⟨hu₀, hu₁⟩ := hu
  intro p q h
  fin_cases i <;> cases b <;> fin_cases p <;> fin_cases q <;> first
    | rfl
    | (exfalso
       simp [BraidWord.track, strandX, strandY, BraidGroup.left, BraidGroup.right,
        Equiv.swap_apply_def, middlePoint, turnLoop, base] at h
       first
        | exact key ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
        | nlinarith [h.1, h.2])

/-- The word of the four turns. -/
def loopWord : BraidWord 3 :=
  [(1, true), (1, true), (0, false), (0, false), (1, false), (1, false), (0, true), (0, true)]

/-- The loop of the middle point is joined by a family to the track of a word of a conjugate of
the Borromean braid or of its inverse. -/
theorem exists_word_circleLoop : ∃ (J : BraidWord 3) (g : BraidGroup 3)
    (H : ℝ → Fin 3 → ℝ → ℝ × ℝ),
    (ofWord J = g * borromeanBraid 3 * g⁻¹ ∨ ofWord J = g * (borromeanBraid 3)⁻¹ * g⁻¹) ∧
      (∀ p, ContDiff ℝ ∞ fun x : ℝ × ℝ => H x.1 p x.2) ∧
      (∀ u p t, t ≤ 0 → H u p t = base p) ∧ (∀ u p t, 1 ≤ t → H u p t = base p) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Injective fun p => H u p t) ∧
      (∀ p t, H 0 p t = (BraidWord.track J).point p (t * J.length)) ∧
      H 1 = middlePoint circleLoop := by
  set W : Fin (3 - 1) → Bool → BraidWord 3 := fun i b => [(i, b), (i, b)]
  have hw : loopWord = W 1 true ++ (W 0 false ++ (W 1 false ++ W 0 true)) := rfl
  have hperm : ∀ i b, (BraidWord.track (W i b)).perm = 1 := by
    intro i b
    cases b <;> simp [BraidWord.track, W, BraidGroup.ofWord, toPerm_σ]
  have hpt : ∀ p τ, (BraidWord.track loopWord).point p τ = (BraidWord.track (W 1 true)).point p τ +
      (BraidWord.track (W 0 false)).point p (τ - 2) +
      (BraidWord.track (W 1 false)).point p (τ - 4) +
      (BraidWord.track (W 0 true)).point p (τ - 6) - (3 : ℝ) • base p := by
    intro p τ
    simp only [hw, BraidWord.track_append_point, Track.appendAt, hperm, Equiv.Perm.one_apply]
    norm_num [W, sub_sub]
    module
  have hperm₄ : ((BraidWord.track loopWord).perm = 1) := by
    simp only [hw, BraidWord.track_append_perm, hperm, mul_one]
  refine ⟨loopWord, ((natGen 3 0) ^ 2)⁻¹,
    fun u p t => (1 - u) • (BraidWord.track loopWord).point p (t * (loopWord.length : ℝ)) +
      u • middlePoint circleLoop p t, Or.inl ?_, fun p => ?_, fun u p t ht => ?_,
    fun u p t ht => ?_, fun u hu t => ?_, fun p t => by simp, by simp⟩
  · simp only [borromeanBraid, commutatorElement_def, loopWord, natGen, pow_two]
    simp [ofWord, mul_assoc]
  · have hm : ContDiff ℝ ∞ fun t => middlePoint circleLoop p t := by
      unfold middlePoint
      split_ifs
      · exact contDiff_circleLoop
      · exact contDiff_const
    exact ((contDiff_const.sub contDiff_fst).smul
      (((BraidWord.track loopWord).contDiff p).comp (contDiff_snd.mul contDiff_const))).add
      (contDiff_fst.smul (hm.comp contDiff_snd))
  · beta_reduce
    rw [(BraidWord.track loopWord).before p _ (mul_nonpos_of_nonpos_of_nonneg ht (Nat.cast_nonneg
        _))]
    fin_cases p <;> simp [middlePoint, circleLoop_of_le_zero ht, base] <;> ring
  · beta_reduce
    have hle : (BraidWord.track loopWord).len ≤ t * (loopWord.length : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) ht
    rw [(BraidWord.track loopWord).after p _ hle, hperm₄]
    fin_cases p <;> simp [middlePoint, circleLoop_of_one_le ht, base] <;> ring
  · have hb : ∀ i b p (τ : ℝ), τ ≤ 0 → (BraidWord.track (W i b)).point p τ = base p :=
      fun i b p τ => (BraidWord.track (W i b)).before p τ
    have ha : ∀ i b p (τ : ℝ), 2 ≤ τ → (BraidWord.track (W i b)).point p τ = base p := by
      intro i b p τ hτ
      rw [(BraidWord.track (W i b)).after p τ (by simpa [BraidWord.track, W] using hτ), hperm,
        Equiv.Perm.one_apply]
    have hmid : ∀ p, middlePoint circleLoop p t = middlePoint (turnLoop 3 (1 : ℤ)) p (4 * t) +
        middlePoint (turnLoop 1 (-1 : ℤ)) p (4 * t - 1) +
        middlePoint (turnLoop 3 (-1 : ℤ)) p (4 * t - 2) +
        middlePoint (turnLoop 1 (1 : ℤ)) p (4 * t - 3) - (3 : ℝ) • base p := by
      intro p
      unfold middlePoint
      split_ifs with hp
      · subst hp
        norm_num [circleLoop, base]
      · module
    have hm₀ : ∀ c (k : ℤ) p (s : ℝ), s ≤ 0 → middlePoint (turnLoop c k) p s = base p := by
      intro c k p s hs
      fin_cases p <;> norm_num [middlePoint, turnLoop_of_le_zero c _ hs, base]
    have hm₁ : ∀ c (k : ℤ) p (s : ℝ), 1 ≤ s → middlePoint (turnLoop c k) p s = base p := by
      intro c k p s hs
      fin_cases p <;> norm_num [middlePoint, turnLoop_of_one_le c k hs, base]
    simp only [hpt, hmid, show (loopWord.length : ℝ) = 8 by norm_num [loopWord]]
    rcases le_or_gt (4 * t) 1 with h | h
    · convert injective_square 1 true hu (4 * t) using 1
      funext p
      rw [hb 0 false p _ (by linarith), hb 1 false p _ (by linarith), hb 0 true p _ (by linarith),
        hm₀ 1 (-1) p _ (by linarith), hm₀ 3 (-1) p _ (by linarith), hm₀ 1 1 p _ (by linarith),
        show t * 8 = 2 * (4 * t) by ring]
      norm_num [W]
      module
    rcases le_or_gt (4 * t) 2 with h' | h'
    · convert injective_square 0 false hu (4 * t - 1) using 1
      funext p
      rw [ha 1 true p _ (by linarith), hb 1 false p _ (by linarith), hb 0 true p _ (by linarith),
        hm₁ 3 1 p _ (by linarith), hm₀ 3 (-1) p _ (by linarith), hm₀ 1 1 p _ (by linarith),
        show t * 8 - 2 = 2 * (4 * t - 1) by ring]
      norm_num [W]
      module
    rcases le_or_gt (4 * t) 3 with h'' | h''
    · convert injective_square 1 false hu (4 * t - 2) using 1
      funext p
      rw [ha 1 true p _ (by linarith), ha 0 false p _ (by linarith), hb 0 true p _ (by linarith),
        hm₁ 3 1 p _ (by linarith), hm₁ 1 (-1) p _ (by linarith), hm₀ 1 1 p _ (by linarith),
        show t * 8 - 4 = 2 * (4 * t - 2) by ring]
      norm_num [W]
      module
    · convert injective_square 0 true hu (4 * t - 3) using 1
      funext p
      rw [ha 1 true p _ (by linarith), ha 0 false p _ (by linarith), ha 1 false p _ (by linarith),
        hm₁ 3 1 p _ (by linarith), hm₁ 1 (-1) p _ (by linarith), hm₁ 3 (-1) p _ (by linarith),
        show t * 8 - 6 = 2 * (4 * t - 3) by ring]
      norm_num [W]
      module

end Canon.YGraphModel
