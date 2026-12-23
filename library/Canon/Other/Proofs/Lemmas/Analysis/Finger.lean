import Canon.Other.Proofs.Lemmas.Analysis.AxisSqueeze
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Topology.Order.IntermediateValue

/-!
# A finger pushed along the axis and spread over a profile

An arc that crosses the first axis as a graph over a short interval of the second one is moved by
an embedding family of the plane, supported near the part of the axis to the right of it, so that
beyond a given level it is exactly the graph of a given profile, and the axis is kept.

## Main results

* `Canon.exists_finger`
-/

noncomputable section

open Set Function Real
open scoped ContDiff

namespace Canon

/-- The weight of a centred bump: `1` up to `r` and `0` from `R` on. -/
lemma exists_evenWeight {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ t, χ t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, |t| ≤ r → χ t = 1) ∧
      ∀ t, R ≤ |t| → χ t = 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨r, R, hr, hR⟩
  exact ⟨b, b.contDiff, fun t => ⟨b.nonneg, b.le_one⟩,
    fun t ht => b.one_of_mem_closedBall (by simpa using ht),
    fun t ht => b.zero_of_le_dist (by simpa using ht)⟩

/-- A function with the values of `f` on a centred interval, taken only there. -/
lemma exists_clamp {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {r R : ℝ} (hr : 0 < r) (hR : r < R) :
    ∃ f' : ℝ → ℝ, ContDiff ℝ ∞ f' ∧ (∀ t, |t| ≤ r → f' t = f t) ∧
      ∀ t, ∃ u, |u| ≤ R ∧ f' t = f u := by
  obtain ⟨χ, hχ, hχ01, hχ1, hχ0⟩ := exists_evenWeight hr hR
  refine ⟨fun t => f (t * χ t), hf.comp (contDiff_id.mul hχ), fun t ht => by simp [hχ1 t ht],
    fun t => ⟨t * χ t, ?_, rfl⟩⟩
  rcases le_or_gt R |t| with h | h
  · simp [hχ0 t h, (hr.trans hR).le]
  · rw [abs_mul, abs_of_nonneg (hχ01 t).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hχ01 t).2).trans h.le

/-- An increasing function that fixes zero and the far points and stretches a short interval
about zero beyond a given one. -/
lemma exists_spread {w Y : ℝ} (hw : 0 < w) (hY : 0 < Y) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ g 0 = 0 ∧ g (-w) < -Y ∧ Y < g w ∧
      ∀ t, w + Y + 3 ≤ |t| → g t = t := by
  obtain ⟨p, hp, hpd, hpfix, hpm⟩ := exists_increasing_squeeze (l := w / 2) (l' := w)
    (m := w + Y + 1) (r' := w + Y + 1) (r := w + Y + 2) (δ := 1) (half_lt_self hw) (by linarith)
    le_rfl (by linarith) one_pos
  have hpw : Y < p w := by
    have := abs_lt.1 (hpm w ⟨le_rfl, by linarith⟩)
    linarith
  have hfix : ∀ t, t ≤ w / 2 → p t = t := fun t ht => hpfix t fun h => absurd h.1 ht.not_gt
  have hn : ∀ t, HasDerivAt (fun t => -p (-t)) (deriv p (-t)) t := fun t => by
    simpa using (((hp.differentiable (by simp) (-t)).hasDerivAt).comp t (hasDerivAt_neg t)).fun_neg
  refine ⟨fun t => p (-p (-t)), hp.comp (hp.comp contDiff_neg).neg, fun t => ?_, ?_, ?_, ?_,
    fun t ht => ?_⟩
  · rw [show (fun t => p (-p (-t))) = p ∘ fun t => -p (-t) from rfl,
      deriv_comp t (hp.differentiable (by simp) _) (hn t).differentiableAt, (hn t).deriv]
    exact mul_pos (hpd _) (hpd _)
  · simp [hfix 0 (by linarith)]
  · show p (-p (- -w)) < -Y
    rw [neg_neg, hfix _ (by linarith)]
    linarith
  · show Y < p (-p (-w))
    rwa [hfix (-w) (by linarith), neg_neg]
  · show p (-p (-t)) = t
    rcases le_abs.1 ht with h | h
    · rw [hfix (-t) (by linarith), neg_neg, hpfix t fun h' => by linarith [h'.2]]
    · rw [hpfix (-t) fun h' => by linarith [h'.2], neg_neg, hfix t (by linarith)]

/-- **The finger.** A graph over a short interval of the second axis, left of zero, becomes beyond
the level `X₄` exactly the graph of the profile `c` by a family of embeddings that keeps the
axis and is supported in a box to the right of the graph, thin up to zero. -/
theorem exists_finger {f c : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : ContDiff ℝ ∞ c)
    {ε a₀ a a₁ X₁ X₄ Y₄ Y₅ : ℝ} (hε : 0 < ε) (ha₀ : a₀ < a)
    (hfm : ∀ Y, |Y| ≤ ε → f Y ∈ Icc a a₁) (ha₁ : a₁ < 0) (hX₁ : 0 < X₁) (h14 : X₁ < X₄)
    (hY₄ : 0 < Y₄) (h45 : Y₄ < Y₅) (hcge : ∀ Y, |Y| ≤ Y₅ → X₁ ≤ c Y)
    (hcle : ∀ Y, Y₄ < |Y| → c Y ≤ X₄) :
    ∃ (G : ℝ → ℝ × ℝ → ℝ × ℝ) (W X₅ : ℝ), IsEmbeddingFamily G ∧ 0 < W ∧
      (∀ s q, q ∉ Ioo a₀ X₅ ×ˢ Ioo (-W) W → G s q = q) ∧
      (∀ s q, q.1 ≤ 0 → ε ≤ |q.2| → G s q = q) ∧ (∀ s q, (G s q).2 = 0 ↔ q.2 = 0) ∧
      (∀ Y, |Y| ≤ ε → (G 1 (f Y, Y)).1 ≤ X₄ ∨ (G 1 (f Y, Y)).1 = c (G 1 (f Y, Y)).2) ∧
      ∀ Y', X₄ < c Y' → ∃ Y, |Y| ≤ ε ∧ G 1 (f Y, Y) = (c Y', Y') := by
  have ha : a ≤ a₁ := (hfm 0 (by simpa using hε.le)).1.trans (hfm 0 (by simpa using hε.le)).2
  -- the push up to the level `X₁`
  obtain ⟨g₁, hg₁, hg₁d, hg₁fix, hg₁m⟩ := exists_increasing_squeeze (l := a₀) (l' := a)
    (m := X₁ + 1) (r' := X₁ + 1) (r := X₁ + 2) (δ := 1) ha₀ (by linarith) le_rfl (by linarith)
    one_pos
  obtain ⟨χ₁, hχ₁, hχ₁01, hχ₁1, hχ₁0⟩ :=
    exists_evenWeight (show 0 < ε / 3 by positivity) (show ε / 3 < 2 * ε / 3 by linarith)
  obtain ⟨f', hf', hf'eq, hf'val⟩ :=
    exists_clamp hf (show 0 < 2 * ε / 3 by positivity) (show 2 * ε / 3 < ε by linarith)
  have hden₁ : ∀ Y, f' Y < X₁ ∧ X₁ < g₁ (f' Y) := fun Y => by
    obtain ⟨u, hu, e⟩ := hf'val Y
    obtain ⟨h1, h2⟩ := hfm u hu
    rw [e]
    have := abs_lt.1 (hg₁m _ ⟨h1, by linarith⟩)
    constructor <;> linarith
  let θ₁ : ℝ → ℝ := fun Y => χ₁ Y * ((X₁ - f' Y) / (g₁ (f' Y) - f' Y))
  have hθ₁ : ContDiff ℝ ∞ θ₁ := hχ₁.mul ((contDiff_const.sub hf').div ((hg₁.comp hf').sub hf')
    fun Y => by have := hden₁ Y; simp; linarith)
  have hθ₁01 : ∀ Y, θ₁ Y ∈ Icc (0 : ℝ) 1 := fun Y => by
    obtain ⟨h1, h2⟩ := hden₁ Y
    have hd : 0 < g₁ (f' Y) - f' Y := by linarith
    exact ⟨mul_nonneg (hχ₁01 Y).1 (div_nonneg (by linarith) hd.le),
      mul_le_one₀ (hχ₁01 Y).2 (div_nonneg (by linarith) hd.le)
        ((div_le_one hd).2 (by linarith))⟩
  -- the spreading
  obtain ⟨g₂, hg₂, hg₂d, hg₂0, hg₂n, hg₂p, hg₂fix⟩ :=
    exists_spread (w := ε / 3) (by positivity) (hY₄.trans h45)
  obtain ⟨χ₂, hχ₂, hχ₂01, hχ₂1, hχ₂0⟩ :=
    exists_evenWeight (show 0 < X₁ / 8 by positivity) (show X₁ / 8 < X₁ / 4 by linarith)
  let θ₂ : ℝ → ℝ := fun X => χ₂ (X - X₁)
  have hθ₂ : ContDiff ℝ ∞ θ₂ := hχ₂.comp (contDiff_id.sub contDiff_const)
  -- the push onto the profile
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -Y₅) (b := Y₅)).exists_bound_of_continuousOn
    hc.continuous.continuousOn
  have hcB : ∀ Y, |Y| ≤ Y₅ → c Y ≤ B := fun Y hY =>
    (le_abs_self _).trans (hB Y (abs_le.1 hY))
  have hBX : X₁ ≤ B :=
    (hcge 0 (by simpa using (hY₄.trans h45).le)).trans (hcB 0 (by simpa using (hY₄.trans h45).le))
  obtain ⟨g₃, hg₃, hg₃d, hg₃fix, hg₃m⟩ := exists_increasing_squeeze (l := 7 * X₁ / 8) (l' := X₁)
    (m := B + 1) (r' := B + 1) (r := B + 2) (δ := 1) (by linarith) (by linarith) le_rfl
    (by linarith) one_pos
  have hg₃B : B < g₃ X₁ := by
    have := abs_lt.1 (hg₃m X₁ ⟨le_rfl, by linarith⟩); linarith
  obtain ⟨χ₃, hχ₃, hχ₃01, hχ₃1, hχ₃0⟩ :=
    exists_evenWeight hY₄ (show Y₄ < (Y₄ + Y₅) / 2 by linarith)
  obtain ⟨c', hc', hc'eq, hc'val⟩ :=
    exists_clamp hc (show 0 < (Y₄ + Y₅) / 2 by linarith) (show (Y₄ + Y₅) / 2 < Y₅ by linarith)
  let θ₃ : ℝ → ℝ := fun Y => χ₃ Y * ((c' Y - X₁) / (g₃ X₁ - X₁))
  have hθ₃ : ContDiff ℝ ∞ θ₃ := hχ₃.mul ((hc'.sub contDiff_const).div_const _)
  have hθ₃01 : ∀ Y, θ₃ Y ∈ Icc (0 : ℝ) 1 := fun Y => by
    obtain ⟨u, hu, e⟩ := hc'val Y
    have h1 := hcge u hu
    have h2 := hcB u hu
    have hd : 0 < g₃ X₁ - X₁ := by linarith
    exact ⟨mul_nonneg (hχ₃01 Y).1 (div_nonneg (by linarith [e]) hd.le),
      mul_le_one₀ (hχ₃01 Y).2 (div_nonneg (by linarith [e]) hd.le)
        ((div_le_one hd).2 (by linarith [e]))⟩
  have e₁ := isEmbeddingFamily_squeezeFst hg₁ hg₁d hθ₁ hθ₁01
  have e₂ := isEmbeddingFamily_squeezeSnd hg₂ hg₂d hθ₂ fun X => hχ₂01 _
  have e₃ := isEmbeddingFamily_squeezeFst hg₃ hg₃d hθ₃ hθ₃01
  let G : ℝ → ℝ × ℝ → ℝ × ℝ := fun s => squeezeFst g₃ θ₃ s ∘ squeezeSnd g₂ θ₂ s ∘ squeezeFst g₁ θ₁ s
  set W := ε + Y₅ + 4 with hWdef
  set X₅ := X₁ + B + 3 with hX₅def
  have hcomb : ∀ s q, squeezeFst g₁ θ₁ s q = q → squeezeSnd g₂ θ₂ s q = q →
      squeezeFst g₃ θ₃ s q = q → G s q = q := fun s q h1 h2 h3 => by
    simp only [G, comp_apply, h1, h2, h3]
  refine ⟨G, W, X₅, e₃.comp (e₂.comp e₁), by linarith, fun s q hq => ?_, fun s q h1 h2 => ?_,
    fun s q => ?_, fun Y hY => ?_, fun Y' hY' => ?_⟩
  · rw [mem_prod, not_and_or, mem_Ioo, mem_Ioo, not_and_or, not_and_or] at hq
    push Not at hq
    refine hcomb s q (squeezeFst_fix s ?_) (squeezeSnd_fix s ?_) (squeezeFst_fix s ?_)
    · rcases hq with h | h
      · exact .inr (hg₁fix _ fun hh => by rcases h with h | h <;> linarith [hh.1, hh.2])
      · exact .inl (by
          show χ₁ q.2 * _ = 0
          rw [hχ₁0 _ (le_abs.2 (by rcases h with h | h <;> [right; left] <;> linarith)), zero_mul])
    · rcases hq with h | h
      · exact .inl (hχ₂0 _ (le_abs.2 (by rcases h with h | h <;> [right; left] <;> linarith)))
      · exact .inr (hg₂fix _ (le_abs.2 (by rcases h with h | h <;> [right; left] <;> linarith)))
    · rcases hq with h | h
      · exact .inr (hg₃fix _ fun hh => by rcases h with h | h <;> linarith [hh.1, hh.2])
      · exact .inl (by
          show χ₃ q.2 * _ = 0
          rw [hχ₃0 _ (le_abs.2 (by rcases h with h | h <;> [right; left] <;> linarith)), zero_mul])
  · refine hcomb s q (squeezeFst_fix s (.inl ?_))
      (squeezeSnd_fix s (.inl (hχ₂0 _ (le_abs.2 (.inr (by linarith))))))
      (squeezeFst_fix s (.inr (hg₃fix _ fun hh => by linarith [hh.1])))
    show χ₁ q.2 * _ = 0
    rw [hχ₁0 _ (by linarith), zero_mul]
  · show (squeezeSnd g₂ θ₂ s (squeezeFst g₁ θ₁ s q)).2 = 0 ↔ _
    rw [squeezeSnd_snd_eq_zero hg₂ hg₂d hθ₂ (fun X => hχ₂01 _) hg₂0]
    rfl
  · obtain ⟨hfa, hfb⟩ := hfm Y hY
    set u := f Y + χ₁ Y * (X₁ - f Y) with hu
    have h1 : squeezeFst g₁ θ₁ 1 (f Y, Y) = (u, Y) := by
      rw [squeezeFst_one]
      rcases le_or_gt |Y| (2 * ε / 3) with h | h
      · have hd := hden₁ Y
        rw [hf'eq Y h] at hd
        have hd' : g₁ (f Y) - f Y ≠ 0 := by linarith
        simp only [θ₁, hf'eq Y h, mul_assoc, div_mul_cancel₀ _ hd', hu]
      · simp [θ₁, hu, hχ₁0 Y h.le]
    have huX : u ≤ X₁ := by
      have h0 : 0 ≤ (1 - χ₁ Y) * (X₁ - f Y) :=
        mul_nonneg (by linarith [(hχ₁01 Y).2]) (by linarith)
      rw [hu]; linarith
    set Y' := Y + θ₂ u * (g₂ Y - Y) with hY'
    have hG : G 1 (f Y, Y) = (u + θ₃ Y' * (g₃ u - u), Y') := by
      simp only [G, comp_apply, h1, squeezeSnd_one, squeezeFst_one, ← hY']
    rw [hG]
    rcases le_or_gt u (7 * X₁ / 8) with h | h
    · left
      simp only [hg₃fix u fun hh => hh.1.not_ge h, sub_self, mul_zero, add_zero]
      linarith
    have hθu : θ₂ u = 1 := hχ₂1 _ (abs_le.2 ⟨by linarith, by linarith⟩)
    have hY'g : Y' = g₂ Y := by rw [hY', hθu]; ring
    have hmono : StrictMono g₂ := strictMono_of_deriv_pos hg₂d
    rcases le_or_gt |Y| (ε / 3) with hs | hs
    · have huX₁ : u = X₁ := by rw [hu, hχ₁1 Y hs]; ring
      have hd : g₃ X₁ - X₁ ≠ 0 := by linarith
      have hval : u + θ₃ Y' * (g₃ u - u) = X₁ + χ₃ Y' * (c' Y' - X₁) := by
        simp only [θ₃, huX₁, mul_assoc, div_mul_cancel₀ _ hd]
      rw [hval]
      rcases le_or_gt |Y'| Y₄ with h4 | h4
      · right
        show X₁ + χ₃ Y' * (c' Y' - X₁) = c Y'
        rw [hχ₃1 _ h4, hc'eq Y' (by linarith)]; ring
      · left
        show X₁ + χ₃ Y' * (c' Y' - X₁) ≤ X₄
        rcases le_or_gt ((Y₄ + Y₅) / 2) |Y'| with h5 | h5
        · rw [hχ₃0 _ h5, zero_mul]; linarith
        · rw [hc'eq Y' h5.le]
          nlinarith [(hχ₃01 Y').1, (hχ₃01 Y').2, hcle Y' h4]
    · left
      have h5 : Y₅ < |Y'| := by
        rw [hY'g]
        rcases lt_abs.1 hs with h' | h'
        · exact lt_abs.2 (.inl (hg₂p.trans (hmono h')))
        · exact lt_abs.2 (.inr (by linarith [hmono (show Y < -(ε / 3) by linarith)]))
      show u + θ₃ Y' * (g₃ u - u) ≤ X₄
      simp only [θ₃, hχ₃0 Y' (by linarith), zero_mul, add_zero]
      linarith
  · have h4 : |Y'| ≤ Y₄ := not_lt.1 fun h => (hcle Y' h).not_gt hY'
    obtain ⟨Y, hYm, hYe⟩ := intermediate_value_Icc (show -(ε / 3) ≤ ε / 3 by linarith)
      hg₂.continuous.continuousOn (show Y' ∈ Icc (g₂ (-(ε / 3))) (g₂ (ε / 3)) from
        ⟨by linarith [(abs_le.1 h4).1], by linarith [(abs_le.1 h4).2]⟩)
    have hY3 : |Y| ≤ ε / 3 := abs_le.2 hYm
    refine ⟨Y, hY3.trans (by linarith), ?_⟩
    have hd := hden₁ Y
    rw [hf'eq Y (by linarith)] at hd
    have hd' : g₁ (f Y) - f Y ≠ 0 := by linarith
    have h1 : squeezeFst g₁ θ₁ 1 (f Y, Y) = (X₁, Y) := by
      simp [squeezeFst_one, θ₁, hχ₁1 Y hY3, hf'eq Y (by linarith), div_mul_cancel₀ _ hd']
    have hd3 : g₃ X₁ - X₁ ≠ 0 := by linarith
    simp [G, h1, squeezeSnd_one, squeezeFst_one, θ₂, hχ₂1 0 (by simp; positivity), hYe, θ₃,
      hχ₃1 Y' h4, hc'eq Y' (show |Y'| ≤ (Y₄ + Y₅) / 2 by linarith), div_mul_cancel₀ _ hd3]

end Canon

end
