/-
Bounds for the quarter turn about the lines behind the pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedStrip

/-!
# The turn of the lines behind the pages

Behind the pages of an aligned field the circles are squeezed. The quarter turn about the lines
takes `1` to a number whose imaginary part decreases like `exp (-2 t / μ)`, until the lines come to
the neck of a small handle.

## Main results

* `SeibergWitten.HeegaardPlug.exists_im_turn_mem_Icc` and
  `SeibergWitten.HeegaardPlug.exists_turn_bounds`: the bounds.
-/

open Complex HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Continuous positive functions on compact sets are between two positive constants. -/
private theorem exists_mem_Icc {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {f : X → ℝ} (hf : ContinuousOn f K) (h0 : ∀ x ∈ K, 0 < f x) :
    ∃ c > 0, ∃ C, ∀ x ∈ K, f x ∈ Icc c C := by
  obtain ⟨c, hc, h1⟩ := hK.exists_forall_le' hf h0
  obtain ⟨C, h2⟩ := hK.exists_bound_of_continuousOn hf
  exact ⟨c, hc, C, fun x hx => ⟨h1 x hx, (le_abs_self _).trans (h2 x hx)⟩⟩

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}

/-- The turns of a collar, until the time one. -/
private theorem IsSqueeze.exists_im_mem_Icc {P : ℂ → S} {ν : ℂ × ℝ → ℂ} {δ₀ δ' : ℝ} (hw : 0 < w)
    (hδ' : δ' < δ₀) (hν : IsSqueeze w δ₀ P ν) (hP : ∀ z : ℂ, |z.im| < δ₀ →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) :
    ∃ c > 0, ∃ C, ∀ p : ℂ × ℝ, |p.1.im| ≤ δ' → p.2 ≤ 1 → (ν p).im ∈ Icc c C := by
  have hK := ((isCompact_Icc (a := 0) (b := w)).reProdIm (isCompact_Icc (a := -δ')
    (b := δ'))).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  obtain ⟨c, hc, C, h⟩ := exists_mem_Icc hK (f := fun p => (ν p).im)
    (continuous_im.comp_continuousOn (hν.contDiffOn.continuousOn.mono fun p hp =>
      ⟨(abs_le.2 hp.1.2).trans_lt hδ', mem_univ _⟩))
    fun p hp => hν.im_pos p.1 p.2 ((abs_le.2 hp.1.2).trans_lt hδ')
  refine ⟨c, hc, C, fun p hp ht => ?_⟩
  have h1 : ν p = ν (p.1, max p.2 0) := by
    rcases le_total 0 p.2 with h1 | h1
    · rw [max_eq_left h1]
    · rw [max_eq_right h1]
      have h2 := hp.trans_lt hδ'
      refine hP p.1 h2 ?_
      exact (hν.mfderiv_apply p.1 p.2 h2 (by linarith)).trans
        (hν.mfderiv_apply p.1 0 h2 (by norm_num)).symm
  have h2 : Function.Periodic (fun z : ℂ => ν (z, max p.2 0)) w := fun z => hν.add_period z _
  rw [h1, ← h2.sub_int_mul_eq ⌊p.1.re / w⌋]
  have h3 := (le_div_iff₀ hw).1 (Int.floor_le (p.1.re / w))
  have h4 := (div_lt_iff₀ hw).1 (Int.lt_floor_add_one (p.1.re / w))
  refine h _ ⟨⟨⟨?_, ?_⟩, ?_⟩, le_max_right _ _, max_le ht zero_le_one⟩
  · simpa using h3
  · simp only [sub_re, mul_re, intCast_re, ofReal_re, intCast_im, ofReal_im, mul_zero, sub_zero]
    linarith
  · simpa using abs_le.1 hp

/-- **The circles behind the pages** are squeezed like `exp (-2 t / μ)`, until they fit to the
neck. The collars may be wider than the part in which we look at them. -/
theorem exists_im_turn_mem_Icc {δ₀ δ' : ℝ} (hw : 0 < w) (hd : 0 < d) (hδ' : δ' < δ₀)
    (hν : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) (hP : ∀ j, ∀ z : ℂ, |z.im| < δ₀ →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z)) (H : Handle w d) :
    ∃ c₁ > 0, ∃ C₁, ∀ (F : PlugField o ι a b c thin T L) (A : Set M) (ε δ μ B : ℝ), 0 < μ →
      0 < δ → δ ≤ δ₀ → ∀ (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g),
        Real.exp (-2 * N.delay j / μ) ∈ Icc (c₁ * μ ^ 2) (C₁ * μ ^ 2) ∧
        ∀ p : ℂ × ℝ, |p.1.im| ≤ δ' → p.2 < N.delay j →
          (N.turn j p).im ∈ Icc (c₁ * Real.exp (-2 * max p.2 0 / μ))
            (C₁ * Real.exp (-2 * max p.2 0 / μ)) := by
  choose k hk hkν using fun j => (hν j).exists_eq_exp
  choose c₀ hc₀ C₀ h0 using fun j => (hν j).exists_im_mem_Icc hw hδ' (hP j)
  obtain ⟨m, hm, M', h1⟩ := exists_mem_Icc (isCompact_Icc (a := 0) (b := d + 1))
    (f := fun s => (H.stretch s * Real.exp (-s)) ^ 2)
    ((H.contDiff_stretch.continuous.mul (by fun_prop)).pow 2).continuousOn
    fun s _ => pow_pos (mul_pos (H.stretch_pos s) (Real.exp_pos _)) 2
  obtain ⟨q, hq⟩ : ∃ q, q = (H.stretch (d + 1) * Real.exp (-(d + 1))) ^ 2 := ⟨_, rfl⟩
  have hqm : q ∈ Icc m M' := hq ▸ h1 (d + 1) ⟨by linarith, le_rfl⟩
  have hq0 : 0 < q := hm.trans_le hqm.1
  obtain ⟨⟨c₁, hc₁⟩, hc⟩ := Finite.exists_ge fun j => (⟨min (c₀ j) (min (k j * m / q) (q / k j)),
    lt_min (hc₀ j) (lt_min (div_pos (mul_pos (hk j) hm) hq0) (div_pos hq0 (hk j)))⟩ : Ioi (0 : ℝ))
  obtain ⟨C₁, hC⟩ := Finite.exists_le fun j =>
    max (C₀ j * Real.exp 2) (max (k j * M' / q) (q / k j))
  simp only [max_le_iff] at hC
  replace hc (j : Fin g ⊕ Fin g) : c₁ ≤ c₀ j ∧ c₁ ≤ k j * m / q ∧ c₁ ≤ q / k j :=
    (le_min_iff.trans (and_congr_right' le_min_iff)).1 (hc j)
  refine ⟨c₁, hc₁, C₁, fun F A ε δ μ B hμ hδ hδδ N j => ?_⟩
  obtain ⟨c2, c3, c4⟩ := hc j
  obtain ⟨C2, C3, C4⟩ := hC j
  have hexp := N.mul_exp_eq hδ hμ j fun z t hz => hkν j z t (by linarith)
  have h2 : Real.exp (-2 * N.delay j / μ) = q / k j * μ ^ 2 := by
    rw [div_mul_eq_mul_div, eq_div_iff (hk j).ne', mul_comm, mul_div_assoc, hexp, hq]
    ring
  refine ⟨?_, fun p hp ht => ?_⟩
  · rw [h2]
    exact ⟨mul_le_mul_of_nonneg_right c4 (sq_nonneg μ), mul_le_mul_of_nonneg_right C4 (sq_nonneg μ)⟩
  rcases lt_or_ge p.2 μ with h3 | h3
  · rw [show N.turn j p = ν j (p.1, p.2 / μ) from if_pos h3]
    obtain ⟨h4, h5⟩ := h0 j (p.1, p.2 / μ) hp ((div_le_one hμ).2 h3.le)
    have h6 : max p.2 0 / μ ∈ Icc 0 1 :=
      ⟨div_nonneg (le_max_right _ _) hμ.le, (div_le_one hμ).2 (max_le h3.le hμ.le)⟩
    have h7 : Real.exp (-2 * max p.2 0 / μ) ≤ 1 := by
      rw [Real.exp_le_one_iff, mul_div_assoc]
      linarith [h6.1]
    have h8 : 1 ≤ Real.exp 2 * Real.exp (-2 * max p.2 0 / μ) := by
      rw [← Real.exp_add, Real.one_le_exp_iff, mul_div_assoc]
      linarith [h6.2]
    constructor
    · exact (mul_le_of_le_one_right hc₁.le h7).trans (c2.trans h4)
    · refine h5.trans ((le_mul_of_one_le_right ((hc₀ j).le.trans (h4.trans h5)) h8).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right C2 (Real.exp_pos _).le
  · obtain ⟨s, hs⟩ : ∃ s, s = (N.delay j - p.2) / μ := ⟨_, rfl⟩
    have hs0 : 0 ≤ s := hs ▸ div_nonneg (sub_nonneg.2 ht.le) hμ.le
    have h4 : (H.stretch s * Real.exp (-s)) ^ 2 ∈ Icc m M' := by
      rcases le_total s (d + 1) with h4 | h4
      · exact h1 s ⟨hs0, h4⟩
      · rw [H.stretch_eq h4, mul_assoc, ← Real.exp_add, sub_add_eq_add_sub, add_neg_cancel,
          zero_sub, ← hq]
        exact hqm
    have h5 : (N.turn j p).im = k j * (H.stretch s * Real.exp (-s)) ^ 2 / q *
        Real.exp (-2 * max p.2 0 / μ) := by
      rw [show N.turn j p = N.height j p.2 * I from if_neg h3.not_gt, im_ofReal_mul, I_im, mul_one]
      have h6 : Real.exp (-2 * max p.2 0 / μ) * Real.exp (-s) ^ 2 = q / k j * μ ^ 2 := by
        rw [← h2, sq, ← Real.exp_add, ← Real.exp_add, max_eq_left (hμ.le.trans h3), hs]
        ring_nf
      rw [mul_pow, ← mul_assoc, div_mul_eq_mul_div, mul_assoc, mul_comm (Real.exp (-s) ^ 2), h6]
      show μ ^ 2 * H.stretch ((N.delay j - p.2) / μ) ^ 2 = _
      rw [← hs]
      field_simp [(hk j).ne']
    rw [h5]
    exact ⟨mul_le_mul_of_nonneg_right (c3.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left h4.1 (hk j).le) hq0.le)) (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h4.2 (hk j).le) hq0.le).trans C3) (Real.exp_pos _).le⟩

/-- The circles behind the pages, in narrow collars. -/
theorem exists_turn_bounds {δ₀ δ' : ℝ} (hw : 0 < w) (hd : 0 < d) (hδ' : δ' < δ₀)
    (hν : ∀ j, IsSqueeze w δ₀ (P j) (ν j)) (hP : ∀ j, ∀ z : ℂ, |z.im| < δ₀ →
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z)) (H : Handle w d) :
    ∃ c₁ > 0, ∃ C₁, ∀ (F : PlugField o ι a b c thin T L) (A : Set M) (ε δ μ B : ℝ), 0 < μ →
      0 < δ → δ ≤ δ' → ∀ (N : AlignedField F A H P ν ε δ μ B) (j : Fin g ⊕ Fin g),
        Real.exp (-2 * N.delay j / μ) ∈ Icc (c₁ * μ ^ 2) (C₁ * μ ^ 2) ∧
        ∀ p : ℂ × ℝ, |p.1.im| ≤ δ' → p.2 < N.delay j →
          (N.turn j p).im ∈ Icc (c₁ * Real.exp (-2 * max p.2 0 / μ))
            (C₁ * Real.exp (-2 * max p.2 0 / μ)) := by
  obtain ⟨c₁, hc₁, C₁, h⟩ := exists_im_turn_mem_Icc (o := o) (ι := ι) (a := a) (b := b) (c := c)
    (thin := thin) (T := T) (L := L) hw hd hδ' hν hP H
  exact ⟨c₁, hc₁, C₁, fun F A ε δ μ B hμ hδ hδδ => h F A ε δ μ B hμ hδ (hδδ.trans hδ'.le)⟩

end SeibergWitten.HeegaardPlug
