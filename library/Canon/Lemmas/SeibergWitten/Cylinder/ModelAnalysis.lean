/-
A maximum principle and an ordinary differential inequality for the flat monopole model.
-/
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Functions on the flat cylinder

* `SeibergWitten.Cylinder.le_of_periodic`: a function on three-space with two bounded periodic
  directions, small at both ends of the third, whose second derivative along some coordinate line
  is positive wherever it exceeds `c`, is at most `c`.
* `SeibergWitten.Cylinder.eq_of_log_concave`: `f f'' = f'² + (f / m - r) f²` with `0 ≤ f ≤ m r`
  and `f → m r` at both ends forces `f = m r`; there is no non-constant flow line.
-/

open Set Filter Topology

noncomputable section

namespace SeibergWitten.Cylinder

/-- A twice differentiable function has no local maximum with positive second derivative. -/
theorem not_isLocalMax_of_pos {h h' : ℝ → ℝ} {c : ℝ} (hh : ∀ t, HasDerivAt h (h' t) t)
    (hh' : HasDerivAt h' c 0) (hc : 0 < c) : ¬IsLocalMax h 0 := by
  intro hmax
  have hd : deriv h = h' := funext fun t => (hh t).deriv
  have h0 : deriv h 0 = 0 := hmax.deriv_eq_zero
  have hmin : IsLocalMin h 0 := by
    refine isLocalMin_of_deriv_deriv_pos ?_ h0 (hh 0).continuousAt
    rw [hd, hh'.deriv]
    exact hc
  have he : h =ᶠ[𝓝 0] fun _ => h 0 := by
    filter_upwards [hmax, hmin] with t h1 h2
    exact le_antisymm h1 h2
  have he' : h' =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [he.eventuallyEq_nhds] with t ht
    rw [← hd, ht.deriv_eq, deriv_const]
  have := he'.deriv_eq
  rw [hh'.deriv, deriv_const] at this
  exact hc.ne' this

/-- **Maximum principle on the cylinder.** -/
theorem le_of_periodic {u : (Fin 3 → ℝ) → ℝ} {c R : ℝ} (hu : Continuous u) (L : Set (Fin 3 → ℝ))
    (hbox : ∀ x : Fin 3 → ℝ, ∃ l ∈ L, |(x + l) 0| ≤ R ∧ |(x + l) 1| ≤ R ∧ l 2 = 0)
    (hper : ∀ l ∈ L, ∀ x, u (x + l) = u x)
    (hend : ∀ ε > 0, ∃ T, ∀ x : Fin 3 → ℝ, T ≤ |x 2| → u x ≤ c + ε)
    (hmax : ∀ x, c < u x → ∃ (k : Fin 3) (h' : ℝ → ℝ) (c' : ℝ),
      (∀ t, HasDerivAt (fun s => u (x + s • (Pi.single k 1 : Fin 3 → ℝ))) (h' t) t) ∧
        HasDerivAt h' c' 0 ∧ 0 < c') (x : Fin 3 → ℝ) : u x ≤ c := by
  by_contra hx
  push Not at hx
  obtain ⟨T, hT⟩ := hend ((u x - c) / 2) (by linarith)
  set K : Set (Fin 3 → ℝ) := Icc (fun _ => -(max R T)) fun _ => max R T
  have hin : ∀ y : Fin 3 → ℝ, u x ≤ u y → ∃ z ∈ K, u z = u y := fun y hy => by
    obtain ⟨l, hl, h0, h1, h2⟩ := hbox y
    have h2' : |(y + l) 2| ≤ T := by
      rw [Pi.add_apply, h2, add_zero]
      exact le_of_not_ge fun h => by linarith [hT y h]
    have hb : ∀ i, |(y + l) i| ≤ max R T := fun i => by
      fin_cases i
      · exact h0.trans (le_max_left _ _)
      · exact h1.trans (le_max_left _ _)
      · exact h2'.trans (le_max_right _ _)
    exact ⟨y + l, ⟨fun i => (abs_le.1 (hb i)).1, fun i => (abs_le.1 (hb i)).2⟩, hper l hl y⟩
  obtain ⟨z, hzK, hz⟩ := hin x le_rfl
  obtain ⟨m, -, hm⟩ := (isCompact_Icc (a := fun _ : Fin 3 => -(max R T))
    (b := fun _ => max R T)).exists_isMaxOn ⟨z, hzK⟩ hu.continuousOn
  have hxm : u x ≤ u m := hz ▸ hm hzK
  have hglob : ∀ y, u y ≤ u m := fun y => by
    by_contra hy
    push Not at hy
    obtain ⟨w, hwK, hw⟩ := hin y (hxm.trans hy.le)
    have h1 : u w ≤ u m := hm hwK
    linarith
  obtain ⟨k, h', c', hd, hd', hc'⟩ := hmax m (hx.trans_le hxm)
  refine not_isLocalMax_of_pos hd hd' hc' (Eventually.of_forall fun t => ?_)
  simp only [zero_smul, add_zero]
  exact hglob _

/-- **No flow line.**  A solution `f` of `f f'' = f'² + (f / m - r) f²` between `0` and `m r`
that tends to `m r` at both ends is the constant. -/
theorem eq_of_log_concave {f g G : ℝ → ℝ} {r m : ℝ} (hm : 0 < m) (hr : 0 < r)
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (G t) t)
    (hG : ∀ t, f t * G t = g t ^ 2 + (f t / m - r) * f t ^ 2) (h0 : ∀ t, 0 ≤ f t)
    (hle : ∀ t, f t ≤ m * r) (htop : Tendsto f atTop (𝓝 (m * r)))
    (hbot : Tendsto f atBot (𝓝 (m * r))) (t : ℝ) : f t = m * r := by
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun s => (hf s).continuousAt
  have hmr : 0 < m * r := mul_pos hm hr
  have hφ : ∀ s, 0 < f s → HasDerivAt (fun s => g s / f s) (f s / m - r) s := fun s hs =>
    ((hg s).div (hf s) hs.ne').congr_deriv (by
      rw [div_eq_iff (pow_ne_zero 2 hs.ne')]
      linear_combination hG s)
  have hlog : ∀ s, 0 < f s → HasDerivAt (fun s => Real.log (f s)) (g s / f s) s := fun s hs =>
    (hf s).log hs.ne'
  have hneg : ∀ s, f s / m - r ≤ 0 := fun s => by
    rw [sub_nonpos, div_le_iff₀ hm, mul_comm]
    exact hle s
  have hpos : ∀ s, 0 < f s := by
    by_contra hc
    push Not at hc
    obtain ⟨s₀, hs₀⟩ := hc
    obtain ⟨N, hN⟩ := eventually_atTop.1 (htop.eventually (lt_mem_nhds hmr))
    have hbdd : BddAbove {s | f s = 0} :=
      ⟨N, fun s hs => le_of_not_ge fun h => (hN s h).ne' hs⟩
    set c := sSup {s | f s = 0}
    have hfc0 : f c = 0 :=
      (isClosed_eq hfc continuous_const).csSup_mem ⟨s₀, le_antisymm hs₀ (h0 s₀)⟩ hbdd
    have hgt : ∀ s, c < s → 0 < f s := fun s hs =>
      (h0 s).lt_of_ne' fun h => hs.not_ge (le_csSup hbdd h)
    -- the derivative of the logarithm is bounded on `(c, c + 1]`
    have hM : ∀ s ∈ Ioc c (c + 1), g s / f s ≤ g (c + 1) / f (c + 1) + r := fun s hs => by
      have := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc s (c + 1))
        (f := fun s => g s / f s) (C := -r)
        (fun y hy => (hφ y (hgt y (hs.1.trans_le hy.1))).continuousAt.continuousWithinAt)
        (fun y hy => (hφ y (hgt y (hs.1.trans_le (interior_subset hy).1))).differentiableAt
          |>.differentiableWithinAt)
        (fun y hy => by
          rw [(hφ y (hgt y (hs.1.trans_le (interior_subset hy).1))).deriv]
          have := div_nonneg (h0 y) hm.le
          linarith)
        s (left_mem_Icc.2 hs.2) (c + 1) (right_mem_Icc.2 hs.2) hs.2
      nlinarith [hs.1, hs.2]
    set M := g (c + 1) / f (c + 1) + r
    have hlow : ∀ s ∈ Ioc c (c + 1), f (c + 1) * Real.exp (-|M|) ≤ f s := fun s hs => by
      have := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc s (c + 1))
        (f := fun s => Real.log (f s)) (C := M)
        (fun y hy => (hlog y (hgt y (hs.1.trans_le hy.1))).continuousAt.continuousWithinAt)
        (fun y hy => (hlog y (hgt y (hs.1.trans_le (interior_subset hy).1))).differentiableAt
          |>.differentiableWithinAt)
        (fun y hy => by
          rw [(hlog y (hgt y (hs.1.trans_le (interior_subset hy).1))).deriv]
          exact hM y ⟨hs.1.trans_le (interior_subset hy).1, (interior_subset hy).2⟩)
        s (left_mem_Icc.2 hs.2) (c + 1) (right_mem_Icc.2 hs.2) hs.2
      have h1 : M * (c + 1 - s) ≤ |M| := by
        nlinarith [le_abs_self M, abs_nonneg M, hs.1, hs.2]
      rw [← Real.exp_log (hgt s hs.1), ← Real.exp_log (hgt (c + 1) (by linarith)), ← Real.exp_add]
      gcongr
      linarith
    have hlim : Tendsto f (𝓝[>] c) (𝓝 0) := hfc0 ▸ (hfc.tendsto c).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hlim (eventually_of_mem (Ioc_mem_nhdsGT (by linarith : c < c + 1)) hlow)
    have := mul_pos (hgt (c + 1) (by linarith)) (Real.exp_pos (-|M|))
    linarith
  set φ := fun s => g s / f s
  have hanti : Antitone φ := antitone_of_hasDerivAt_nonpos (fun s => hφ s (hpos s)) fun s => hneg s
  have hltop : Tendsto (fun s => Real.log (f s)) atTop (𝓝 (Real.log (m * r))) :=
    htop.log hmr.ne'
  have hlbot : Tendsto (fun s => Real.log (f s)) atBot (𝓝 (Real.log (m * r))) :=
    hbot.log hmr.ne'
  have hzero : ∀ s, g s = 0 := fun s => by
    by_contra hgs
    have hne : φ s ≠ 0 := div_ne_zero hgs (hpos s).ne'
    have hd : Differentiable ℝ fun y => Real.log (f y) := fun y =>
      (hlog y (hpos y)).differentiableAt
    rcases hne.lt_or_gt with hlt | hgt
    · have hle' : ∀ y, s ≤ y → Real.log (f y) - Real.log (f s) ≤ φ s * (y - s) := fun y hy =>
        (convex_Ici s).image_sub_le_mul_sub_of_deriv_le hd.continuous.continuousOn
          hd.differentiableOn (fun z hz => by
            rw [(hlog z (hpos z)).deriv]
            exact hanti (interior_subset hz)) s self_mem_Ici y hy hy
      refine not_tendsto_nhds_of_tendsto_atBot (tendsto_atBot_mono' atTop ?_
        (tendsto_atBot_add_const_left _ (Real.log (f s))
          ((tendsto_atTop_add_const_right _ (-s) tendsto_id).const_mul_atTop_of_neg hlt))) _ hltop
      filter_upwards [eventually_ge_atTop s] with y hy
      have := hle' y hy
      simp only [id]
      linarith
    · have hle' : ∀ y, y ≤ s → φ s * (s - y) ≤ Real.log (f s) - Real.log (f y) := fun y hy =>
        (convex_Iic s).mul_sub_le_image_sub_of_le_deriv hd.continuous.continuousOn
          hd.differentiableOn (fun z hz => by
            rw [(hlog z (hpos z)).deriv]
            exact hanti (mem_Iic.1 (interior_subset hz))) y hy s self_mem_Iic hy
      refine not_tendsto_nhds_of_tendsto_atBot (tendsto_atBot_mono' atBot ?_
        (tendsto_atBot_add_const_left _ (Real.log (f s))
          ((tendsto_atBot_add_const_right _ (-s) tendsto_id).const_mul_atBot hgt))) _ hlbot
      filter_upwards [eventually_le_atBot s] with y hy
      have := hle' y hy
      simp only [id]
      linarith
  have hGt : G t = 0 :=
    (hg t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall hzero))
  have h2 : (f t / m - r) * f t ^ 2 = 0 := by
    have := hG t
    rw [hGt, hzero t, mul_zero] at this
    linarith
  rcases mul_eq_zero.1 h2 with h | h
  · field_simp at h
    linarith
  · exact absurd h (pow_ne_zero 2 (hpos t).ne')

end SeibergWitten.Cylinder
