/-
A curve across a strip meets a curve along it.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Two crossing curves in the plane

A curve whose height runs from `-∞` to `+∞` within a vertical strip meets every curve whose
abscissa runs from `-∞` to `+∞` within a horizontal strip: otherwise the difference of the two
points would have a continuous argument on a square, which would turn once along its boundary.

## Main results

* `LowDimensionalTopology.Lerf.exists_eq_of_crossing`
-/

open Filter Set Real

namespace LowDimensionalTopology.Lerf

/-- A continuous function that avoids the translates of `c` by `π ℤ` stays between two consecutive
ones. -/
theorem mem_Ioo_of_sin_sub_ne_zero {f : ℝ → ℝ} (hf : Continuous f) {T c : ℝ}
    (h : ∀ x ∈ Icc (-T) T, Real.sin (f x - c) ≠ 0) {m : ℤ} {x : ℝ} (hx : x ∈ Icc (-T) T)
    (hm : f x ∈ Ioo (c + m * π) (c + (m + 1) * π)) {y : ℝ} (hy : y ∈ Icc (-T) T) :
    f y ∈ Ioo (c + m * π) (c + (m + 1) * π) := by
  have key : ∀ n : ℤ, c + n * π ∉ f '' Icc (-T) T := by
    rintro n ⟨z, hz, hzn⟩
    exact h z hz (by rw [hzn, add_sub_cancel_left]; exact Real.sin_int_mul_pi n)
  have hord : (f '' Icc (-T) T).OrdConnected :=
    (isPreconnected_Icc.image f hf.continuousOn).ordConnected
  refine ⟨?_, ?_⟩
  · by_contra hle
    exact key m (hord.out (mem_image_of_mem f hy) (mem_image_of_mem f hx)
      ⟨not_lt.1 hle, hm.1.le⟩)
  · by_contra hle
    refine key (m + 1) ?_
    push_cast
    exact hord.out (mem_image_of_mem f hx) (mem_image_of_mem f hy) ⟨hm.2.le, not_lt.1 hle⟩

/-- Curves that cross a square in the two directions meet. -/
theorem exists_eq_of_crossing_square {γ η : ℝ → ℂ} (hγ : Continuous γ) (hη : Continuous η) {T : ℝ}
    (hT : 0 ≤ T) (htop : ∀ t ∈ Icc (-T) T, (η t).im < (γ T).im)
    (hbot : ∀ t ∈ Icc (-T) T, (γ (-T)).im < (η t).im)
    (hright : ∀ s ∈ Icc (-T) T, (γ s).re < (η T).re)
    (hleft : ∀ s ∈ Icc (-T) T, (η (-T)).re < (γ s).re) :
    ∃ s t, γ s = η t := by
  by_contra hne
  push Not at hne
  let F : C(ℝ × ℝ, ℂ) :=
    ⟨fun p => γ p.1 - η p.2, (hγ.comp continuous_fst).sub (hη.comp continuous_snd)⟩
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts F
    (a₀ := (0, 0)) (e₀ := Complex.log (F (0, 0))) (Complex.exp_log (sub_ne_zero.2 (hne 0 0)))
    (fun p => sub_ne_zero.2 (hne p.1 p.2))
  set θ : ℝ → ℝ → ℝ := fun s t => (L (s, t)).im with hθ
  have hre : ∀ s t, (γ s).re - (η t).re = Real.exp (L (s, t)).re * Real.cos (θ s t) :=
    fun s t => by
      rw [← Complex.exp_re, ← Complex.sub_re]
      exact congrArg Complex.re (congrFun hL (s, t)).symm
  have him : ∀ s t, (γ s).im - (η t).im = Real.exp (L (s, t)).re * Real.sin (θ s t) :=
    fun s t => by
      rw [← Complex.exp_im, ← Complex.sub_im]
      exact congrArg Complex.im (congrFun hL (s, t)).symm
  have hc₁ : ∀ s, Continuous (θ s) := fun s =>
    Complex.continuous_im.comp (L.continuous.comp (continuous_const.prodMk continuous_id))
  have hc₂ : ∀ t, Continuous fun s => θ s t := fun t =>
    Complex.continuous_im.comp (L.continuous.comp (continuous_id.prodMk continuous_const))
  have hsT : ∀ t ∈ Icc (-T) T, 0 < Real.sin (θ T t) := fun t ht =>
    (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 (him T t ▸ sub_pos.2 (htop t ht))
  have hsB : ∀ t ∈ Icc (-T) T, Real.sin (θ (-T) t) < 0 := fun t ht => by
    have h := him (-T) t
    nlinarith [hbot t ht, Real.exp_pos (L (-T, t)).re]
  have hsR : ∀ s ∈ Icc (-T) T, Real.cos (θ s T) < 0 := fun s hs => by
    have h := hre s T
    nlinarith [hright s hs, Real.exp_pos (L (s, T)).re]
  have hsL : ∀ s ∈ Icc (-T) T, 0 < Real.cos (θ s (-T)) := fun s hs =>
    (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 (hre s (-T) ▸ sub_pos.2 (hleft s hs))
  have hTm : (T : ℝ) ∈ Icc (-T) T := ⟨by linarith, le_rfl⟩
  have hmT : -T ∈ Icc (-T) T := ⟨le_rfl, by linarith⟩
  obtain ⟨m, ha⟩ : ∃ m : ℤ, θ T (-T) ∈ Ioo (0 + m * π) (0 + (m + 1) * π) := by
    refine ⟨⌊θ T (-T) / π⌋, lt_of_le_of_ne ?_ fun he => ?_, ?_⟩
    · rw [zero_add, ← le_div_iff₀ pi_pos]; exact Int.floor_le _
    · exact (hsT _ hmT).ne' (by rw [← he, zero_add]; exact Real.sin_int_mul_pi _)
    · rw [zero_add, ← div_lt_iff₀ pi_pos]; exact Int.lt_floor_add_one _
  have hcos : ∀ {x c : ℝ}, Real.cos x ≠ 0 → c = π / 2 → Real.sin (x - c) ≠ 0 := by
    rintro x c h rfl
    rwa [Real.sin_sub_pi_div_two, neg_ne_zero]
  -- the argument is carried round the square, gaining a full turn
  have hperiod : ∀ x : ℝ, ∀ k : ℤ, Real.sin x = (-1) ^ k * Real.sin (x - k * π) := fun x k => by
    rw [Real.sin_sub_int_mul_pi, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [Even.neg_one_zpow ⟨k, rfl⟩, one_mul]
  have hperiod' : ∀ x : ℝ, ∀ k : ℤ, Real.cos x = (-1) ^ k * Real.cos (x - k * π) := fun x k => by
    rw [Real.cos_sub_int_mul_pi, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [Even.neg_one_zpow ⟨k, rfl⟩, one_mul]
  obtain ⟨ha1, ha2⟩ := ha
  have hsgn : (-1 : ℝ) ^ m = 1 := by
    rcases Int.even_or_odd m with hm | hm
    · exact hm.neg_one_zpow
    · have h := hperiod (θ T (-T)) m
      rw [hm.neg_one_zpow] at h
      linarith [hsT _ hmT, Real.sin_pos_of_pos_of_lt_pi (x := θ T (-T) - m * π) (by linarith)
        (by linarith)]
  have sgn_cos : ∀ x, Real.cos x = Real.cos (x - m * π) := fun x => by
    rw [hperiod' x m, hsgn, one_mul]
  have sgn_sin : ∀ x, Real.sin x = Real.sin (x - m * π) := fun x => by
    rw [hperiod x m, hsgn, one_mul]
  -- corner `(T, -T)`
  have a2 : θ T (-T) < m * π + π / 2 := by
    by_contra h
    linarith [hsL T hTm, sgn_cos (θ T (-T)), Real.cos_nonpos_of_pi_div_two_le_of_le
      (x := θ T (-T) - m * π) (by linarith) (by linarith [pi_pos])]
  -- edge at the top, corner `(T, T)`
  have b := mem_Ioo_of_sin_sub_ne_zero (hc₁ T) (c := 0)
    (fun x hx => by rw [sub_zero]; exact (hsT x hx).ne') hmT ⟨ha1, ha2⟩ hTm
  have b1 : m * π + π / 2 < θ T T := by
    by_contra h
    linarith [hsR T hTm, sgn_cos (θ T T), Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (x := θ T T - m * π) (by linarith [b.1, pi_pos]) (by linarith)]
  -- edge at the right, corner `(-T, T)`
  have c := mem_Ioo_of_sin_sub_ne_zero (hc₂ T) (c := π / 2)
    (fun x hx => hcos (hsR x hx).ne rfl) hTm (m := m)
    (by constructor <;> linarith [b.2, pi_pos]) hmT
  have c1 : m * π + π < θ (-T) T := by
    by_contra h
    linarith [hsB T hTm, sgn_sin (θ (-T) T), Real.sin_nonneg_of_nonneg_of_le_pi
      (x := θ (-T) T - m * π) (by linarith [c.1, pi_pos]) (by linarith)]
  -- edge at the bottom, corner `(-T, -T)`
  have d := mem_Ioo_of_sin_sub_ne_zero (hc₁ (-T)) (c := 0)
    (fun x hx => by rw [sub_zero]; exact (hsB x hx).ne) hTm (m := m + 1)
    (by push_cast; constructor <;> linarith [c.2]) hmT
  push_cast at d
  have d1 : m * π + π + π / 2 < θ (-T) (-T) := by
    by_contra h
    linarith [hsL (-T) hmT, sgn_cos (θ (-T) (-T)), Real.cos_nonpos_of_pi_div_two_le_of_le
      (x := θ (-T) (-T) - m * π) (by linarith [d.1, pi_pos]) (by linarith)]
  -- edge at the left
  have e := mem_Ioo_of_sin_sub_ne_zero (hc₂ (-T)) (c := π / 2)
    (fun x hx => hcos (hsL x hx).ne' rfl) hmT (m := m + 1)
    (by push_cast; constructor <;> linarith [d.2, pi_pos]) hTm
  push_cast at e
  linarith [e.1, pi_pos]

/-- **Crossing curves meet.**  If the height of `γ` goes to `±∞` and its abscissa is bounded, and
the abscissa of `η` goes to `±∞` and its height is bounded, then they have a common point. -/
theorem exists_eq_of_crossing {γ η : ℝ → ℂ} (hγ : Continuous γ) (hη : Continuous η) {M : ℝ}
    (hM : ∀ s, |(γ s).re| ≤ M) (hN : ∀ t, |(η t).im| ≤ M)
    (htop : Tendsto (fun s => (γ s).im) atTop atTop)
    (hbot : Tendsto (fun s => (γ s).im) atBot atBot)
    (hright : Tendsto (fun t => (η t).re) atTop atTop)
    (hleft : Tendsto (fun t => (η t).re) atBot atBot) : ∃ s t, γ s = η t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_ge_atTop 0).and
    ((htop.eventually_gt_atTop M).and ((hright.eventually_gt_atTop M).and
    ((tendsto_neg_atTop_atBot.eventually (hbot.eventually_lt_atBot (-M))).and
      (tendsto_neg_atTop_atBot.eventually (hleft.eventually_lt_atBot (-M)))))))
  obtain ⟨h0, h1, h2, h3, h4⟩ := hT T le_rfl
  exact exists_eq_of_crossing_square hγ hη h0
    (fun t _ => by linarith [(abs_le.1 (hN t)).2]) (fun t _ => by linarith [(abs_le.1 (hN t)).1])
    (fun s _ => by linarith [(abs_le.1 (hM s)).2]) (fun s _ => by linarith [(abs_le.1 (hM s)).1])

end LowDimensionalTopology.Lerf
