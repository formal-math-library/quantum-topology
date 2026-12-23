/-
The capped fingers at a cusp of a smooth family of plane curves.
-/
import Canon.Lemmas.Reidemeister.Smooth.CuspMonotone
import Canon.Lemmas.Diagram.FrameChart

/-!
# The capped fingers at a cusp

Near a nondegenerate cusp of a smooth family of plane curves `c u`, the fingers on the side of
the time of the cusp on which they have no kink are graphs over the coordinate `planeDet v₂ ·`
(`v₂` the acceleration at the cusp).  Pushing the tip of the finger along the direction
orthogonal to `v₂`, by an amount which grows from zero before the time of the cusp, gives a
family of capped curves which are graphs over that coordinate at all times near the time of the
cusp, on both sides, and which differ from the curves `c u` only in a small window.

## Main results

* `Reidemeister.Smooth.exists_cusp_cap`: the capped fingers at a cusp.
-/

open scoped Topology ContDiff
open Set Filter
open Diagram (planeDet)

namespace Reidemeister.Smooth

/-- A smooth function which is the translation `s ↦ s - t₀` near `t₀` and vanishes at distance
at least `ρ'` from `t₀`, with a bound for its derivative. -/
theorem exists_cap_profile (t₀ : ℝ) {ρ' : ℝ} (hρ' : 0 < ρ') :
    ∃ φ : ℝ → ℝ, ∃ K > 0, ContDiff ℝ ∞ φ ∧ (∀ s, ρ' ≤ |s - t₀| → φ s = 0) ∧
      (∀ s, |s - t₀| < ρ' / 2 → deriv φ s = 1) ∧ (∀ s, |φ s| ≤ ρ') ∧
      ∀ s, |deriv φ s| ≤ K := by
  set ψ : ℝ → ℝ := fun s => Real.smoothTransition (4 / 3 * (1 - ((s - t₀) / ρ') ^ 2)) with hψ
  set φ : ℝ → ℝ := fun s => (s - t₀) * ψ s with hφ
  have hψs : ContDiff ℝ ∞ ψ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφs : ContDiff ℝ ∞ φ := (contDiff_id.sub contDiff_const).mul hψs
  have hψ0 : ∀ s, ρ' ≤ |s - t₀| → ψ s = 0 := by
    intro s hs
    apply Real.smoothTransition.zero_of_nonpos
    have h1 : 1 ≤ ((s - t₀) / ρ') ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity), one_mul, ← sq_abs (s - t₀)]
      exact pow_le_pow_left₀ hρ'.le hs 2
    linarith
  have hψ1 : ∀ s, |s - t₀| ≤ ρ' / 2 → ψ s = 1 := by
    intro s hs
    apply Real.smoothTransition.one_of_one_le
    have h1 : ((s - t₀) / ρ') ^ 2 ≤ 1 / 4 := by
      rw [div_pow, div_le_iff₀ (by positivity), ← sq_abs (s - t₀)]
      have h2 := pow_le_pow_left₀ (abs_nonneg (s - t₀)) hs 2
      have h3 : (ρ' / 2) ^ 2 = 1 / 4 * ρ' ^ 2 := by ring
      linarith
    linarith
  have hψ01 : ∀ s, 0 ≤ ψ s ∧ ψ s ≤ 1 := fun s =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hφ0 : ∀ s, ρ' ≤ |s - t₀| → φ s = 0 := fun s hs => by
    simp only [hφ, hψ0 s hs, mul_zero]
  have hd1 : ∀ s, |s - t₀| < ρ' / 2 → deriv φ s = 1 := by
    intro s hs
    have hev : φ =ᶠ[𝓝 s] fun s => s - t₀ := by
      have hopen : IsOpen {s : ℝ | |s - t₀| < ρ' / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds hs] with x hx
      simp only [hφ, hψ1 x (le_of_lt hx), mul_one]
    rw [hev.deriv_eq]
    simp
  have hd0 : ∀ s, ρ' < |s - t₀| → deriv φ s = 0 := by
    intro s hs
    have hev : φ =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {s : ℝ | ρ' < |s - t₀|} :=
        isOpen_lt continuous_const (by fun_prop)
      filter_upwards [hopen.mem_nhds hs] with x hx
      exact hφ0 x (le_of_lt hx)
    rw [hev.deriv_eq]
    simp
  have hdc : Continuous (deriv φ) := hφs.continuous_deriv (by simp)
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := t₀ - ρ') (b := t₀ + ρ')).exists_bound_of_continuousOn
    hdc.continuousOn
  refine ⟨φ, max K₀ 1, lt_max_of_lt_right one_pos, hφs, hφ0, hd1, fun s => ?_, fun s => ?_⟩
  · by_cases hs : ρ' ≤ |s - t₀|
    · rw [hφ0 s hs]
      simpa using hρ'.le
    · simp only [hφ, abs_mul]
      have h1 : |ψ s| ≤ 1 := by
        rw [abs_of_nonneg (hψ01 s).1]
        exact (hψ01 s).2
      calc |s - t₀| * |ψ s| ≤ |s - t₀| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ ≤ ρ' := by linarith [not_le.1 hs]
  · by_cases hs : ρ' < |s - t₀|
    · rw [hd0 s hs, abs_zero]
      exact zero_le_one.trans (le_max_right _ _)
    · have hmem : s ∈ Icc (t₀ - ρ') (t₀ + ρ') := by
        have h1 := abs_le.1 (not_lt.1 hs)
        constructor <;> linarith [h1.1, h1.2]
      have h2 := hK₀ s hmem
      rw [Real.norm_eq_abs] at h2
      exact h2.trans (le_max_left _ _)

/-- A smooth step in the time: zero at `u₀`, between zero and `σc` everywhere, and equal to
`σc` at the times on the other side of `e`. -/
theorem exists_cap_strength {k u₀ e σc : ℝ} (h : k * (u₀ - e) < 0) (hσ : 0 ≤ σc) :
    ∃ str : ℝ → ℝ, ContDiff ℝ ∞ str ∧ str u₀ = 0 ∧ (∀ u, 0 ≤ str u ∧ str u ≤ σc) ∧
      ∀ u, 0 ≤ k * (u - e) → str u = σc := by
  have hk : k ≠ 0 := by
    rintro rfl
    simp at h
  have hne : e - u₀ ≠ 0 := by
    intro h0
    have h1 : u₀ - e = 0 := by linarith
    rw [h1, mul_zero] at h
    exact lt_irrefl _ h
  refine ⟨fun u => σc * Real.smoothTransition ((u - u₀) / (e - u₀)), ?_, ?_,
    fun u => ⟨?_, ?_⟩, fun u hu => ?_⟩
  · exact contDiff_const.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const _))
  · simp
  · exact mul_nonneg hσ (Real.smoothTransition.nonneg _)
  · exact mul_le_of_le_one_right hσ (Real.smoothTransition.le_one _)
  · show σc * Real.smoothTransition ((u - u₀) / (e - u₀)) = σc
    rw [Real.smoothTransition.one_of_one_le, mul_one]
    have h1 : 0 < k * (e - u₀) := by linarith
    have h2 : (u - u₀) / (e - u₀) = 1 + k * (u - e) / (k * (e - u₀)) := by
      field_simp
      ring
    rw [h2]
    have h3 := div_nonneg hu h1.le
    linarith

/-- **The capped fingers at a cusp.**  Let `c u` be a jointly smooth family of plane curves
such that the velocity of `c e` vanishes at `t₀`, with `S = planeDet w v₂ ≠ 0` and
`B = planeDet v₂ v₃ ≠ 0` (`v₂` the acceleration, `v₃` the third derivative of `c e` at `t₀`, `w`
the time derivative of the velocity).  Then for every small window `|s - t₀| < ρ` and every
`ε > 0` there are an inner window `|s - t₀| ≤ ρ'`, in which the curves at the times near `e`
stay within `ε` of the cusp, and `δ > 0` such that for all times `u₀`, `u₁` within `δ` of `e`
with `S * B * (u₀ - e) < 0 < S * B * (u₁ - e)` there is a jointly smooth family `W u` of capped
curves: equal to `c u` off the inner window and to `c u₀` at the time `u₀`, with the same
coordinate `⟪v₂, ·⟫` as `c u`, within `ε` of the cusp on the inner window and with the
coordinate `planeDet v₂ ·` moving in the direction of `B` on the whole window at all times
between `u₀` and `u₁`. -/
theorem exists_cusp_cap {c : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hc : ContDiff ℝ ∞ (Function.uncurry c)) {e t₀ : ℝ} (h0 : deriv (c e) t₀ = 0)
    (hnd : planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) ≠ 0)
    (hcusp : planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) ≠ 0) :
    ∃ ρ₁ > 0, ∀ ρ, 0 < ρ → ρ ≤ ρ₁ → ∀ ε > 0, ∃ ρ' δ : ℝ, 0 < ρ' ∧ ρ' < ρ ∧ 0 < δ ∧
      (∀ u s, |u - e| < δ → |s - t₀| ≤ ρ' → dist (c u s) (c e t₀) ≤ ε) ∧
      ∀ u₀ u₁ : ℝ, |u₀ - e| < δ → |u₁ - e| < δ →
        planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u₀ - e) < 0 →
        0 < planeDet (deriv (fun u => deriv (c u) t₀) e) (iteratedDeriv 2 (c e) t₀) *
          planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) * (u₁ - e) →
        ∃ W : ℝ → ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ (Function.uncurry W) ∧
          (∀ u s, ρ' ≤ |s - t₀| → W u s = c u s) ∧
          (∀ u ∈ uIcc u₀ u₁, ∀ s, |s - t₀| ≤ ρ' → dist (W u s) (c e t₀) ≤ ε) ∧
          (∀ u ∈ uIcc u₀ u₁, ∀ s, |s - t₀| < ρ →
            0 < planeDet (iteratedDeriv 2 (c e) t₀) (iteratedDeriv 3 (c e) t₀) *
              planeDet (iteratedDeriv 2 (c e) t₀) (deriv (W u) s)) ∧
          (∀ s, W u₀ s = c u₀ s) ∧
          ∀ u s, inner ℝ (iteratedDeriv 2 (c e) t₀) (W u s) =
            inner ℝ (iteratedDeriv 2 (c e) t₀) (c u s) := by
  obtain ⟨ρ₁, hρ₁, δ₁, hδ₁, M1, M2, M3⟩ := exists_cusp_monotone hc h0 hnd hcusp
  refine ⟨ρ₁, hρ₁, fun ρ hρ hρρ₁ ε hε => ?_⟩
  set v₂ := iteratedDeriv 2 (c e) t₀ with hv₂
  set S := planeDet (deriv (fun u => deriv (c u) t₀) e) v₂ with hS
  set B := planeDet v₂ (iteratedDeriv 3 (c e) t₀) with hB
  have hv₂0 : v₂ ≠ 0 := by
    intro h
    apply hcusp
    rw [hB, h]
    simp [planeDet]
  have hN : 0 < ‖v₂‖ := norm_pos_iff.2 hv₂0
  have hcc : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 p.2 := hc
  -- the direction orthogonal to the acceleration
  set n₀ : EuclideanSpace ℝ (Fin 2) := !₂[-(v₂ 1), v₂ 0] with hn₀
  have hξn : inner ℝ v₂ n₀ = 0 := by
    rw [Diagram.inner_eq_coord]
    simp only [hn₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hηn : planeDet v₂ n₀ = ‖v₂‖ ^ 2 := by
    rw [Diagram.norm_sq_eq_coord]
    simp only [planeDet, hn₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hN2 : 0 < ‖v₂‖ ^ 2 := by positivity
  have hn₀0 : 0 < ‖n₀‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h] at hηn
    simp [planeDet] at hηn
    exact hN2.ne hηn
  have hB0 : 0 < |B| := abs_pos.2 hcusp
  set A := B ^ 2 * ‖v₂‖ ^ 2 with hA
  have hA0 : 0 < A := mul_pos (by rw [← sq_abs]; positivity) hN2
  -- the inner window
  have hev : ∀ᶠ p in 𝓝 ((e, t₀) : ℝ × ℝ), dist (c p.1 p.2) (c e t₀) < ε / 2 := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => dist (c p.1 p.2) (c e t₀)) (e, t₀) :=
      (hcc.continuous.dist continuous_const).continuousAt
    refine h1.eventually (gt_mem_nhds ?_)
    simpa using hε
  obtain ⟨r₁, hr₁, hbox⟩ := exists_forall_abs_lt_of_eventually hev
  set ρ' := min r₁ ρ / 2 with hρ'def
  have hρ'0 : 0 < ρ' := by
    have := lt_min hr₁ hρ
    positivity
  have hρ'ρ : ρ' < ρ := by
    have := min_le_right r₁ ρ
    linarith
  have hρ'r₁ : ρ' < r₁ := by
    have := min_le_left r₁ ρ
    linarith
  obtain ⟨δ₂, hδ₂, m, hm, hM2⟩ := M2 (ρ' / 2) (by positivity)
  obtain ⟨φ, K, hK, hφs, hφ0, hφd1, hφle, hφdK⟩ := exists_cap_profile t₀ hρ'0
  -- the strength of the cap
  set σc := min (m / (2 * A * K)) (ε / (2 * |B| * ρ' * ‖n₀‖)) with hσc
  have hσc0 : 0 < σc := lt_min (by positivity) (by positivity)
  have hσc1 : A * (σc * K) ≤ m / 2 := by
    have h4 : σc ≤ m / (2 * A * K) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  have hσc2 : |B| * σc * ρ' * ‖n₀‖ ≤ ε / 2 := by
    have h4 : σc ≤ ε / (2 * |B| * ρ' * ‖n₀‖) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h4
    linarith
  obtain ⟨δ₃, hδ₃, hM3⟩ := M3 (A * σc / 2) (by positivity)
  refine ⟨ρ', min (min δ₁ δ₂) (min δ₃ r₁), hρ'0, hρ'ρ,
    lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hr₁), fun u s hu hs => ?_,
    fun u₀ u₁ hu₀ hu₁ hside₀ hside₁ => ?_⟩
  · have h1 := hbox u s (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      (hs.trans_lt hρ'r₁)
    linarith
  obtain ⟨str, hstrs, hstr0, hstr01, hstr1⟩ := exists_cap_strength (k := S * B) hside₀ hσc0.le
  set W : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun u s => c u s + (B * str u * φ s) • n₀
    with hW
  have hWd : ∀ u s, HasDerivAt (W u) (deriv (c u) s + (B * str u * deriv φ s) • n₀) s := by
    intro u s
    have h1 : HasDerivAt (c u) (deriv (c u) s) s :=
      ((hcc.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) s).hasDerivAt
    have h2 : HasDerivAt φ (deriv φ s) s := (hφs.differentiable (by simp) s).hasDerivAt
    exact h1.add ((h2.const_mul (B * str u)).smul_const n₀)
  have hWη : ∀ u s, B * planeDet v₂ (deriv (W u) s) =
      B * planeDet v₂ (deriv (c u) s) + A * (str u * deriv φ s) := by
    intro u s
    rw [(hWd u s).deriv, Reidemeister.planeDet_add_right, Reidemeister.planeDet_smul_right,
      hηn, hA]
    ring
  have huIcc : ∀ u ∈ uIcc u₀ u₁, |u - e| < min (min δ₁ δ₂) (min δ₃ r₁) := by
    intro u hu
    rw [abs_lt]
    have h0 := abs_lt.1 hu₀
    have h1 := abs_lt.1 hu₁
    rcases le_total u₀ u₁ with h | h
    · rw [uIcc_of_le h] at hu
      constructor <;> linarith [hu.1, hu.2]
    · rw [uIcc_of_ge h] at hu
      constructor <;> linarith [hu.1, hu.2]
  refine ⟨W, ?_, fun u s hs => ?_, fun u hu s hs => ?_, fun u hu s hs => ?_, fun s => ?_,
    fun u s => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (B * str p.1 * φ p.2) • n₀ :=
      ((contDiff_const.mul (hstrs.comp contDiff_fst)).mul (hφs.comp contDiff_snd)).smul
        contDiff_const
    exact hcc.add h1
  · simp only [hW, hφ0 s hs, mul_zero, zero_smul, add_zero]
  · have hu' := huIcc u hu
    have h1 : dist (c u s) (c e t₀) < ε / 2 :=
      hbox u s (hu'.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (hs.trans_lt hρ'r₁)
    have h2 : ‖(B * str u * φ s) • n₀‖ ≤ ε / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hstr01 u).1]
      have h3 : |B| * str u * |φ s| ≤ |B| * σc * ρ' :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hstr01 u).2 (abs_nonneg B)) (hφle s)
          (abs_nonneg _) (by positivity)
      exact (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)).trans hσc2
    have h3 : W u s - c e t₀ = (c u s - c e t₀) + (B * str u * φ s) • n₀ := by
      simp only [hW]
      abel
    rw [dist_eq_norm, h3]
    rw [dist_eq_norm] at h1
    exact (norm_add_le _ _).trans (by linarith)
  · rw [hWη]
    have hu' := huIcc u hu
    have hu₁' : |u - e| < δ₁ := hu'.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hu₂' : |u - e| < δ₂ := hu'.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hu₃' : |u - e| < δ₃ := hu'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hsρ₁ : |s - t₀| ≤ ρ₁ := hs.le.trans hρρ₁
    by_cases hsr : ρ' / 2 ≤ |s - t₀|
    · have h1 := hM2 u s hu₂' hsr hsρ₁
      have h2 : |str u * deriv φ s| ≤ σc * K := by
        rw [abs_mul, abs_of_nonneg (hstr01 u).1]
        exact mul_le_mul (hstr01 u).2 (hφdK s) (abs_nonneg _) hσc0.le
      have h5 : -(σc * K) ≤ str u * deriv φ s := (abs_le.1 h2).1
      have h6 : A * -(σc * K) ≤ A * (str u * deriv φ s) := mul_le_mul_of_nonneg_left h5 hA0.le
      linarith
    · rw [hφd1 s (not_le.1 hsr), mul_one]
      by_cases hk : 0 ≤ S * B * (u - e)
      · rw [hstr1 u hk]
        have h1 := hM3 u s hu₃' hsρ₁
        have h2 := mul_pos hA0 hσc0
        linarith
      · have h1 := M1 u s hu₁' hsρ₁ (not_le.1 hk).le fun h => hk (by rw [h.1]; simp)
        have h2 := mul_nonneg hA0.le (hstr01 u).1
        linarith
  · simp only [hW, hstr0, mul_zero, zero_mul, zero_smul, add_zero]
  · simp only [hW]
    rw [inner_add_right, inner_smul_right, hξn, mul_zero, add_zero]

end Reidemeister.Smooth
