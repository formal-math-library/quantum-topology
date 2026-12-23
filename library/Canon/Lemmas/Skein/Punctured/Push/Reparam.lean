/-
Reparametrising a lifted simple closed curve near a point.
-/
import Canon.Lemmas.Skein.Punctured.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Reparametrising a lifted curve near a point

An increasing smooth change of parameter given near `0` extends to a change of parameter of the
whole line which commutes with the translation by `1`; composing a lifted simple closed curve
with such a change of parameter gives a lifted simple closed curve with the same image.

## Main results

* `Skein.Punctured.exists_reparam`: extension of a local change of parameter.
* `Skein.Punctured.IsPLoop.comp_reparam`: the reparametrised curve.
-/

open scoped ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-- A map of the line which commutes with the translation by `1` commutes with the translation
by every integer. -/
theorem reparam_add_intCast {ψ : ℝ → ℝ} (hper : ∀ s, ψ (s + 1) = ψ s + 1) (s : ℝ) (k : ℤ) :
    ψ (s + k) = ψ s + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    push_cast at ih ⊢
    rw [← add_assoc, hper, ih]
    ring
  | pred i ih =>
    have h := hper (s + (-(i : ℝ) - 1))
    rw [show s + (-(i : ℝ) - 1) + 1 = s + -(i : ℝ) by ring] at h
    push_cast at ih ⊢
    linarith

/-- For every `N` there is a smooth map of the line with positive derivative which commutes with
the translation by `1`, fixes `0` and has the derivative `(3 / 2) ^ N` at `0`: the `N`-th
iterate of `s ↦ s + sin (2πs) / (4π)`. -/
theorem exists_reparam_deriv_eq_pow (N : ℕ) :
    ∃ L : ℝ → ℝ, ContDiff ℝ ∞ L ∧ (∀ s, 0 < deriv L s) ∧ (∀ s, L (s + 1) = L s + 1) ∧
      L 0 = 0 ∧ deriv L 0 = (3 / 2 : ℝ) ^ N := by
  induction N with
  | zero =>
    refine ⟨id, contDiff_id, fun s => ?_, fun s => rfl, rfl, ?_⟩
    · rw [deriv_id]
      exact one_pos
    · rw [deriv_id, pow_zero]
  | succ N ih =>
    obtain ⟨L, hL, hL', hper, h0, hd⟩ := ih
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    have hfd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s + Real.sin (2 * Real.pi * s) / (4 * Real.pi))
        (1 + Real.cos (2 * Real.pi * s) / 2) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
      have h2 := ((Real.hasDerivAt_sin (2 * Real.pi * s)).comp s h1).div_const (4 * Real.pi)
      refine ((hasDerivAt_id s).add h2).congr_deriv ?_
      field_simp
      ring
    have hfc : ContDiff ℝ ∞ (fun s : ℝ => s + Real.sin (2 * Real.pi * s) / (4 * Real.pi)) :=
      contDiff_id.add ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _)
    have hLd : Differentiable ℝ L := hL.differentiable (by simp)
    have hcomp : ∀ s : ℝ,
        deriv (L ∘ fun s : ℝ => s + Real.sin (2 * Real.pi * s) / (4 * Real.pi)) s =
          deriv L (s + Real.sin (2 * Real.pi * s) / (4 * Real.pi)) *
            (1 + Real.cos (2 * Real.pi * s) / 2) := fun s =>
      ((hLd _).hasDerivAt.comp s (hfd s)).deriv
    refine ⟨L ∘ fun s : ℝ => s + Real.sin (2 * Real.pi * s) / (4 * Real.pi), hL.comp hfc,
      fun s => ?_, fun s => ?_, ?_, ?_⟩
    · rw [hcomp]
      have := Real.neg_one_le_cos (2 * Real.pi * s)
      exact mul_pos (hL' _) (by linarith)
    · simp only [Function.comp_apply]
      rw [mul_add, mul_one, Real.sin_add_two_pi, add_right_comm, hper]
    · simp only [Function.comp_apply, mul_zero, Real.sin_zero, zero_div, add_zero]
      exact h0
    · rw [hcomp]
      simp only [mul_zero, Real.sin_zero, zero_div, add_zero, Real.cos_zero]
      rw [hd, pow_succ]
      norm_num

/-- A function which vanishes at `0` and has a positive derivative there has the sign of its
argument near `0`. -/
theorem eventually_mul_nonneg_of_hasDerivAt {g : ℝ → ℝ} {g' : ℝ} (hg : HasDerivAt g g' 0)
    (h0 : g 0 = 0) (hg' : 0 < g') : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * g t := by
  have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope g 0 t :=
    (hasDerivAt_iff_tendsto_slope.1 hg).eventually (lt_mem_nhds hg')
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h2] with t ht
  by_cases h : t = 0
  · simp [h]
  · have h3 := ht h
    rw [slope_def_field, h0, sub_zero, sub_zero] at h3
    have h4 : 0 < g t / t * t ^ 2 := mul_pos h3 (by positivity)
    have h5 : g t / t * t ^ 2 = t * g t := by
      field_simp
    rw [h5] at h4
    exact h4.le

/-- A smooth function `φ` defined near `0` with `φ 0 = 0` and positive derivative at `0` agrees
near `0` with a smooth function `ψ` on the line which has positive derivative everywhere and
satisfies `ψ (s + 1) = ψ s + 1`. -/
theorem exists_reparam {φ : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hφ : ContDiffOn ℝ ∞ φ (Ioo (-r) r))
    (h0 : φ 0 = 0) (h1 : 0 < deriv φ 0) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ s, 0 < deriv ψ s) ∧ (∀ s, ψ (s + 1) = ψ s + 1) ∧
      ψ =ᶠ[𝓝 0] φ := by
  -- an equivariant map `L` through `0` which is steeper than `φ` there
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (deriv φ 0) (by norm_num : (1 : ℝ) < 3 / 2)
  obtain ⟨L, hL, hL', hLper, hL0, hLd⟩ := exists_reparam_deriv_eq_pow N
  have hLdiff : Differentiable ℝ L := hL.differentiable (by simp)
  have hLint : ∀ (k : ℤ) (s : ℝ), L (s - k) = L s - k := fun k s => by
    have h := reparam_add_intCast hLper (s - k) k
    rw [sub_add_cancel] at h
    linarith
  have hopen : IsOpen (Ioo (-r) r) := isOpen_Ioo
  have hφat : ∀ t ∈ Ioo (-r) r, ContDiffAt ℝ ∞ φ t := fun t ht =>
    hφ.contDiffAt (hopen.mem_nhds ht)
  have hφd : ∀ t ∈ Ioo (-r) r, HasDerivAt φ (deriv φ t) t := fun t ht =>
    ((hφat t ht).differentiableAt (by simp)).hasDerivAt
  have hcont : ContinuousOn (deriv φ) (Ioo (-r) r) :=
    hφ.continuousOn_deriv_of_isOpen hopen (by simp)
  have hmem0 : (0 : ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.2 hr, hr⟩
  have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv φ t :=
    (hcont.continuousAt (hopen.mem_nhds hmem0)).eventually (lt_mem_nhds h1)
  have hev2 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * (L t - φ t) := by
    refine eventually_mul_nonneg_of_hasDerivAt (g := fun t => L t - φ t)
      ((hLdiff 0).hasDerivAt.sub (hφd 0 hmem0)) ?_ ?_
    · simp only [hL0, h0, sub_zero]
    · rw [hLd]
      linarith
  obtain ⟨ρ₃, hρ₃, hball⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev2)
  -- the scale of the bump
  obtain ⟨ρ, hρpos, hρ3, hρr, hρhalf⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ 3 * ρ < ρ₃ ∧ 3 * ρ < r ∧ 3 * ρ < 1 / 2 := by
    refine ⟨min ρ₃ (min r (1 / 2)) / 4, by positivity, ?_, ?_, ?_⟩
    · have := min_le_left ρ₃ (min r (1 / 2))
      have h' : 0 < min ρ₃ (min r (1 / 2)) := by positivity
      linarith
    · have := (min_le_right ρ₃ (min r (1 / 2))).trans (min_le_left r (1 / 2))
      have h' : 0 < min ρ₃ (min r (1 / 2)) := by positivity
      linarith
    · have := (min_le_right ρ₃ (min r (1 / 2))).trans (min_le_right r (1 / 2))
      have h' : 0 < min ρ₃ (min r (1 / 2)) := by positivity
      linarith
  -- the bump `χ`: equal to `1` on `[-ρ, ρ]`, to `0` outside `(-2ρ, 2ρ)`
  have hχc : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (2 - (t / ρ) ^ 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.div_const ρ).pow 2))
  have hχ1 : ∀ t : ℝ, |t| ≤ ρ → Real.smoothTransition (2 - (t / ρ) ^ 2) = 1 := by
    intro t ht
    refine Real.smoothTransition.one_of_one_le ?_
    have h : (t / ρ) ^ 2 ≤ 1 := by
      rw [div_pow, div_le_one (by positivity)]
      exact sq_le_sq' (by linarith [abs_le.1 ht]) (abs_le.1 ht).2
    linarith
  have hχ0 : ∀ t : ℝ, 2 * ρ ≤ |t| → Real.smoothTransition (2 - (t / ρ) ^ 2) = 0 := by
    intro t ht
    refine Real.smoothTransition.zero_of_nonpos ?_
    have h : 4 ≤ (t / ρ) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]
      nlinarith [sq_abs t, abs_nonneg t]
    linarith
  have hχd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Real.smoothTransition (2 - (t / ρ) ^ 2))
      (deriv Real.smoothTransition (2 - (t / ρ) ^ 2) * -(2 * t / ρ ^ 2)) t := by
    intro t
    have hu : HasDerivAt (fun t : ℝ => 2 - (t / ρ) ^ 2) (-(2 * t / ρ ^ 2)) t := by
      have hρne : ρ ≠ 0 := hρpos.ne'
      refine ((((hasDerivAt_id t).div_const ρ).pow 2).const_sub 2).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      field_simp
    exact (((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp))
      _).hasDerivAt.comp t hu
  -- the blend `ψ₁` of `φ` near `0` and `L` away from `0`
  have hψ₁d : ∀ t : ℝ, |t| < 3 * ρ → ∃ d : ℝ, 0 < d ∧ HasDerivAt
      (fun t : ℝ => L t + Real.smoothTransition (2 - (t / ρ) ^ 2) * (φ t - L t)) d t := by
    intro t ht
    have htr : t ∈ Ioo (-r) r := by
      rw [abs_lt] at ht
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hpos, hsign⟩ := hball (show dist t 0 < ρ₃ by
      rw [Real.dist_eq, sub_zero]
      linarith)
    refine ⟨_, ?_, (hLdiff t).hasDerivAt.add ((hχd t).mul ((hφd t htr).sub (hLdiff t).hasDerivAt))⟩
    have hs : 0 ≤ deriv Real.smoothTransition (2 - (t / ρ) ^ 2) :=
      Real.smoothTransition.monotone.deriv_nonneg
    have hχn := Real.smoothTransition.nonneg (2 - (t / ρ) ^ 2)
    have hχl := Real.smoothTransition.le_one (2 - (t / ρ) ^ 2)
    have key : 0 ≤ deriv Real.smoothTransition (2 - (t / ρ) ^ 2) * -(2 * t / ρ ^ 2) *
        (φ t - L t) := by
      have h : deriv Real.smoothTransition (2 - (t / ρ) ^ 2) * -(2 * t / ρ ^ 2) * (φ t - L t) =
          deriv Real.smoothTransition (2 - (t / ρ) ^ 2) * (2 / ρ ^ 2) * (t * (L t - φ t)) := by
        ring
      rw [h]
      exact mul_nonneg (mul_nonneg hs (by positivity)) hsign
    have hLt := hL' t
    rcases le_total (Real.smoothTransition (2 - (t / ρ) ^ 2)) (1 / 2) with hc | hc
    · nlinarith [mul_nonneg hχn hpos.le, mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) hLt,
        mul_nonneg (sub_nonneg.2 hc) hLt.le]
    · nlinarith [mul_nonneg (sub_nonneg.2 hχl) hLt.le,
        mul_pos (show (0 : ℝ) < 1 / 2 by norm_num) hpos, mul_nonneg (sub_nonneg.2 hc) hpos.le]
  -- the two local forms of the periodised blend
  have hA : ∀ s₀ : ℝ, |s₀ - round s₀| < 1 / 2 →
      (fun s : ℝ => L (s - round s) + Real.smoothTransition (2 - ((s - round s) / ρ) ^ 2) *
        (φ (s - round s) - L (s - round s)) + round s) =ᶠ[𝓝 s₀]
      fun s : ℝ => L (s - round s₀) + Real.smoothTransition (2 - ((s - round s₀) / ρ) ^ 2) *
        (φ (s - round s₀) - L (s - round s₀)) + round s₀ := by
    intro s₀ h
    have hmem : Ioo ((round s₀ : ℝ) - 1 / 2) (round s₀ + 1 / 2) ∈ 𝓝 s₀ :=
      Ioo_mem_nhds (by linarith [abs_lt.1 h]) (by linarith [abs_lt.1 h])
    filter_upwards [hmem] with s hs
    have hround : round s = round s₀ := round_eq_iff.2 ⟨hs.1.le, hs.2⟩
    simp only [hround]
  have hB : ∀ s₀ : ℝ, 2 * ρ < |s₀ - round s₀| →
      (fun s : ℝ => L (s - round s) + Real.smoothTransition (2 - ((s - round s) / ρ) ^ 2) *
        (φ (s - round s) - L (s - round s)) + round s) =ᶠ[𝓝 s₀] L := by
    intro s₀ h
    have hmem : Metric.ball s₀ (|s₀ - round s₀| - 2 * ρ) ∈ 𝓝 s₀ :=
      Metric.ball_mem_nhds _ (by linarith)
    filter_upwards [hmem] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have h1 : |s₀ - round s₀| ≤ |s₀ - round s| := round_le s₀ (round s)
    have h2 : |s₀ - round s| ≤ |s - s₀| + |s - round s| := by
      have h' : s₀ - round s = -(s - s₀) + (s - round s) := by ring
      rw [h']
      exact (abs_add_le _ _).trans (by rw [abs_neg])
    have h3 : 2 * ρ ≤ |s - round s| := by linarith
    simp only [hχ0 _ h3, zero_mul, add_zero, hLint]
    ring
  have hcases : ∀ s₀ : ℝ, |s₀ - round s₀| < 3 * ρ ∨ 2 * ρ < |s₀ - round s₀| := fun s₀ => by
    rcases lt_or_ge (|s₀ - round s₀|) (3 * ρ) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine ⟨fun s : ℝ => L (s - round s) + Real.smoothTransition (2 - ((s - round s) / ρ) ^ 2) *
    (φ (s - round s) - L (s - round s)) + round s, ?_, fun s₀ => ?_, fun s => ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro s₀
    rcases hcases s₀ with h | h
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hA s₀ (by linarith))
      have ht : s₀ - round s₀ ∈ Ioo (-r) r := by
        rw [abs_lt] at h
        exact ⟨by linarith, by linarith⟩
      have h1 : ContDiffAt ℝ ∞
          (fun t : ℝ => L t + Real.smoothTransition (2 - (t / ρ) ^ 2) * (φ t - L t))
          (s₀ - round s₀) :=
        hL.contDiffAt.add (hχc.contDiffAt.mul ((hφat _ ht).sub hL.contDiffAt))
      exact (h1.comp s₀ (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
    · exact hL.contDiffAt.congr_of_eventuallyEq (hB s₀ h)
  · rcases hcases s₀ with h | h
    · obtain ⟨d, hd, hder⟩ := hψ₁d _ h
      have hder' : HasDerivAt (fun s : ℝ => L (s - round s₀) +
          Real.smoothTransition (2 - ((s - round s₀) / ρ) ^ 2) *
            (φ (s - round s₀) - L (s - round s₀)) + round s₀) d s₀ :=
        (hder.comp_sub_const s₀ (round s₀ : ℝ)).add_const _
      rw [(hA s₀ (by linarith)).deriv_eq, hder'.deriv]
      exact hd
    · rw [(hB s₀ h).deriv_eq]
      exact hL' s₀
  · have h : s + 1 - ((round (s + 1) : ℤ) : ℝ) = s - round s := by
      rw [round_add_one]
      push_cast
      ring
    simp only [h]
    rw [round_add_one]
    push_cast
    ring
  · have hmem : Ioo (-ρ) ρ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.2 hρpos) hρpos
    filter_upwards [hmem] with s hs
    have hround : round s = 0 := round_eq_zero_iff.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsabs : |s| ≤ ρ := abs_le.2 ⟨hs.1.le, hs.2.le⟩
    simp only [hround, Int.cast_zero, sub_zero, add_zero, hχ1 s hsabs]
    ring

/-- A lifted simple closed curve composed with a smooth change of parameter `ψ` with positive
derivative and `ψ (s + 1) = ψ s + 1` is a lifted simple closed curve with the same advance and
the same image in the punctured torus. -/
theorem IsPLoop.comp_reparam {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψ' : ∀ s, 0 < deriv ψ s) (hper : ∀ s, ψ (s + 1) = ψ s + 1) :
    IsPLoop (c ∘ ψ) w ∧ pSet ![c ∘ ψ] = pSet ![c] := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5⟩ := hc
  have hmono : StrictMono ψ := strictMono_of_deriv_pos hψ'
  have hsurj : Function.Surjective ψ := by
    refine hψ.continuous.surjective ?_ ?_
    · refine Filter.tendsto_atTop_atTop_of_monotone hmono.monotone fun b => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (b - ψ 0)
      have h := reparam_add_intCast hper 0 (n : ℤ)
      rw [zero_add, Int.cast_natCast] at h
      exact ⟨(n : ℝ), by linarith⟩
    · refine Filter.tendsto_atBot_atBot_of_monotone hmono.monotone fun b => ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (ψ 0 - b)
      have h := reparam_add_intCast hper 0 (-(n : ℤ))
      rw [zero_add, Int.cast_neg, Int.cast_natCast] at h
      exact ⟨-(n : ℝ), by linarith⟩
  refine ⟨⟨hc1.comp hψ, fun s => ?_, fun s => ?_, fun s => hc4 _, fun s s' h => ?_⟩, ?_⟩
  · simp only [Function.comp_apply]
    rw [hper, hc2]
  · rw [deriv.scomp s ((hc1.differentiable (by simp)) _) ((hψ.differentiable (by simp)) _)]
    exact smul_ne_zero (hψ' s).ne' (hc3 _)
  · obtain ⟨k, hk⟩ := hc5 _ _ h
    refine ⟨k, hmono.injective ?_⟩
    rw [reparam_add_intCast hper]
    exact hk
  · unfold pSet
    refine Set.iUnion_congr fun i => ?_
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    exact hsurj.range_comp fun s => proj (c s)

end Skein.Punctured
