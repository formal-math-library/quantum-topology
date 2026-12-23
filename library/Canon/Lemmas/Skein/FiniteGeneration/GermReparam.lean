/-
Changes of parameter of a closed curve with prescribed germs at two parameters.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CrossingReparam
import Canon.Lemmas.Skein.Punctured.Push.Reparam

/-!
# Changes of parameter with prescribed germs

A change of parameter of a closed curve of period `1` is a smooth map `θ` of the line with
positive derivative which commutes with `r ↦ r + 1`.  Its germ at a parameter can be replaced
by any increasing germ which is less steep there, without changing `θ` away from the translates
of the parameter; as a change of parameter can be made arbitrarily steep at `0` and `1 / 2`,
two increasing germs with compatible values can be prescribed there at once.

## Main results

* `Skein.Fibred.exists_reparam_germ`: replacing the germ of a change of parameter at the
  translates of a parameter `m`.
* `Skein.Fibred.exists_reparam_of_germs`: a change of parameter with prescribed germs at `0`
  and at `1 / 2`.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

/-- **Replacing a germ at the integers.**  Let `L` be a smooth map of the line with positive
derivative which commutes with `s ↦ s + 1`, and let `φ` be a smooth function with positive
derivative at `0` such that `L - φ` has the sign of the argument near `0`.  Then there is a
smooth map `θ` with positive derivative commuting with `s ↦ s + 1` which agrees with `φ` near
`0`, and with `L` at every point at distance at least `ρ₀` from the integers. -/
theorem exists_reparam_germ_zero {L φ : ℝ → ℝ} (hL : ContDiff ℝ ∞ L)
    (hL' : ∀ s, 0 < deriv L s) (hLper : ∀ s, L (s + 1) = L s + 1)
    (hφ : ContDiff ℝ ∞ φ) (hφ' : 0 < deriv φ 0)
    (hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * (L t - φ t)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, θ (s + 1) = θ s + 1) ∧ (∀ s, 0 < deriv θ s) ∧
      (∃ δ > 0, ∀ x, |x| < δ → θ x = φ x) ∧
      ∀ s : ℝ, (∀ k : ℤ, ρ₀ ≤ |s - k|) → θ s = L s := by
  have hLdiff : Differentiable ℝ L := hL.differentiable (by simp)
  have hφdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hLint : ∀ (k : ℤ) (s : ℝ), L (s - k) = L s - k := fun k s => by
    have h := Skein.Punctured.reparam_add_intCast hLper (s - k) k
    rw [sub_add_cancel] at h
    linarith
  have hev1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < deriv φ t :=
    (hφ.continuous_deriv (by simp)).continuousAt.eventually (lt_mem_nhds hφ')
  obtain ⟨ρ₃, hρ₃, hball⟩ := Metric.eventually_nhds_iff.1 (hev1.and hev)
  -- the scale of the bump
  obtain ⟨ρ, hρpos, hρ3, hρr, hρhalf⟩ :
      ∃ ρ : ℝ, 0 < ρ ∧ 3 * ρ < ρ₃ ∧ 3 * ρ < ρ₀ ∧ 3 * ρ < 1 / 2 := by
    have h' : 0 < min ρ₃ (min ρ₀ (1 / 2)) := by positivity
    refine ⟨min ρ₃ (min ρ₀ (1 / 2)) / 4, by positivity, ?_, ?_, ?_⟩
    · have := min_le_left ρ₃ (min ρ₀ (1 / 2))
      linarith
    · have := (min_le_right ρ₃ (min ρ₀ (1 / 2))).trans (min_le_left ρ₀ (1 / 2))
      linarith
    · have := (min_le_right ρ₃ (min ρ₀ (1 / 2))).trans (min_le_right ρ₀ (1 / 2))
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
  -- the blend of `φ` near `0` and `L` away from `0` has positive derivative
  have hblend : ∀ t : ℝ, |t| < 3 * ρ → ∃ d : ℝ, 0 < d ∧ HasDerivAt
      (fun t : ℝ => L t + Real.smoothTransition (2 - (t / ρ) ^ 2) * (φ t - L t)) d t := by
    intro t ht
    obtain ⟨hpos, hsign⟩ := hball (show dist t 0 < ρ₃ by
      rw [Real.dist_eq, sub_zero]
      linarith)
    refine ⟨_, ?_, (hLdiff t).hasDerivAt.add
      ((hχd t).mul ((hφdiff t).hasDerivAt.sub (hLdiff t).hasDerivAt))⟩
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
  -- the two local forms of the blend carried to every integer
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
  have hout : ∀ s : ℝ, 2 * ρ ≤ |s - round s| →
      L (s - round s) + Real.smoothTransition (2 - ((s - round s) / ρ) ^ 2) *
        (φ (s - round s) - L (s - round s)) + round s = L s := by
    intro s h
    simp only [hχ0 _ h, zero_mul, add_zero, hLint]
    ring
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
    exact hout s (by linarith)
  have hcases : ∀ s₀ : ℝ, |s₀ - round s₀| < 3 * ρ ∨ 2 * ρ < |s₀ - round s₀| := fun s₀ => by
    rcases lt_or_ge (|s₀ - round s₀|) (3 * ρ) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  refine ⟨fun s : ℝ => L (s - round s) + Real.smoothTransition (2 - ((s - round s) / ρ) ^ 2) *
    (φ (s - round s) - L (s - round s)) + round s, ?_, fun s => ?_, fun s₀ => ?_,
    ⟨ρ, hρpos, fun s hs => ?_⟩, fun s hs => hout s (by linarith [hs (round s)])⟩
  · rw [contDiff_iff_contDiffAt]
    intro s₀
    rcases hcases s₀ with h | h
    · refine ContDiffAt.congr_of_eventuallyEq ?_ (hA s₀ (by linarith))
      have h1 : ContDiffAt ℝ ∞
          (fun t : ℝ => L t + Real.smoothTransition (2 - (t / ρ) ^ 2) * (φ t - L t))
          (s₀ - round s₀) :=
        hL.contDiffAt.add (hχc.contDiffAt.mul (hφ.contDiffAt.sub hL.contDiffAt))
      exact (h1.comp s₀ (contDiffAt_id.sub contDiffAt_const)).add contDiffAt_const
    · exact hL.contDiffAt.congr_of_eventuallyEq (hB s₀ h)
  · have h : s + 1 - ((round (s + 1) : ℤ) : ℝ) = s - round s := by
      rw [round_add_one]
      push_cast
      ring
    simp only [h]
    rw [round_add_one]
    push_cast
    ring
  · rcases hcases s₀ with h | h
    · obtain ⟨d, hd, hder⟩ := hblend _ h
      have hder' : HasDerivAt (fun s : ℝ => L (s - round s₀) +
          Real.smoothTransition (2 - ((s - round s₀) / ρ) ^ 2) *
            (φ (s - round s₀) - L (s - round s₀)) + round s₀) d s₀ :=
        (hder.comp_sub_const s₀ (round s₀ : ℝ)).add_const _
      rw [(hA s₀ (by linarith)).deriv_eq, hder'.deriv]
      exact hd
    · rw [(hB s₀ h).deriv_eq]
      exact hL' s₀
  · have hround : round s = 0 :=
      round_eq_zero_iff.2 ⟨by linarith [(abs_lt.1 hs).1], by linarith [(abs_lt.1 hs).2]⟩
    simp only [hround, Int.cast_zero, sub_zero, add_zero, hχ1 s hs.le]
    ring

/-- **Replacing a germ of a change of parameter.**  Let `L` be a smooth map of the line with
positive derivative which commutes with `s ↦ s + 1`, `m` a parameter, and `φ` a smooth function
with positive derivative at `0` such that `t ↦ L (m + t) - φ t` has the sign of `t` near `0`.
Then there is a smooth map `θ` with positive derivative commuting with `s ↦ s + 1` such that
`θ (m + x) = φ x` for small `x`, and which agrees with `L` at every point at distance at least
`ρ₀` from the translates `m + k` of `m` by integers. -/
theorem exists_reparam_germ {L φ : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hL' : ∀ s, 0 < deriv L s)
    (hLper : ∀ s, L (s + 1) = L s + 1) (m : ℝ) (hφ : ContDiff ℝ ∞ φ) (hφ' : 0 < deriv φ 0)
    (hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * (L (m + t) - φ t)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, θ (s + 1) = θ s + 1) ∧ (∀ s, 0 < deriv θ s) ∧
      (∃ δ > 0, ∀ x, |x| < δ → θ (m + x) = φ x) ∧
      ∀ s : ℝ, (∀ k : ℤ, ρ₀ ≤ |s - m - k|) → θ s = L s := by
  obtain ⟨θ, hθ, hθper, hθ', ⟨δ, hδ, hgerm⟩, hout⟩ :=
    exists_reparam_germ_zero (L := fun s => L (m + s)) (φ := φ)
      (hL.comp (contDiff_const.add contDiff_id))
      (fun s => by
        rw [deriv_comp_const_add]
        exact hL' _)
      (fun s => by rw [← add_assoc, hLper]) hφ hφ' hev hρ₀
  refine ⟨fun s => θ (s - m), hθ.comp (contDiff_id.sub contDiff_const), fun s => ?_, fun s => ?_,
    ⟨δ, hδ, fun x hx => ?_⟩, fun s hs => ?_⟩
  · change θ (s + 1 - m) = θ (s - m) + 1
    rw [add_sub_right_comm, hθper]
  · rw [deriv_comp_sub_const]
    exact hθ' _
  · change θ (m + x - m) = φ x
    rw [add_sub_cancel_left]
    exact hgerm x hx
  · change θ (s - m) = L s
    rw [hout (s - m) hs, add_sub_cancel]

/-- For every `N` there is a smooth map of the line with positive derivative which commutes with
the translation by `1`, fixes `0` and `1 / 2` and has the derivative `(3 / 2) ^ N` at both points:
the `N`-th iterate of `s ↦ s + sin (4πs) / (8π)`. -/
theorem exists_reparam_deriv_eq_pow_two (N : ℕ) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ (∀ s, 0 < deriv κ s) ∧ (∀ s, κ (s + 1) = κ s + 1) ∧
      κ 0 = 0 ∧ κ (1 / 2) = 1 / 2 ∧ deriv κ 0 = (3 / 2 : ℝ) ^ N ∧
      deriv κ (1 / 2) = (3 / 2 : ℝ) ^ N := by
  induction N with
  | zero =>
    refine ⟨id, contDiff_id, fun s => ?_, fun s => rfl, rfl, rfl, ?_, ?_⟩
    · rw [deriv_id]
      exact one_pos
    · rw [deriv_id, pow_zero]
    · rw [deriv_id, pow_zero]
  | succ N ih =>
    obtain ⟨κ, hκ, hκ', hper, h0, h2, hd0, hd2⟩ := ih
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    have hfd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s + Real.sin (4 * Real.pi * s) / (8 * Real.pi))
        (1 + Real.cos (4 * Real.pi * s) / 2) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => 4 * Real.pi * s) (4 * Real.pi) s := by
        simpa using (hasDerivAt_id s).const_mul (4 * Real.pi)
      have h2 := ((Real.hasDerivAt_sin (4 * Real.pi * s)).comp s h1).div_const (8 * Real.pi)
      refine ((hasDerivAt_id s).add h2).congr_deriv ?_
      field_simp
      ring
    have hfc : ContDiff ℝ ∞ (fun s : ℝ => s + Real.sin (4 * Real.pi * s) / (8 * Real.pi)) :=
      contDiff_id.add ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).div_const _)
    have hκd : Differentiable ℝ κ := hκ.differentiable (by simp)
    have hcomp : ∀ s : ℝ,
        deriv (κ ∘ fun s : ℝ => s + Real.sin (4 * Real.pi * s) / (8 * Real.pi)) s =
          deriv κ (s + Real.sin (4 * Real.pi * s) / (8 * Real.pi)) *
            (1 + Real.cos (4 * Real.pi * s) / 2) := fun s =>
      ((hκd _).hasDerivAt.comp s (hfd s)).deriv
    have hhalf : 4 * Real.pi * (1 / 2) = 2 * Real.pi := by ring
    refine ⟨κ ∘ fun s : ℝ => s + Real.sin (4 * Real.pi * s) / (8 * Real.pi), hκ.comp hfc,
      fun s => ?_, fun s => ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcomp]
      have := Real.neg_one_le_cos (4 * Real.pi * s)
      exact mul_pos (hκ' _) (by linarith)
    · simp only [Function.comp_apply]
      rw [show 4 * Real.pi * (s + 1) = 4 * Real.pi * s + 2 * Real.pi + 2 * Real.pi by ring,
        Real.sin_add_two_pi, Real.sin_add_two_pi, add_right_comm, hper]
    · simp only [Function.comp_apply, mul_zero, Real.sin_zero, zero_div, add_zero]
      exact h0
    · simp only [Function.comp_apply, hhalf, Real.sin_two_pi, zero_div, add_zero]
      exact h2
    · rw [hcomp]
      simp only [mul_zero, Real.sin_zero, zero_div, add_zero, Real.cos_zero]
      rw [hd0, pow_succ]
      norm_num
    · rw [hcomp]
      simp only [hhalf, Real.sin_two_pi, zero_div, add_zero, Real.cos_two_pi]
      rw [hd2, pow_succ]
      norm_num

/-- **Two prescribed germs.**  Let `φ₁` and `φ₂` be smooth functions with positive derivative
at `0` and `φ₁ 0 < φ₂ 0 < φ₁ 0 + 1`.  Then there is a smooth map `θ` of the line with positive
derivative, commuting with `r ↦ r + 1`, such that `θ t = φ₁ t` and `θ (1 / 2 + t) = φ₂ t` for
all small `t`. -/
theorem exists_reparam_of_germs {φ₁ φ₂ : ℝ → ℝ} (hφ₁ : ContDiff ℝ ∞ φ₁) (hφ₂ : ContDiff ℝ ∞ φ₂)
    (h12 : φ₁ 0 < φ₂ 0) (h21 : φ₂ 0 < φ₁ 0 + 1) (hd₁ : 0 < deriv φ₁ 0) (hd₂ : 0 < deriv φ₂ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 8 ∧ ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ r, θ (r + 1) = θ r + 1) ∧
      (∀ r, 0 < deriv θ r) ∧ (∀ t, |t| < δ → θ t = φ₁ t) ∧
      ∀ t, |t| < δ → θ (1 / 2 + t) = φ₂ t := by
  -- a change of parameter which is affine near `0` and `1 / 2`
  have hs : StrictMono ![φ₁ 0, φ₂ 0] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hs1 : ∀ t t' : Fin 2, ![φ₁ 0, φ₂ 0] t' < ![φ₁ 0, φ₂ 0] t + 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  obtain ⟨c₀, hc₀, hc⟩ := exists_reparam_equally_spaced two_pos hs hs1
  obtain ⟨L₀, hL₀, hL₀per, -, hL₀', hL₀aff⟩ := hc c₀ hc₀ le_rfl
  have hL₀diff : Differentiable ℝ L₀ := hL₀.differentiable (by simp)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ 1 / 8 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 8 by norm_num)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    exact ht.le
  have hL₀0 : L₀ 0 = φ₁ 0 := by
    have h := hL₀aff 0 0 (by norm_num)
    simpa using h
  have hL₀2 : L₀ (1 / 2) = φ₂ 0 := by
    have h := hL₀aff 1 0 (by norm_num)
    simpa using h
  have hL₀d0 : deriv L₀ 0 = c₀ * 2 := by
    have h : (fun t : ℝ => L₀ (0 + t)) =ᶠ[𝓝 0] fun t : ℝ => φ₁ 0 + c₀ * 2 * t := by
      filter_upwards [hnear] with t ht
      have h := hL₀aff 0 t (by norm_num; linarith)
      simpa using h
    have h' : deriv (fun t : ℝ => L₀ (0 + t)) 0 = c₀ * 2 := by
      rw [h.deriv_eq]
      simp
    rwa [deriv_comp_const_add, add_zero] at h'
  have hL₀d2 : deriv L₀ (1 / 2) = c₀ * 2 := by
    have h : (fun t : ℝ => L₀ (1 / 2 + t)) =ᶠ[𝓝 0] fun t : ℝ => φ₂ 0 + c₀ * 2 * t := by
      filter_upwards [hnear] with t ht
      have h := hL₀aff 1 t (by norm_num; linarith)
      simpa using h
    have h' : deriv (fun t : ℝ => L₀ (1 / 2 + t)) 0 = c₀ * 2 := by
      rw [h.deriv_eq]
      simp
    rwa [deriv_comp_const_add, add_zero] at h'
  -- made steep at `0` and `1 / 2`
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (max (deriv φ₁ 0) (deriv φ₂ 0) / (c₀ * 2))
    (by norm_num : (1 : ℝ) < 3 / 2)
  have hN' : max (deriv φ₁ 0) (deriv φ₂ 0) < c₀ * 2 * (3 / 2 : ℝ) ^ N := by
    rw [div_lt_iff₀ (by positivity)] at hN
    linarith
  obtain ⟨κ, hκ, hκ', hκper, hκ0, hκ2, hκd0, hκd2⟩ := exists_reparam_deriv_eq_pow_two N
  have hκdiff : Differentiable ℝ κ := hκ.differentiable (by simp)
  have hLd : ∀ s : ℝ, HasDerivAt (fun s => L₀ (κ s)) (deriv L₀ (κ s) * deriv κ s) s := fun s =>
    (hL₀diff (κ s)).hasDerivAt.comp s (hκdiff s).hasDerivAt
  have hL : ContDiff ℝ ∞ fun s => L₀ (κ s) := hL₀.comp hκ
  have hL' : ∀ s : ℝ, 0 < deriv (fun s => L₀ (κ s)) s := fun s => by
    rw [(hLd s).deriv]
    exact mul_pos (hL₀' _) (hκ' s)
  have hLper : ∀ s : ℝ, L₀ (κ (s + 1)) = L₀ (κ s) + 1 := fun s => by
    rw [hκper, hL₀per]
  have hLd0 : HasDerivAt (fun t : ℝ => L₀ (κ (0 + t))) (c₀ * 2 * (3 / 2 : ℝ) ^ N) 0 := by
    have h := (hLd (0 + 0)).comp_const_add 0 0
    rwa [zero_add, hκ0, hL₀d0, hκd0] at h
  have hLd2 : HasDerivAt (fun t : ℝ => L₀ (κ (1 / 2 + t))) (c₀ * 2 * (3 / 2 : ℝ) ^ N) 0 := by
    have h := (hLd (1 / 2 + 0)).comp_const_add (1 / 2) 0
    rwa [add_zero, hκ2, hL₀d2, hκd2] at h
  have hφ₁diff : Differentiable ℝ φ₁ := hφ₁.differentiable (by simp)
  have hφ₂diff : Differentiable ℝ φ₂ := hφ₂.differentiable (by simp)
  -- the germ at `0`
  have hev₁ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * (L₀ (κ (0 + t)) - φ₁ t) :=
    Skein.Punctured.eventually_mul_nonneg_of_hasDerivAt (hLd0.sub (hφ₁diff 0).hasDerivAt)
      (by simp only [add_zero, hκ0, hL₀0, sub_self])
      (by linarith [le_max_left (deriv φ₁ 0) (deriv φ₂ 0)])
  obtain ⟨θ₁, hθ₁, hθ₁per, hθ₁', ⟨δ₁, hδ₁, hgerm₁⟩, hout₁⟩ :=
    exists_reparam_germ hL hL' hLper 0 hφ₁ hd₁ hev₁ (show (0 : ℝ) < 1 / 8 by norm_num)
  -- the germ at `1 / 2`
  have hθ₁L : ∀ t : ℝ, |t| ≤ 1 / 8 → θ₁ (1 / 2 + t) = L₀ (κ (1 / 2 + t)) := by
    intro t ht
    refine hout₁ _ fun k => ?_
    rw [abs_le] at ht
    rcases le_or_gt k 0 with hk | hk
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
      rw [le_abs]
      left
      linarith [ht.1]
    · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [le_abs]
      right
      linarith [ht.2]
  have hev₂ : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * (θ₁ (1 / 2 + t) - φ₂ t) := by
    have h := Skein.Punctured.eventually_mul_nonneg_of_hasDerivAt
      (g := fun t => L₀ (κ (1 / 2 + t)) - φ₂ t)
      (hLd2.sub (hφ₂diff 0).hasDerivAt) (by simp only [add_zero, hκ2, hL₀2, sub_self])
      (by linarith [le_max_right (deriv φ₁ 0) (deriv φ₂ 0)])
    filter_upwards [h, hnear] with t ht ht'
    rw [hθ₁L t ht']
    exact ht
  obtain ⟨θ, hθ, hθper, hθ', ⟨δ₂, hδ₂, hgerm₂⟩, hout₂⟩ :=
    exists_reparam_germ hθ₁ hθ₁' hθ₁per (1 / 2) hφ₂ hd₂ hev₂ (show (0 : ℝ) < 1 / 8 by norm_num)
  refine ⟨min δ₁ (min δ₂ (1 / 16)), by positivity,
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num), θ, hθ, hθper, hθ',
    fun x hx => ?_,
    fun x hx => hgerm₂ x (hx.trans_le ((min_le_right _ _).trans (min_le_left _ _)))⟩
  have hx1 : |x| < δ₁ := hx.trans_le (min_le_left _ _)
  have hx8 : |x| < 1 / 8 :=
    (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))).trans (by norm_num)
  have h := hgerm₁ x hx1
  rw [zero_add] at h
  rw [← h]
  refine hout₂ _ fun k => ?_
  rw [abs_lt] at hx8
  rcases le_or_gt 0 k with hk | hk
  · have hk' : (0 : ℝ) ≤ k := by exact_mod_cast hk
    rw [le_abs]
    right
    linarith [hx8.2]
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    rw [le_abs]
    left
    linarith [hx8.1]

end Skein.Fibred
