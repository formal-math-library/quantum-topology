import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.IntervalCases

/-!
# Sectors that make one full turn

Consecutive directions in the plane that turn the same way by angles of sum one full turn cut it
into sectors: every vector is in one of them, and two of them share at most a common side.

## Main results

* `Canon.IdealGluing.exists_mem_sector`
* `Canon.IdealGluing.sector_overlap`
-/

noncomputable section

open Complex Finset
open scoped Real ComplexConjugate

namespace Canon.IdealGluing

/-- A direction between the sides of an angle less than a half turn is a non-negative combination
of the sides. -/
theorem exists_combination_of_mem_angle {θ x : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (hx : x ∈ Set.Icc 0 θ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ exp (x * I) = a + b * exp (θ * I) := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  refine ⟨Real.sin (θ - x) / Real.sin θ, Real.sin x / Real.sin θ,
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.2])
      (by linarith [hx.1, hθ.2])) hs.le,
    div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, hθ.2])) hs.le, ?_⟩
  have hsin : Real.sin x = Real.sin x / Real.sin θ * Real.sin θ := (div_mul_cancel₀ _ hs.ne').symm
  have hcos : Real.cos x =
      Real.sin (θ - x) / Real.sin θ + Real.sin x / Real.sin θ * Real.cos θ := by
    rw [Real.sin_sub]
    field_simp
    ring
  generalize Real.sin (θ - x) / Real.sin θ = A at hcos ⊢
  generalize Real.sin x / Real.sin θ = B at hsin hcos ⊢
  apply Complex.ext
  · simpa [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] using hcos
  · simpa [exp_ofReal_mul_I_re, exp_ofReal_mul_I_im] using hsin

/-- A non-zero non-negative combination of the sides of an angle lies between them, and on a side
only if the other coefficient vanishes. -/
theorem exists_angle_of_combination {θ a b : ℝ} (hθ : θ ∈ Set.Ioo 0 π) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : (a : ℂ) + b * exp (θ * I) ≠ 0) :
    ∃ x ρ : ℝ, 0 ≤ x ∧ x ≤ θ ∧ 0 < ρ ∧ (a : ℂ) + b * exp (θ * I) = ρ * exp (x * I) ∧
      (x = 0 → b = 0) ∧ (x = θ → a = 0) := by
  set w := (a : ℂ) + b * exp (θ * I) with hw
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hρ : 0 < ‖w‖ := norm_pos_iff.2 hab
  have hwx : w = ‖w‖ * exp (w.arg * I) := (norm_mul_exp_arg_mul_I w).symm
  have him : w.im = b * Real.sin θ := by simp [hw, exp_ofReal_mul_I_im]
  have hre : w.re = a + b * Real.cos θ := by simp [hw, exp_ofReal_mul_I_re]
  have hx0 : 0 ≤ w.arg := arg_nonneg_iff.2 (him ▸ mul_nonneg hb hs.le)
  have hsin : ‖w‖ * Real.sin (w.arg - θ) = -(a * Real.sin θ) := by
    rw [Real.sin_sub, mul_sub, ← mul_assoc, ← mul_assoc, norm_mul_sin_arg, norm_mul_cos_arg, him,
      hre]
    ring
  refine ⟨w.arg, ‖w‖, hx0, ?_, hρ, hwx, fun h => ?_, fun h => ?_⟩
  · by_contra hlt
    push Not at hlt
    have := Real.sin_pos_of_pos_of_lt_pi (x := w.arg - θ) (by linarith)
      (by linarith [arg_le_pi w, hθ.1])
    have := mul_pos hρ this
    nlinarith [mul_nonneg ha hs.le]
  · have := norm_mul_sin_arg w
    rw [h, Real.sin_zero, mul_zero, him, eq_comm, mul_eq_zero] at this
    exact this.resolve_right hs.ne'
  · rw [h, sub_self, Real.sin_zero, mul_zero, eq_comm, neg_eq_zero, mul_eq_zero] at hsin
    exact hsin.resolve_right hs.ne'

variable {e : ℕ → ℂ} {m : ℕ}

/-- The angle turned before the `t`-th direction. -/
def turned (e : ℕ → ℂ) (t : ℕ) : ℝ := ∑ s ∈ range t, (e (s + 1) / e s).arg

/-- Directions that turn anticlockwise are given by the angles turned. -/
theorem exists_eq_exp_turned (h : ∀ t < m, 0 < (e (t + 1) / e t).im) {t : ℕ} (ht : t ≤ m) :
    ∃ r : ℝ, 0 < r ∧ e t = r * exp (turned e t * I) * e 0 := by
  induction t with
  | zero => exact ⟨1, one_pos, by simp [turned]⟩
  | succ t ih =>
    obtain ⟨r, hr, he⟩ := ih (Nat.le_of_succ_le ht)
    set z := e (t + 1) / e t with hz
    have him := h t ht
    have hz0 : z ≠ 0 := fun h0 => by simp [hz ▸ h0] at him
    refine ⟨r * ‖z‖, mul_pos hr (norm_pos_iff.2 hz0), ?_⟩
    have he0 : e t ≠ 0 := fun h0 => by simp [hz, h0] at hz0
    rw [show e (t + 1) = z * e t by rw [hz, div_mul_cancel₀ _ he0], he, turned, turned,
      Finset.sum_range_succ, ← hz]
    push_cast
    rw [add_mul, exp_add]
    nth_rw 1 [← norm_mul_exp_arg_mul_I z]
    ring

theorem turned_lt_turned (h : ∀ t < m, 0 < (e (t + 1) / e t).im) {s t : ℕ} (hst : s < t)
    (ht : t ≤ m) : turned e s < turned e t := by
  unfold turned
  refine Finset.sum_lt_sum_of_subset (range_subset_range.2 hst.le) (i := s) (by simp [hst])
    (by simp) ?_ fun u hu _ => ?_
  · exact (arg_nonneg_iff.2 (h s (by omega)).le).lt_of_ne fun h0 => by
      have := (h s (by omega))
      rw [(arg_eq_zero_iff.1 h0.symm).2] at this
      exact this.false
  · exact arg_nonneg_iff.2 (h u (by simp at hu; omega)).le

theorem arg_mem_Ioo {z : ℂ} (hz : 0 < z.im) : z.arg ∈ Set.Ioo 0 π :=
  ⟨(arg_nonneg_iff.2 hz.le).lt_of_ne fun h => by simp [(arg_eq_zero_iff.1 h.symm).2] at hz,
    (arg_le_pi z).lt_of_ne fun h => by simp [(arg_eq_pi_iff.1 h).2] at hz⟩

/-- The sectors between anticlockwise directions that make one turn cover the plane. -/
theorem exists_mem_sector_of_pos (h : ∀ t < m, 0 < (e (t + 1) / e t).im)
    (hsum : turned e m = 2 * π) (w : ℂ) :
    ∃ t < m, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w = α * e t + β * e (t + 1) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by
    subst h0; simp [turned, Real.pi_ne_zero] at hsum
  have he0 : e 0 ≠ 0 := fun h0 => by simpa [h0] using h 0 hm
  set u := w / e 0 with hu
  set ψ := if 0 ≤ u.arg then u.arg else u.arg + 2 * π with hψ
  have hψ0 : 0 ≤ ψ := by
    rw [hψ]; split_ifs with hs; exacts [hs, by linarith [neg_pi_lt_arg u, Real.pi_pos]]
  have hψ1 : ψ < 2 * π := by
    rw [hψ]; split_ifs with hs <;> linarith [arg_le_pi u, Real.pi_pos]
  have hexp : exp (ψ * I) = exp (u.arg * I) := by
    rw [hψ]; split_ifs
    · rfl
    · rw [Complex.ofReal_add, add_mul, exp_add]; push_cast; rw [exp_two_pi_mul_I, mul_one]
  have hw : w = (‖u‖ : ℂ) * exp (ψ * I) * e 0 := by
    rw [hexp, norm_mul_exp_arg_mul_I, hu, div_mul_cancel₀ _ he0]
  classical
  have hex : ∃ t, ψ < turned e (t + 1) :=
    ⟨m - 1, by rwa [Nat.sub_add_cancel hm, hsum]⟩
  set t := Nat.find hex with ht
  have htm : t < m := lt_of_le_of_lt (Nat.find_le (h := hex) (n := m - 1)
    (by rwa [Nat.sub_add_cancel hm, hsum])) (by omega)
  have hlow : turned e t ≤ ψ := by
    cases htt : t with
    | zero => simpa [turned] using hψ0
    | succ k => exact not_lt.1 (Nat.find_min hex (show k < t by omega))
  have hhigh : ψ < turned e t + (e (t + 1) / e t).arg := by
    have := Nat.find_spec hex
    rwa [turned, Finset.sum_range_succ] at this
  obtain ⟨a, b, ha, hb, hab⟩ := exists_combination_of_mem_angle (arg_mem_Ioo (h t htm))
    (x := ψ - turned e t) ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hrt⟩ := exists_eq_exp_turned h htm.le
  obtain ⟨r', hr', hrt'⟩ := exists_eq_exp_turned h (Nat.succ_le_of_lt htm)
  refine ⟨t, htm, ‖u‖ * a / r, ‖u‖ * b / r', by positivity, by positivity, ?_⟩
  rw [hw, hrt, hrt', show (ψ : ℂ) = (turned e t : ℂ) + ((ψ - turned e t : ℝ) : ℂ) by
    push_cast; ring, add_mul, exp_add, hab,
    show turned e (t + 1) = turned e t + (e (t + 1) / e t).arg from Finset.sum_range_succ _ t]
  push_cast
  rw [add_mul _ _ I, exp_add]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hrC' : (r' : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  field_simp

/-- Two sectors between anticlockwise directions that make one turn share at most a side. -/
theorem sector_overlap_of_pos (h : ∀ t < m, 0 < (e (t + 1) / e t).im)
    (hsum : turned e m = 2 * π) {t s : ℕ} (hts : t < s) (hs : s < m) {α β α' β' : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα' : 0 ≤ α') (hβ' : 0 ≤ β')
    (heq : (α : ℂ) * e t + β * e (t + 1) = α' * e s + β' * e (s + 1))
    (hne : (α : ℂ) * e t + β * e (t + 1) ≠ 0) :
    s = t + 1 ∧ α = 0 ∧ β' = 0 ∨ t = 0 ∧ s + 1 = m ∧ β = 0 ∧ α' = 0 := by
  have he0 : e 0 ≠ 0 := fun h0 => by simpa [h0] using h 0 (by omega)
  have polar : ∀ {t : ℕ}, t < m → ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β →
      (α : ℂ) * e t + β * e (t + 1) ≠ 0 → ∃ x ρ : ℝ, turned e t ≤ x ∧ x ≤ turned e (t + 1) ∧
        0 < ρ ∧ (α : ℂ) * e t + β * e (t + 1) = ρ * exp (x * I) * e 0 ∧
        (x = turned e t → β = 0) ∧ (x = turned e (t + 1) → α = 0) := by
    intro t ht α β hα hβ hne
    obtain ⟨r, hr, hrt⟩ := exists_eq_exp_turned h ht.le
    obtain ⟨r', hr', hrt'⟩ := exists_eq_exp_turned h (Nat.succ_le_of_lt ht)
    have hstep : turned e (t + 1) = turned e t + (e (t + 1) / e t).arg :=
      Finset.sum_range_succ _ t
    have hform : (α : ℂ) * e t + β * e (t + 1) = ((α * r : ℝ) + (β * r' : ℝ) *
        exp ((e (t + 1) / e t).arg * I)) * exp (turned e t * I) * e 0 := by
      generalize (e (t + 1) / e t).arg = θ at hstep
      rw [hrt, hrt', hstep]
      push_cast
      rw [add_mul _ _ I, exp_add]
      ring
    obtain ⟨x, ρ, hx0, hx1, hρ, hxe, hb, ha⟩ := exists_angle_of_combination
      (arg_mem_Ioo (h t ht)) (mul_nonneg hα hr.le) (mul_nonneg hβ hr'.le)
      (fun h0 => hne (by rw [hform, h0]; simp))
    refine ⟨turned e t + x, ρ, by linarith, by linarith, hρ, ?_, fun hx => ?_, fun hx => ?_⟩
    · rw [hform, hxe]; push_cast; rw [add_mul _ _ I, exp_add]; ring
    · exact (mul_eq_zero.1 (hb (by linarith))).resolve_right hr'.ne'
    · exact (mul_eq_zero.1 (ha (by linarith))).resolve_right hr.ne'
  obtain ⟨x, ρ, hx0, hx1, hρ, hxe, hxb, hxa⟩ := polar (by omega : t < m) hα hβ hne
  obtain ⟨y, σ, hy0, hy1, hσ, hye, hyb, hya⟩ := polar hs hα' hβ' (heq ▸ hne)
  have hexp : (ρ : ℂ) * exp (x * I) = σ * exp (y * I) :=
    mul_right_cancel₀ he0 (by rw [← hxe, ← hye, heq])
  have hρσ : ρ = σ := by
    simpa [norm_exp_ofReal_mul_I, abs_of_pos hρ, abs_of_pos hσ] using congrArg norm hexp
  rw [hρσ] at hexp
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (by exact_mod_cast hσ.ne' : (σ : ℂ) ≠ 0) hexp.symm)
  have hn' : y = x + n * (2 * π) := by
    have := congrArg im hn
    simpa using this
  have hmid : turned e (t + 1) ≤ turned e s := by
    rcases (Nat.succ_le_of_lt hts).eq_or_lt with h' | h'
    · exact (congrArg (turned e) h').le
    · exact (turned_lt_turned h h' hs.le).le
  have hzero : turned e 0 = 0 := by simp [turned]
  have htop : turned e (s + 1) ≤ 2 * π := by
    rcases (Nat.succ_le_of_lt hs).eq_or_lt with h' | h'
    · exact le_of_eq (by rw [show s + 1 = m from h', hsum])
    · exact hsum ▸ (turned_lt_turned h h' le_rfl).le
  have hbot : 0 ≤ turned e t := by
    rcases Nat.eq_zero_or_pos t with rfl | h'
    · exact hzero.ge
    · exact hzero ▸ (turned_lt_turned h h' (by omega)).le
  have hn0 : 0 ≤ n := by
    by_contra hneg
    have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
    nlinarith [Real.pi_pos]
  have hn1 : n ≤ 1 := by
    by_contra hbig
    have : (2 : ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
    nlinarith [Real.pi_pos]
  interval_cases n <;> push_cast at hn'
  · refine Or.inl ⟨?_, hxa (by linarith), hyb (by linarith)⟩
    by_contra hne'
    have := turned_lt_turned h (show t + 1 < s by omega) hs.le
    linarith
  · have ht0 : t = 0 := by
      by_contra hne'
      have := turned_lt_turned h (show 0 < t by omega) (by omega)
      linarith
    subst ht0
    refine Or.inr ⟨rfl, ?_, hxb (by linarith), hya (by linarith)⟩
    by_contra hne'
    have := turned_lt_turned h (show s + 1 < m by omega) le_rfl
    linarith

/-- Directions that all turn the same way. -/
def IsTurning (e : ℕ → ℂ) (m : ℕ) : Prop :=
  ((∀ t < m, 0 < (e (t + 1) / e t).im) ∨ ∀ t < m, (e (t + 1) / e t).im < 0) ∧
    ∑ t ∈ range m, |(e (t + 1) / e t).arg| = 2 * π

/-- Conjugation reverses the turning. -/
theorem turned_conj (h : ∀ t < m, (e (t + 1) / e t).im < 0) :
    turned (fun t => conj (e t)) m = ∑ t ∈ range m, |(e (t + 1) / e t).arg| := by
  refine Finset.sum_congr rfl fun t ht => ?_
  have hneg := arg_neg_iff.2 (h t (mem_range.1 ht))
  rw [← map_div₀, arg_conj, if_neg (by linarith [Real.pi_pos]), abs_of_neg hneg]

/-- Turning directions reduce to anticlockwise ones by conjugation. -/
theorem IsTurning.cases (he : IsTurning e m) :
    ((∀ t < m, 0 < (e (t + 1) / e t).im) ∧ turned e m = 2 * π) ∨
      (∀ t < m, 0 < ((fun t => conj (e t)) (t + 1) / (fun t => conj (e t)) t).im) ∧
        turned (fun t => conj (e t)) m = 2 * π := by
  rcases he.1 with h | h
  · refine Or.inl ⟨h, he.2 ▸ Finset.sum_congr rfl fun t ht => ?_⟩
    exact (abs_of_nonneg (arg_nonneg_iff.2 (h t (mem_range.1 ht)).le)).symm
  · refine Or.inr ⟨fun t ht => ?_, (turned_conj h).trans he.2⟩
    rw [← map_div₀, conj_im]
    linarith [h t ht]

/-- The sectors between turning directions cover the plane. -/
theorem exists_mem_sector (he : IsTurning e m) (w : ℂ) :
    ∃ t < m, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ w = α * e t + β * e (t + 1) := by
  rcases he.cases with ⟨h, hs⟩ | ⟨h, hs⟩
  · exact exists_mem_sector_of_pos h hs w
  · obtain ⟨t, ht, α, β, hα, hβ, hw⟩ := exists_mem_sector_of_pos h hs (conj w)
    exact ⟨t, ht, α, β, hα, hβ, (starRingEnd ℂ).injective (by simpa using hw)⟩

/-- Two sectors between turning directions share at most a side. -/
theorem sector_overlap (he : IsTurning e m) {t s : ℕ} (hts : t < s) (hs : s < m)
    {α β α' β' : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hα' : 0 ≤ α') (hβ' : 0 ≤ β')
    (heq : (α : ℂ) * e t + β * e (t + 1) = α' * e s + β' * e (s + 1))
    (hne : (α : ℂ) * e t + β * e (t + 1) ≠ 0) :
    s = t + 1 ∧ α = 0 ∧ β' = 0 ∨ t = 0 ∧ s + 1 = m ∧ β = 0 ∧ α' = 0 := by
  rcases he.cases with ⟨h, hsum⟩ | ⟨h, hsum⟩
  · exact sector_overlap_of_pos h hsum hts hs hα hβ hα' hβ' heq hne
  · refine sector_overlap_of_pos h hsum hts hs hα hβ hα' hβ' ?_ fun h0 => hne ?_
    · simpa using congrArg conj heq
    · exact (starRingEnd ℂ).injective (by simpa using h0)

end Canon.IdealGluing

end
