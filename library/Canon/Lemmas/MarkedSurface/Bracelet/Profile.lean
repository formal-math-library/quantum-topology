/-
The profile of a bracelet: a smooth periodic function with one ascent and one descent.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Field.Periodic

/-!
# The profile of a bracelet

The `k`-th bracelet of a loop runs `k` times around an annulus at the height `h t`, where the
profile `h` is a smooth function of period `k` whose derivative is positive on `(0, k - 1/2)` and
negative on `(k - 1/2, k)`.  This file gives such a function in closed form, and draws the
consequences of the two conditions on the derivative that count the double points of the
bracelet.

* `MarkedSurface.braceletProfile k`: the function
  `1/2 - sin² (π (t + 1/2) / k) / (sin² (π t / k) + sin² (π (t + 1/2) / k))`, which is a profile.
* `MarkedSurface.exists_unique_profile_meet`: for `i < k - 1` the branches `h (τ + i)` and
  `h (τ + k - 1)` of a profile meet at exactly one `τ` in `(1/2, 1)`.
* `MarkedSurface.profile_meet_normal_form`: two branches `h (x + n₁)` and `h (x + n₂)` of a
  profile, with `n₁ - n₂` not a multiple of `k`, meet only at such a point.
-/

open Set
open scoped Real ContDiff

namespace MarkedSurface

/-! ### The standard profile -/

/-- The standard profile of a `k`-th bracelet: the function
`1/2 - sin² (π (t + 1/2) / k) / (sin² (π t / k) + sin² (π (t + 1/2) / k))`. -/
noncomputable def braceletProfile (k : ℕ) (t : ℝ) : ℝ :=
  1 / 2 - Real.sin (π * (t + 1 / 2) / k) ^ 2 /
    (Real.sin (π * t / k) ^ 2 + Real.sin (π * (t + 1 / 2) / k) ^ 2)

/-- The denominator of the standard profile is positive. -/
theorem braceletProfile_denom_pos {k : ℕ} (hk : 0 < k) (t : ℝ) :
    0 < Real.sin (π * t / k) ^ 2 + Real.sin (π * (t + 1 / 2) / k) ^ 2 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hε : 0 < Real.sin (π / (2 * k)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hb : π * (t + 1 / 2) / k = π * t / k + π / (2 * k) := by
    field_simp
  rw [hb, Real.sin_add]
  by_contra hcon
  have h0 : Real.sin (π * t / k) ^ 2 + (Real.sin (π * t / k) * Real.cos (π / (2 * k)) +
      Real.cos (π * t / k) * Real.sin (π / (2 * k))) ^ 2 = 0 :=
    le_antisymm (not_lt.1 hcon) (by positivity)
  have h1 : Real.sin (π * t / k) = 0 := by
    nlinarith [sq_nonneg (Real.sin (π * t / k)),
      sq_nonneg (Real.sin (π * t / k) * Real.cos (π / (2 * k)) +
        Real.cos (π * t / k) * Real.sin (π / (2 * k)))]
  rw [h1] at h0
  have h2 : Real.cos (π * t / k) * Real.sin (π / (2 * k)) = 0 := by
    nlinarith [sq_nonneg (Real.cos (π * t / k) * Real.sin (π / (2 * k)))]
  have h3 : Real.cos (π * t / k) = 0 := by
    rcases mul_eq_zero.1 h2 with h | h
    · exact h
    · exact absurd h hε.ne'
  have h4 := Real.sin_sq_add_cos_sq (π * t / k)
  rw [h1, h3] at h4
  norm_num at h4

/-- The standard profile is smooth. -/
theorem contDiff_braceletProfile {k : ℕ} (hk : 0 < k) : ContDiff ℝ ∞ (braceletProfile k) := by
  unfold braceletProfile
  refine contDiff_const.sub (ContDiff.div ?_ ?_ fun t => (braceletProfile_denom_pos hk t).ne')
  · exact (Real.contDiff_sin.comp (by fun_prop)).pow 2
  · exact ((Real.contDiff_sin.comp (by fun_prop)).pow 2).add
      ((Real.contDiff_sin.comp (by fun_prop)).pow 2)

/-- The standard profile has period `k`. -/
theorem periodic_braceletProfile {k : ℕ} (hk : 0 < k) :
    Function.Periodic (braceletProfile k) k := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  intro t
  have h1 : π * (t + k) / k = π * t / k + π := by field_simp
  have h2 : π * (t + k + 1 / 2) / k = π * (t + 1 / 2) / k + π := by field_simp; ring
  unfold braceletProfile
  rw [h1, h2, Real.sin_add_pi, Real.sin_add_pi, neg_sq, neg_sq]

/-- The standard profile takes its values in `[-1/2, 1/2]`, inside the interval `(-1, 1)`. -/
theorem braceletProfile_mem_Ioo {k : ℕ} (hk : 0 < k) (t : ℝ) :
    braceletProfile k t ∈ Ioo (-1 : ℝ) 1 := by
  have hD := braceletProfile_denom_pos hk t
  have h0 : 0 ≤ Real.sin (π * (t + 1 / 2) / k) ^ 2 /
      (Real.sin (π * t / k) ^ 2 + Real.sin (π * (t + 1 / 2) / k) ^ 2) := by positivity
  have h1 : Real.sin (π * (t + 1 / 2) / k) ^ 2 /
      (Real.sin (π * t / k) ^ 2 + Real.sin (π * (t + 1 / 2) / k) ^ 2) ≤ 1 := by
    rw [div_le_one hD]
    nlinarith [sq_nonneg (Real.sin (π * t / k))]
  unfold braceletProfile
  constructor <;> linarith

/-- The derivative of the standard profile has the sign of `sin (π t / k) sin (π (t + 1/2) / k)`:
it is that product times a positive number. -/
theorem exists_deriv_braceletProfile {k : ℕ} (hk : 0 < k) (t : ℝ) :
    ∃ C : ℝ, 0 < C ∧ deriv (braceletProfile k) t =
      C * (Real.sin (π * t / k) * Real.sin (π * (t + 1 / 2) / k)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hD := braceletProfile_denom_pos hk t
  have hε : 0 < Real.sin (π / (2 * k)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have hA : HasDerivAt (fun t : ℝ => Real.sin (π * t / k) ^ 2)
      (2 * Real.sin (π * t / k) ^ (2 - 1) * (Real.cos (π * t / k) * (π / k))) t := by
    have h1 : HasDerivAt (fun t : ℝ => π * t / k) (π / k) t := by
      simpa using ((hasDerivAt_id t).const_mul π).div_const (k : ℝ)
    exact (h1.sin).pow 2
  have hB : HasDerivAt (fun t : ℝ => Real.sin (π * (t + 1 / 2) / k) ^ 2)
      (2 * Real.sin (π * (t + 1 / 2) / k) ^ (2 - 1) *
        (Real.cos (π * (t + 1 / 2) / k) * (π / k))) t := by
    have h1 : HasDerivAt (fun t : ℝ => π * (t + 1 / 2) / k) (π / k) t := by
      simpa using (((hasDerivAt_id t).add_const (1 / 2 : ℝ)).const_mul π).div_const (k : ℝ)
    exact (h1.sin).pow 2
  have hq := hB.div (hA.add hB) hD.ne'
  have hh : HasDerivAt (braceletProfile k) _ t := hq.const_sub (1 / 2)
  rw [hh.deriv]
  refine ⟨2 * (π / k) * Real.sin (π / (2 * k)) /
    (Real.sin (π * t / k) ^ 2 + Real.sin (π * (t + 1 / 2) / k) ^ 2) ^ 2, by positivity, ?_⟩
  have hsub : Real.sin (π / (2 * k)) = Real.sin (π * (t + 1 / 2) / k) * Real.cos (π * t / k) -
      Real.cos (π * (t + 1 / 2) / k) * Real.sin (π * t / k) := by
    rw [← Real.sin_sub]
    congr 1
    field_simp
    ring
  rw [hsub]
  simp only [Pi.add_apply]
  field_simp
  ring

/-- The derivative of the standard profile is positive on `(0, k - 1/2)`. -/
theorem deriv_braceletProfile_pos {k : ℕ} (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) (k - 1 / 2)) : 0 < deriv (braceletProfile k) t := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨C, hC, h⟩ := exists_deriv_braceletProfile hk t
  rw [h]
  have h1 : 0 < Real.sin (π * t / k) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) ?_
    rw [div_lt_iff₀ hk0]
    nlinarith [Real.pi_pos, ht.2]
  have h2 : 0 < Real.sin (π * (t + 1 / 2) / k) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by have := ht.1; positivity) ?_
    rw [div_lt_iff₀ hk0]
    exact mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.1 ht.2) Real.pi_pos
  positivity

/-- The derivative of the standard profile is negative on `(k - 1/2, k)`. -/
theorem deriv_braceletProfile_neg {k : ℕ} (hk : 0 < k) {t : ℝ}
    (ht : t ∈ Ioo (k - 1 / 2 : ℝ) k) : deriv (braceletProfile k) t < 0 := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨C, hC, h⟩ := exists_deriv_braceletProfile hk t
  rw [h]
  have ht0 : 0 < t := by linarith [ht.1]
  have h1 : 0 < Real.sin (π * t / k) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    rw [div_lt_iff₀ hk0]
    exact mul_lt_mul_of_pos_left ht.2 Real.pi_pos
  have h2 : Real.sin (π * (t + 1 / 2) / k) < 0 := by
    have h3 : π * (t + 1 / 2) / k = π * (t + 1 / 2 - k) / k + π := by field_simp; ring
    rw [h3, Real.sin_add_pi, neg_lt_zero]
    refine Real.sin_pos_of_pos_of_lt_pi ?_ ?_
    · have : 0 < t + 1 / 2 - k := sub_pos.2 (sub_lt_iff_lt_add.1 ht.1)
      positivity
    · rw [div_lt_iff₀ hk0]
      nlinarith [Real.pi_pos, ht.2]
  have h4 : Real.sin (π * t / k) * Real.sin (π * (t + 1 / 2) / k) < 0 :=
    mul_neg_of_pos_of_neg h1 h2
  exact mul_neg_of_pos_of_neg hC h4

/-! ### The branches of a profile -/

section profile

variable {k : ℕ} {h : ℝ → ℝ}

/-- A profile is strictly increasing on `[0, k - 1/2]`. -/
theorem strictMonoOn_profile (hc : Continuous h)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t) :
    StrictMonoOn h (Icc (0 : ℝ) (k - 1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn (by rwa [interior_Icc])

/-- A profile is strictly decreasing on `[k - 1/2, k]`. -/
theorem strictAntiOn_profile (hc : Continuous h)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) :
    StrictAntiOn h (Icc (k - 1 / 2 : ℝ) k) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _) hc.continuousOn (by rwa [interior_Icc])

/-- Every real number differs by an integer multiple of `k` from a number in `[0, k)`. -/
theorem exists_sub_mul_mem_Ico (hk : 0 < k) (a : ℝ) : ∃ q : ℤ, a - q * k ∈ Ico (0 : ℝ) k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨⌊a / k⌋, ?_, ?_⟩
  · have h1 := Int.floor_le (a / k)
    rw [le_div_iff₀ hk0] at h1
    exact sub_nonneg.2 h1
  · have h1 := Int.lt_floor_add_one (a / k)
    rw [div_lt_iff₀ hk0] at h1
    linarith

/-- The derivative of a function of period `k` has period `k`. -/
theorem periodic_deriv (hper : Function.Periodic h k) : Function.Periodic (deriv h) k := by
  intro t
  have h1 : (fun x => h (x + k)) = h := funext hper
  rw [← deriv_comp_add_const, h1]

/-- Two parameters `s < t` of the period `[0, k)` at which a profile takes the same value lie on
the two sides of `k - 1/2`, and `s` is not `0`. -/
theorem profile_eq_imp (hc : Continuous h) (hper : Function.Periodic h k)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) k)
    (ht : t ∈ Ico (0 : ℝ) k) (hst : s < t) (heq : h s = h t) :
    0 < s ∧ s < k - 1 / 2 ∧ (k : ℝ) - 1 / 2 < t := by
  have hmono := strictMonoOn_profile hc hpos
  have hanti := strictAntiOn_profile hc hneg
  have h1 : (k : ℝ) - 1 / 2 < t := by
    by_contra hcon
    have := hmono ⟨hs.1, by linarith⟩ ⟨ht.1, not_lt.1 hcon⟩ hst
    exact this.ne heq
  have h2 : s < k - 1 / 2 := by
    by_contra hcon
    have := hanti ⟨not_lt.1 hcon, hs.2.le⟩ ⟨h1.le, ht.2.le⟩ hst
    exact this.ne' heq
  refine ⟨lt_of_le_of_ne hs.1 fun h0 => ?_, h2, h1⟩
  have h3 := hanti ⟨h1.le, ht.2.le⟩ ⟨sub_le_self _ (by norm_num), le_rfl⟩ ht.2
  have h4 : h k = h 0 := by simpa using hper 0
  rw [h4, h0, heq] at h3
  exact lt_irrefl _ h3

/-- Two parameters `s < t` of the period `[0, k)` that differ by an integer and at which a
profile takes the same value: `t = τ + k - 1` and `s = τ + i` with `τ` in `(1/2, 1)` and
`i < k - 1`; the profile ascends at `s` and descends at `t`. -/
theorem profile_meet_aux (hc : Continuous h) (hper : Function.Periodic h k)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) {s t : ℝ} (hs : s ∈ Ico (0 : ℝ) k)
    (ht : t ∈ Ico (0 : ℝ) k) (hst : s < t) (heq : h s = h t) {j : ℤ} (hj : t - s = j) :
    ∃ i : ℕ, i + 1 < k ∧ t - (k - 1) ∈ Ioo (1 / 2 : ℝ) 1 ∧ s = t - (k - 1) + i ∧
      0 < deriv h s ∧ deriv h t < 0 := by
  obtain ⟨h0, h1, h2⟩ := profile_eq_imp hc hper hpos hneg hs ht hst heq
  have hj1 : (1 : ℤ) ≤ j := by
    have : (0 : ℝ) < j := by rw [← hj]; linarith
    exact_mod_cast this
  have hj2 : j < k := by
    have : (j : ℝ) < k := by rw [← hj]; linarith [hs.1, ht.2]
    exact_mod_cast this
  refine ⟨(k - 1 - j).toNat, ?_, ⟨by linarith, by linarith [ht.2]⟩, ?_, hpos s ⟨h0, h1⟩,
    hneg t ⟨h2, ht.2⟩⟩
  · omega
  · have h3 : (((k - 1 - j).toNat : ℤ) : ℝ) = (k : ℝ) - 1 - j := by
      rw [Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    have h4 : (((k - 1 - j).toNat : ℕ) : ℝ) = (((k - 1 - j).toNat : ℤ) : ℝ) := by push_cast; rfl
    rw [h4, h3]
    linarith

/-- Two branches `h (x + n₁)`, `h (x + n₂)` of a profile, with `n₁ - n₂` not a multiple of `k`,
take the same value at `x` only if `x = τ + m` for some `τ` in `(1/2, 1)` and some integer `m`
such that the branches `h (τ + i)` and `h (τ + k - 1)` meet at `τ`, for some `i < k - 1`, with
the same value; and then the two branches have different slopes at `x`. -/
theorem profile_meet_normal_form (hk : 0 < k) (hc : Continuous h)
    (hper : Function.Periodic h k) (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) {x : ℝ} {n₁ n₂ : ℤ}
    (hne : ¬ (k : ℤ) ∣ n₁ - n₂) (heq : h (x + n₁) = h (x + n₂)) :
    ∃ (i : ℕ) (τ : ℝ) (m : ℤ), i + 1 < k ∧ τ ∈ Ioo (1 / 2 : ℝ) 1 ∧ x = τ + m ∧
      h (τ + i) = h (τ + (k - 1)) ∧ h (x + n₁) = h (τ + i) ∧
      deriv h (x + n₁) ≠ deriv h (x + n₂) := by
  obtain ⟨q₁, hq₁⟩ := exists_sub_mul_mem_Ico hk (x + n₁)
  obtain ⟨q₂, hq₂⟩ := exists_sub_mul_mem_Ico hk (x + n₂)
  have hv₁ : h (x + n₁ - q₁ * k) = h (x + n₁) := hper.sub_int_mul_eq q₁
  have hv₂ : h (x + n₂ - q₂ * k) = h (x + n₂) := hper.sub_int_mul_eq q₂
  have hd₁ : deriv h (x + n₁ - q₁ * k) = deriv h (x + n₁) := (periodic_deriv hper).sub_int_mul_eq q₁
  have hd₂ : deriv h (x + n₂ - q₂ * k) = deriv h (x + n₂) := (periodic_deriv hper).sub_int_mul_eq q₂
  have hneq : x + n₁ - q₁ * k ≠ x + n₂ - q₂ * k := by
    intro h0
    have h1 : ((n₁ - n₂ : ℤ) : ℝ) = ((k * (q₁ - q₂) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact hne ⟨q₁ - q₂, by exact_mod_cast h1⟩
  rcases lt_or_gt_of_ne hneq with hlt | hlt
  · obtain ⟨i, hi, hτ, hsi, hds, hdt⟩ := profile_meet_aux hc hper hpos hneg hq₁ hq₂ hlt
      (by rw [hv₁, hv₂, heq]) (j := n₂ - q₂ * k - (n₁ - q₁ * k)) (by push_cast; ring)
    refine ⟨i, x + n₂ - q₂ * k - (k - 1), q₂ * k - n₂ + (k - 1), hi, hτ, by push_cast; ring, ?_,
      ?_, ?_⟩
    · rw [← hsi, hv₁, heq, ← hv₂]
      congr 1
      ring
    · rw [← hsi, hv₁]
    · rw [← hd₁, ← hd₂]
      exact (hdt.trans hds).ne'
  · obtain ⟨i, hi, hτ, hsi, hds, hdt⟩ := profile_meet_aux hc hper hpos hneg hq₂ hq₁ hlt
      (by rw [hv₁, hv₂, heq]) (j := n₁ - q₁ * k - (n₂ - q₂ * k)) (by push_cast; ring)
    refine ⟨i, x + n₁ - q₁ * k - (k - 1), q₁ * k - n₁ + (k - 1), hi, hτ, by push_cast; ring, ?_,
      ?_, ?_⟩
    · rw [← hsi, hv₂, ← heq, ← hv₁]
      congr 1
      exact le_antisymm (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl)
    · rw [← hsi, hv₂, heq]
    · rw [← hd₁, ← hd₂]
      exact (hdt.trans hds).ne

/-- Two branches `h (x + a)`, `h (x + b)` of a profile, with `a - b` not a multiple of `k`, take
the same value at `x` only if the parameters `x + a` and `x + b`, reduced to the period `[0, k)`,
lie on the two sides of `k - 1/2`. -/
theorem profile_opposite_sides (hc : Continuous h) (hper : Function.Periodic h k)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) {x : ℝ} {a b : ℤ}
    (hab : ¬ (k : ℤ) ∣ a - b) (heq : h (x + a) = h (x + b)) {qa qb : ℤ}
    (hqa : x + a - qa * k ∈ Ico (0 : ℝ) k) (hqb : x + b - qb * k ∈ Ico (0 : ℝ) k) :
    (x + a - qa * k - (k - 1 / 2)) * (x + b - qb * k - (k - 1 / 2)) < 0 := by
  have hva : h (x + a - qa * k) = h (x + a) := hper.sub_int_mul_eq qa
  have hvb : h (x + b - qb * k) = h (x + b) := hper.sub_int_mul_eq qb
  have hneq : x + a - qa * k ≠ x + b - qb * k := by
    intro h0
    have h1 : ((a - b : ℤ) : ℝ) = ((k * (qa - qb) : ℤ) : ℝ) := by
      push_cast
      linarith
    exact hab ⟨qa - qb, by exact_mod_cast h1⟩
  rcases lt_or_gt_of_ne hneq with hlt | hlt
  · obtain ⟨-, h1, h2⟩ := profile_eq_imp hc hper hpos hneg hqa hqb hlt (by rw [hva, hvb, heq])
    exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
  · obtain ⟨-, h1, h2⟩ := profile_eq_imp hc hper hpos hneg hqb hqa hlt (by rw [hva, hvb, heq])
    exact mul_neg_of_pos_of_neg (sub_pos.2 h2) (by linarith)

/-- No three branches of a profile meet: if `h (x + n₁) = h (x + n₂) = h (x + n₃)`, then two of
the three integers differ by a multiple of `k`. -/
theorem profile_no_triple (hk : 0 < k) (hc : Continuous h) (hper : Function.Periodic h k)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) {x : ℝ} {n₁ n₂ n₃ : ℤ}
    (h12 : h (x + n₁) = h (x + n₂)) (h23 : h (x + n₂) = h (x + n₃)) :
    (k : ℤ) ∣ n₁ - n₂ ∨ (k : ℤ) ∣ n₂ - n₃ ∨ (k : ℤ) ∣ n₁ - n₃ := by
  by_contra hcon
  rw [not_or, not_or] at hcon
  obtain ⟨hn12, hn23, hn13⟩ := hcon
  obtain ⟨q₁, hq₁⟩ := exists_sub_mul_mem_Ico hk (x + n₁)
  obtain ⟨q₂, hq₂⟩ := exists_sub_mul_mem_Ico hk (x + n₂)
  obtain ⟨q₃, hq₃⟩ := exists_sub_mul_mem_Ico hk (x + n₃)
  have ha := profile_opposite_sides hc hper hpos hneg hn12 h12 hq₁ hq₂
  have hb := profile_opposite_sides hc hper hpos hneg hn23 h23 hq₂ hq₃
  have hd := profile_opposite_sides hc hper hpos hneg hn13 (h12.trans h23) hq₁ hq₃
  generalize x + n₁ - q₁ * k - (k - 1 / 2) = σ₁ at ha hd
  generalize x + n₂ - q₂ * k - (k - 1 / 2) = σ₂ at ha hb
  generalize x + n₃ - q₃ * k - (k - 1 / 2) = σ₃ at hb hd
  have he := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg ha hb) hd
  have hsq : σ₁ * σ₂ * (σ₂ * σ₃) * (σ₁ * σ₃) = (σ₁ * σ₂ * σ₃) ^ 2 := by ring
  rw [hsq] at he
  exact absurd he (not_lt.2 (sq_nonneg _))

/-- For `i < k - 1` the branches `h (τ + i)` and `h (τ + k - 1)` of a profile meet at exactly one
`τ` in `(1/2, 1)`. -/
theorem exists_unique_profile_meet (hc : Continuous h) (hper : Function.Periodic h k)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t)
    (hneg : ∀ t ∈ Ioo (k - 1 / 2 : ℝ) k, deriv h t < 0) {i : ℕ} (hi : i + 1 < k) :
    ∃! τ : ℝ, τ ∈ Ioo (1 / 2 : ℝ) 1 ∧ h (τ + i) = h (τ + (k - 1)) := by
  have hmono := strictMonoOn_profile hc hpos
  have hanti := strictAntiOn_profile hc hneg
  have hik : (i : ℝ) + 1 + 1 ≤ k := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hcont : ContinuousOn (fun τ : ℝ => h (τ + i) - h (τ + (k - 1))) (Icc (1 / 2 : ℝ) 1) :=
    (by fun_prop : Continuous fun τ : ℝ => h (τ + i) - h (τ + (k - 1))).continuousOn
  have h1 : h (1 / 2 + i) - h (1 / 2 + ((k : ℝ) - 1)) < 0 := by
    have := hmono (a := 1 / 2 + i) (b := 1 / 2 + ((k : ℝ) - 1))
        ⟨add_nonneg (by norm_num) (Nat.cast_nonneg _), by linarith⟩
      ⟨by linarith, by linarith⟩ (by linarith)
    exact sub_neg.2 this
  have h2 : 0 < h (1 + i) - h (1 + ((k : ℝ) - 1)) := by
    have h3 := hmono (a := 0) (b := 1 + i) ⟨le_rfl, by linarith⟩
        ⟨add_nonneg zero_le_one (Nat.cast_nonneg _), by linarith⟩
      (add_pos_of_pos_of_nonneg zero_lt_one (Nat.cast_nonneg _))
    have h4 : h (1 + ((k : ℝ) - 1)) = h 0 := by
      rw [show (1 : ℝ) + ((k : ℝ) - 1) = 0 + k by ring]
      exact hper 0
    exact sub_pos.2 (h4.le.trans_lt h3)
  obtain ⟨τ, hτ, hτ0⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1) hcont
    (show (0 : ℝ) ∈ Ioo _ _ from ⟨h1, h2⟩)
  refine ⟨τ, ⟨hτ, by simpa [sub_eq_zero] using hτ0⟩, ?_⟩
  rintro τ' ⟨hτ', hτ'0⟩
  have hτ00 : h (τ + i) = h (τ + (k - 1)) := by simpa [sub_eq_zero] using hτ0
  by_contra hne
  have aux : ∀ {a b : ℝ}, a ∈ Ioo (1 / 2 : ℝ) 1 → b ∈ Ioo (1 / 2 : ℝ) 1 → a < b →
      h (a + i) = h (a + (k - 1)) → h (b + i) = h (b + (k - 1)) → False := by
    intro a b ha hb hab hae hbe
    have h5 := hmono (a := a + i) (b := b + i)
        ⟨add_nonneg (le_trans (by norm_num) ha.1.le) (Nat.cast_nonneg _), by linarith [ha.2]⟩
      ⟨add_nonneg (le_trans (by norm_num) hb.1.le) (Nat.cast_nonneg _), by linarith [hb.2]⟩
          (add_lt_add_of_lt_of_le hab le_rfl)
    have h6 := hanti (a := a + ((k : ℝ) - 1)) (b := b + ((k : ℝ) - 1))
      ⟨by linarith [ha.1], le_sub_iff_add_le'.1 (sub_le_sub le_rfl ha.2.le)⟩
          ⟨by linarith [hb.1], le_sub_iff_add_le'.1
          (sub_le_sub le_rfl hb.2.le)⟩
      (add_lt_add_of_lt_of_le hab le_rfl)
    exact h5.not_ge ((hbe.trans_le h6.le).trans_eq hae.symm)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact aux hτ' hτ hlt hτ'0 hτ00
  · exact aux hτ hτ' hlt hτ00 hτ'0

/-- The meeting points of the branches `h (τ + i)`, `i < k - 1`, with the branch `h (τ + k - 1)`
of a profile are pairwise different: if two of them have the same abscissa `τ` in `(1/2, 1)` and
the same height, then they belong to the same `i`. -/
theorem profile_meet_injective (hc : Continuous h)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) (k - 1 / 2), 0 < deriv h t) {i i' : ℕ} (hi : i + 1 < k)
    (hi' : i' + 1 < k) {τ : ℝ} (hτ : τ ∈ Ioo (1 / 2 : ℝ) 1) (heq : h (τ + i) = h (τ + i')) :
    i = i' := by
  have hmono := strictMonoOn_profile hc hpos
  have hik : (i : ℝ) + 1 + 1 ≤ k := by exact_mod_cast hi
  have hik' : (i' : ℝ) + 1 + 1 ≤ k := by exact_mod_cast hi'
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi0' : (0 : ℝ) ≤ i' := Nat.cast_nonneg i'
  have h1 : τ + i = τ + i' := hmono.injOn
      ⟨add_nonneg (le_trans (by norm_num) hτ.1.le) (Nat.cast_nonneg _), by linarith [hτ.2]⟩
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩ heq
  exact_mod_cast add_left_cancel h1

end profile

end MarkedSurface
