/-
A strand that makes a kink.
-/
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A kink

The curves `kinkCurve κ` run from the bottom to the top of a box.  For `κ < 1` their projections to
the `(x, z)`-plane are embedded, for `κ = 1` the projection has a cusp, and for `1 < κ ≤ 2` it
crosses itself once.

## Main definitions

* `FurtherTheorems.TangleMovie.kinkBump`: a smooth bump.
* `FurtherTheorems.TangleMovie.kinkCurve`: the curves.
-/

open Set Filter
open scoped ContDiff Topology

namespace FurtherTheorems.TangleMovie

section Bump

/-- A smooth even bump, `1` at `0` and `0` outside the interval `(-1, 1)`. -/
noncomputable def kinkBump (s : ℝ) : ℝ := Real.exp 1 * expNegInvGlue (1 - s ^ 2)

theorem contDiff_kinkBump : ContDiff ℝ ∞ kinkBump :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (by fun_prop))

theorem kinkBump_neg (s : ℝ) : kinkBump (-s) = kinkBump s := by rw [kinkBump, kinkBump, neg_sq]

theorem kinkBump_of_ge {s : ℝ} (h : 1 ≤ s ^ 2) : kinkBump s = 0 := by
  rw [kinkBump, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

theorem kinkBump_of_lt {s : ℝ} (h : s ^ 2 < 1) : kinkBump s = Real.exp (1 - (1 - s ^ 2)⁻¹) := by
  rw [kinkBump, expNegInvGlue, if_neg (by linarith), ← Real.exp_add, ← sub_eq_add_neg]

theorem kinkBump_zero : kinkBump 0 = 1 := by
  rw [kinkBump_of_lt (by norm_num)]
  norm_num

theorem kinkBump_nonneg (s : ℝ) : 0 ≤ kinkBump s :=
  mul_nonneg (Real.exp_pos 1).le (expNegInvGlue.nonneg _)

theorem sq_lt_one_of_kinkBump_ne_zero {s : ℝ} (h : kinkBump s ≠ 0) : s ^ 2 < 1 := by
  by_contra hcon
  exact h (kinkBump_of_ge (not_lt.1 hcon))

/-- Inside the interval the bump determines the square of its argument. -/
theorem sq_eq_of_kinkBump_eq {s t : ℝ} (h : kinkBump s = kinkBump t) (h0 : kinkBump s ≠ 0) :
    s ^ 2 = t ^ 2 := by
  have hs := sq_lt_one_of_kinkBump_ne_zero h0
  have ht := sq_lt_one_of_kinkBump_ne_zero (h ▸ h0)
  rw [kinkBump_of_lt hs, kinkBump_of_lt ht, Real.exp_eq_exp, sub_right_inj, inv_inj] at h
  linarith

theorem kinkBump_lt_one {s : ℝ} (h : s ≠ 0) : kinkBump s < 1 := by
  have hs : 0 < s ^ 2 := by positivity
  rcases lt_or_ge (s ^ 2) 1 with h1 | h1
  · rw [kinkBump_of_lt h1, Real.exp_lt_one_iff, sub_neg]
    exact one_lt_inv_iff₀.2 ⟨by linarith, by linarith⟩
  · rw [kinkBump_of_ge h1]
    exact one_pos

theorem kinkBump_le_one (s : ℝ) : kinkBump s ≤ 1 := by
  by_cases h : s = 0
  · rw [h, kinkBump_zero]
  · exact (kinkBump_lt_one h).le

/-- The derivative of the bump vanishes only at `0` and where the bump vanishes. -/
theorem deriv_kinkBump_ne_zero {s : ℝ} (h0 : s ≠ 0) (h : kinkBump s ≠ 0) :
    deriv kinkBump s ≠ 0 := by
  have hs := sq_lt_one_of_kinkBump_ne_zero h
  have h1 : kinkBump =ᶠ[𝓝 s] fun s => Real.exp (1 - (1 - s ^ 2)⁻¹) := by
    have ho : IsOpen {s : ℝ | s ^ 2 < 1} := isOpen_lt (by fun_prop) continuous_const
    filter_upwards [ho.mem_nhds hs] with t ht using kinkBump_of_lt ht
  have h2 : 1 - s ^ 2 ≠ 0 := by linarith
  have h3 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (-(2 * s)) s := by
    simpa using (hasDerivAt_pow 2 s).const_sub 1
  have h4 : HasDerivAt (fun s : ℝ => Real.exp (1 - (1 - s ^ 2)⁻¹)) _ s :=
    ((h3.inv h2).const_sub 1).exp
  rw [h1.deriv_eq, h4.deriv]
  refine mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.2 (div_ne_zero ?_ (pow_ne_zero 2 h2)))
  simpa using h0

theorem deriv_kinkBump_of_ge {s : ℝ} (h : kinkBump s = 0) : deriv kinkBump s = 0 :=
  IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => by rw [h]; exact kinkBump_nonneg t)

theorem deriv_kinkBump_zero : deriv kinkBump 0 = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun t => by
    rw [kinkBump_zero]
    exact kinkBump_le_one t)

theorem deriv_kinkBump_neg (s : ℝ) : deriv kinkBump (-s) = -deriv kinkBump s := by
  have h : kinkBump = fun s => kinkBump (-s) := funext fun s => (kinkBump_neg s).symm
  conv_rhs => rw [h, deriv_comp_neg, neg_neg]

/-- The bump takes every value between `0` and `1`. -/
theorem exists_kinkBump_eq {b : ℝ} (h0 : 0 < b) (h1 : b < 1) :
    ∃ s ∈ Ioo (0 : ℝ) 1, kinkBump s = b := by
  obtain ⟨s, hs, h⟩ := intermediate_value_Icc' zero_le_one contDiff_kinkBump.continuous.continuousOn
    (show b ∈ Icc (kinkBump 1) (kinkBump 0) by
      rw [kinkBump_zero, kinkBump_of_ge (by norm_num)]
      exact ⟨h0.le, h1.le⟩)
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 ?_, lt_of_le_of_ne hs.2 ?_⟩, h⟩
  · rintro rfl
    rw [kinkBump_zero] at h
    exact h1.ne' h
  · rintro rfl
    rw [kinkBump_of_ge (by norm_num)] at h
    exact h0.ne h

end Bump

section Curve

/-- The strand that makes a kink: the parameter `κ` grows from `0`, and the kink appears at
`κ = 1`. -/
noncomputable def kinkCurve (κ u : ℝ) : ℝ × ℝ × ℝ :=
  (1 + kinkBump (4 * u - 2) / 4, (4 * u - 2) * kinkBump (4 * u - 2) / 4,
    1 / 2 + (4 * u - 2) * (1 - κ * kinkBump (4 * u - 2)) / 4)

theorem contDiff_kinkCurve : ContDiff ℝ ∞ fun q : ℝ × ℝ => kinkCurve q.1 q.2 := by
  have h := contDiff_kinkBump
  unfold kinkCurve
  fun_prop

theorem hasDerivAt_kinkCurve (κ u : ℝ) : HasDerivAt (kinkCurve κ) (deriv kinkBump (4 * u - 2),
    kinkBump (4 * u - 2) + (4 * u - 2) * deriv kinkBump (4 * u - 2),
    1 - κ * (kinkBump (4 * u - 2) + (4 * u - 2) * deriv kinkBump (4 * u - 2))) u := by
  have hs : HasDerivAt (fun u : ℝ => 4 * u - 2) 4 u := by
    simpa using ((hasDerivAt_id u).const_mul 4).sub_const 2
  have hb : HasDerivAt (fun u : ℝ => kinkBump (4 * u - 2)) (deriv kinkBump (4 * u - 2) * 4) u :=
    ((contDiff_kinkBump.differentiable (by simp)) _).hasDerivAt.comp u hs
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
  · exact ((hb.div_const 4).const_add 1).congr_deriv (by ring)
  · exact ((hs.mul hb).div_const 4).congr_deriv (by ring)
  · exact (((hs.mul ((hb.const_mul κ).const_sub 1)).div_const 4).const_add (1 / 2)).congr_deriv
      (by ring)

/-- Near its ends the strand is vertical. -/
theorem kinkCurve_of_ge (κ : ℝ) {u : ℝ} (h : u ≤ 1 / 4 ∨ 3 / 4 ≤ u) :
    kinkCurve κ u = (1, 0, u) := by
  have h1 : 1 ≤ (4 * u - 2) ^ 2 := by rcases h with h | h <;> nlinarith
  rw [kinkCurve, kinkBump_of_ge h1]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ring

/-- The double points of the projection of the strand: two different parameters `u` and `v` with the
same projection add up to `1`, and the bump takes the value `1 / κ` there. -/
theorem eq_one_sub_of_proj_eq {κ u v : ℝ} (hx : (kinkCurve κ u).1 = (kinkCurve κ v).1)
    (hz : (kinkCurve κ u).2.2 = (kinkCurve κ v).2.2) (h : u ≠ v) :
    v = 1 - u ∧ κ * kinkBump (4 * u - 2) = 1 := by
  have h1 : kinkBump (4 * u - 2) = kinkBump (4 * v - 2) := by
    simp only [kinkCurve] at hx
    linarith
  simp only [kinkCurve, ← h1] at hz
  have h2 : (u - v) * (1 - κ * kinkBump (4 * u - 2)) = 0 := by linarith
  have h3 := (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h)
  have h4 : kinkBump (4 * u - 2) ≠ 0 := fun h4 => by
    rw [h4] at h3
    norm_num at h3
  refine ⟨?_, by linarith⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (sq_eq_of_kinkBump_eq h1 h4) with h5 | h5
  · exact absurd (by linarith) h
  · linarith

theorem kinkCurve_injective (κ : ℝ) : Function.Injective (kinkCurve κ) := by
  intro u v h
  by_contra hne
  obtain ⟨h1, h2⟩ := eq_one_sub_of_proj_eq (congrArg Prod.fst h)
    (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h) hne
  have h3 : (4 * u - 2) * kinkBump (4 * u - 2) / 4 = (4 * v - 2) * kinkBump (4 * v - 2) / 4 :=
    congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  rw [h1, show 4 * (1 - u) - 2 = -(4 * u - 2) by ring, kinkBump_neg] at h3
  have h4 : kinkBump (4 * u - 2) ≠ 0 := fun h4 => by
    rw [h4] at h2
    norm_num at h2
  have h5 : (4 * u - 2) * kinkBump (4 * u - 2) = 0 := by linarith
  have h6 := (mul_eq_zero.1 h5).resolve_right h4
  exact hne (by linarith)

/-- The projection of the strand is regular, except for a cusp if `κ = 1`. -/
theorem deriv_kinkCurve_ne_zero {κ : ℝ} (hκ : κ ≠ 1) (u : ℝ) :
    (deriv (kinkCurve κ) u).1 ≠ 0 ∨ (deriv (kinkCurve κ) u).2.2 ≠ 0 := by
  rw [(hasDerivAt_kinkCurve κ u).deriv]
  by_cases h0 : kinkBump (4 * u - 2) = 0
  · right
    simp [h0, deriv_kinkBump_of_ge h0]
  · by_cases h1 : 4 * u - 2 = 0
    · right
      simp only [h1, kinkBump_zero, deriv_kinkBump_zero]
      intro h
      exact hκ (by linarith)
    · exact Or.inl (deriv_kinkBump_ne_zero h1 h0)

end Curve

end FurtherTheorems.TangleMovie
