import Canon.Models.AnnulusTwist.Raw

noncomputable section

namespace AnnulusTwist

open Set unitInterval
open scoped Manifold

/-- Every point of the top circle lies in the boundary of the annulus. -/
theorem pt_one_mem_boundary (θ : ℝ) : pt θ 1 ∈ model.boundary F := by
  rw [boundary_product (𝓡 1)]
  refine ⟨mem_univ _, Or.inr ?_⟩
  exact Subtype.ext (by rw [Icc.coe_top]; exact coe_hgt (by norm_num) le_rfl)

theorem owed_boundary_holds : owed_boundary := fun _ =>
  ⟨pt_one_mem_boundary _, pt_one_mem_boundary _, pt_one_mem_boundary _⟩

/-- The twist by `-s` undoes the twist by `s`. -/
theorem tau_neg_tau (s : ℝ) (x : F) : tau (-s) (tau s x) = x := by
  simp only [tau, mul_assoc, ← Circle.exp_add]
  simp

theorem owed_tau_holds : owed_tau := by
  refine ⟨?_, fun s => ?_⟩
  · unfold tau bump
    fun_prop
  · refine ⟨Function.LeftInverse.injective (g := tau (-s)) (tau_neg_tau s), fun y =>
      ⟨tau (-s) y, ?_⟩⟩
    simpa using tau_neg_tau (-s) y

theorem owed_stationary_holds : owed_stationary := by
  intro x hx t _
  by_cases hh : (x.2 : ℝ) < 0
  · have hm : max (x.2 : ℝ) 0 = 0 := max_eq_right hh.le
    simp [Jfun, g, U, V, hm, hgt_coe]
  · by_cases hθ : |ang x| ≤ 1
    · exfalso
      apply hx
      refine ⟨(⟨(ang x + 1) / 2, by linarith [(abs_le.1 hθ).1], by linarith [(abs_le.1 hθ).2]⟩,
        ⟨x.2, by linarith, x.2.2.2⟩), Prod.ext ?_ ?_⟩
      · simp only [Dfun, pt]
        rw [show 2 * ((ang x + 1) / 2) - 1 = ang x by ring]
        exact Circle.exp_arg x.1
      · exact hgt_coe x.2
    · have hd : delta (ang x) = 0 := by simp [delta, hθ]
      have ht0 : tent (ang x) = 0 := by
        rw [tent, max_eq_left (by linarith [not_le.1 hθ]), mul_zero]
      have hU : U t x = x := by simp [U, hd]
      simp [Jfun, g, hU, V, ht0, hgt_coe]

/-- The tent takes values in `[0, 1/4]`. -/
theorem tent_mem (θ : ℝ) : 0 ≤ tent θ ∧ tent θ ≤ 1 / 4 := by
  have h0 : 0 ≤ max 0 (1 / 2 - |θ|) := le_max_left _ _
  have h1 : max 0 (1 / 2 - |θ|) ≤ 1 / 2 := max_le (by norm_num) (by linarith [abs_nonneg θ])
  refine ⟨mul_nonneg (by norm_num [c]) h0, ?_⟩
  rw [tent, c]
  linarith

/-- The squeezed height `h - k h⁺`, `0 ≤ k ≤ 1/4`, stays in `[-1, 1]`. -/
theorem squeeze_mem {k h : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1 / 4) (h0 : -1 ≤ h) (h1 : h ≤ 1) :
    -1 ≤ h - k * max h 0 ∧ h - k * max h 0 ≤ 1 := by
  rcases le_or_gt 0 h with hh | hh
  · rw [max_eq_left hh]
    constructor <;> nlinarith
  · rw [max_eq_right hh.le]
    constructor <;> linarith

theorem owed_injective_V_holds : owed_injective_V := by
  intro s x y hxy
  have h1 : x.1 = y.1 := by simpa [V] using congrArg Prod.fst hxy
  have ha : ang x = ang y := by simp [ang, h1]
  have h2 := congrArg (fun p : F => (p.2 : ℝ)) hxy
  simp only [V, ha] at h2
  obtain ⟨t0, t1⟩ := tent_mem (ang y)
  have hk0 : 0 ≤ (s : ℝ) * tent (ang y) := mul_nonneg s.2.1 t0
  have hk1 : (s : ℝ) * tent (ang y) ≤ 1 / 4 := by nlinarith [s.2.1, s.2.2]
  obtain ⟨x0, x1⟩ := squeeze_mem hk0 hk1 x.2.2.1 x.2.2.2
  obtain ⟨y0, y1⟩ := squeeze_mem hk0 hk1 y.2.2.1 y.2.2.2
  rw [coe_hgt x0 x1, coe_hgt y0 y1] at h2
  refine Prod.ext h1 (Subtype.ext ?_)
  rcases le_or_gt 0 (x.2 : ℝ) with hx | hx <;> rcases le_or_gt 0 (y.2 : ℝ) with hy | hy
  · rw [max_eq_left hx, max_eq_left hy] at h2
    nlinarith
  · rw [max_eq_left hx, max_eq_right hy.le] at h2
    nlinarith
  · rw [max_eq_right hx.le, max_eq_left hy] at h2
    nlinarith
  · rw [max_eq_right hx.le, max_eq_right hy.le] at h2
    linarith

end AnnulusTwist
