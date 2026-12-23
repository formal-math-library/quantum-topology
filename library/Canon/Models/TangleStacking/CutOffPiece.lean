import Canon.Models.TangleStacking.SmallPerturbation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Group.Bounded

open Set Metric

noncomputable section

namespace TangleStacking

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a cut-off move `y ↦ β y • w y` has norm at most `½` everywhere, when
`0 ≤ β ≤ 1`, the support of `β` lies in `K`, `‖Dβ‖ ≤ L`, and on `K` `‖w‖ ≤ 1 / (4 (L + 1))` and
`‖Dw‖ ≤ ¼`. -/
theorem norm_fderiv_cutoff_le {β : E → ℝ} {w : E → E} {K : Set E} {L : ℝ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hβ0 : ∀ x, 0 ≤ β x) (hβ1 : ∀ x, β x ≤ 1) (hsupp : tsupport β ⊆ K) (hL0 : 0 ≤ L)
    (hL : ∀ x, ‖fderiv ℝ β x‖ ≤ L) (hw0 : ∀ x ∈ K, ‖w x‖ ≤ 1 / (4 * (L + 1)))
    (hw1 : ∀ x ∈ K, ‖fderiv ℝ w x‖ ≤ 1 / 4) (x : E) :
    ‖fderiv ℝ (fun y => β y • w y) x‖ ≤ 1 / 2 := by
  have hβd : Differentiable ℝ β := hβ.differentiable (by simp)
  have hwd : Differentiable ℝ w := hw.differentiable (by simp)
  rw [fderiv_fun_smul (hβd x) (hwd x)]
  by_cases hx : x ∈ K
  · have hq : L * (1 / (4 * (L + 1))) ≤ 1 / 4 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc ‖β x • fderiv ℝ w x + (fderiv ℝ β x).smulRight (w x)‖
        ≤ ‖β x • fderiv ℝ w x‖ + ‖(fderiv ℝ β x).smulRight (w x)‖ := norm_add_le _ _
      _ = |β x| * ‖fderiv ℝ w x‖ + ‖fderiv ℝ β x‖ * ‖w x‖ := by
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply, Real.norm_eq_abs]
      _ ≤ 1 * (1 / 4) + L * (1 / (4 * (L + 1))) :=
        add_le_add
          (mul_le_mul (by rw [abs_of_nonneg (hβ0 x)]; exact hβ1 x) (hw1 x hx) (norm_nonneg _)
            zero_le_one)
          (mul_le_mul (hL x) (hw0 x hx) (norm_nonneg _) hL0)
      _ ≤ 1 / 2 := by linarith
  · have hxs : x ∉ tsupport β := fun h => hx (hsupp h)
    have h0 : β x = 0 := image_eq_zero_of_notMem_tsupport hxs
    have h1 : fderiv ℝ β x = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hxs
    simp [h0, h1]

/-- A cut-off move `x ↦ x + β x • w x` under the bounds of `norm_fderiv_cutoff_le` has a smooth
two-sided inverse. -/
theorem exists_inverse_cutoff [CompleteSpace E] [Nontrivial E] {β : E → ℝ} {w : E → E}
    {K : Set E} {L : ℝ}
    (hβ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β) (hw : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w)
    (hβ0 : ∀ x, 0 ≤ β x) (hβ1 : ∀ x, β x ≤ 1) (hsupp : tsupport β ⊆ K) (hL0 : 0 ≤ L)
    (hL : ∀ x, ‖fderiv ℝ β x‖ ≤ L) (hw0 : ∀ x ∈ K, ‖w x‖ ≤ 1 / (4 * (L + 1)))
    (hw1 : ∀ x ∈ K, ‖fderiv ℝ w x‖ ≤ 1 / 4) :
    ∃ ψ : E → E, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ ∧ (∀ p, ψ (p + β p • w p) = p) ∧
      ∀ p, ψ p + β (ψ p) • w (ψ p) = p :=
  exists_smooth_inverse_add (V := fun y => β y • w y) (hβ.smul hw)
    (norm_fderiv_cutoff_le hβ hw hβ0 hβ1 hsupp hL0 hL hw0 hw1)

/-- In a finite-dimensional space, a compact set `C` has a cut-off function: smooth, with values
in `[0, 1]`, equal to one on `C`, with compact support, and with bounded differential. -/
theorem exists_cutoff [FiniteDimensional ℝ E] {C : Set E} (hC : IsCompact C) :
    ∃ β : E → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) β ∧ (∀ x, 0 ≤ β x) ∧ (∀ x, β x ≤ 1) ∧
      (∀ x ∈ C, β x = 1) ∧ IsCompact (tsupport β) ∧
      ∃ L, 0 ≤ L ∧ ∀ x, ‖fderiv ℝ β x‖ ≤ L := by
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  let f : ContDiffBump (0 : E) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f := f.contDiff
  obtain ⟨L, hL⟩ := (hs.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (f.hasCompactSupport.fderiv (𝕜 := ℝ))
  refine ⟨f, hs, fun x => f.nonneg, fun x => f.le_one, fun x hx => ?_, f.hasCompactSupport,
    max L 0, le_max_right _ _, fun x => (hL x).trans (le_max_left _ _)⟩
  apply f.one_of_mem_closedBall
  have h := hR hx
  rw [mem_closedBall] at h ⊢
  show dist x 0 ≤ |R| + 1
  linarith [le_abs_self R]

end TangleStacking
