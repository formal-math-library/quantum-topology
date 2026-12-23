/-
Formal solutions of linear equations with a regular singular point converge.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Formal solutions at a regular singular point

Let `A k` be the coefficients of an analytic family `A` of operators.  If the vectors `c D` satisfy
`(D + a) c D = ∑ A k c (D - k)`, the formal equation `t F' = A(t) F` for `F = t ^ a ∑ t ^ D c D`,
then they grow at most geometrically.  The sum of such a series can be differentiated termwise.

## Main results

* `FarTopology.ConformalBlocks.exists_norm_le_pow_of_regularSingular`: the growth of the
  coefficients, at a rate which depends only on that of the operators.
* `FarTopology.ConformalBlocks.hasDerivAt_rpow_smul_powerSeries`: the derivative of the sum.
-/

noncomputable section

open Finset Filter
open scoped Topology

namespace FarTopology.ConformalBlocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A formal solution at a regular singular point grows at most geometrically.** -/
theorem exists_norm_le_pow_of_regularSingular {A : ℕ → E →L[ℂ] E} {M R : ℝ} (hR : 0 ≤ R)
    (hA : ∀ k, ‖A k‖ ≤ M * R ^ k) (a : ℂ) {c : ℕ → E}
    (hc : ∀ D : ℕ, ((D : ℂ) + a) • c D = ∑ k ∈ range (D + 1), A k (c (D - k))) :
    ∃ C : ℝ, ∀ D, ‖c D‖ ≤ C * (2 * R + 1) ^ D := by
  have hM : 0 ≤ M := (norm_nonneg (A 0)).trans (by simpa using hA 0)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (‖a‖ + 2 * M + 1)
  refine ⟨∑ j ∈ range (n₀ + 1), ‖c j‖, fun D => ?_⟩
  set C := ∑ j ∈ range (n₀ + 1), ‖c j‖
  set S := 2 * R + 1
  have hC : 0 ≤ C := sum_nonneg fun j _ => norm_nonneg _
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    obtain hD | hD := le_or_gt D n₀
    · exact (single_le_sum (f := fun j => ‖c j‖) (fun j _ => norm_nonneg _)
        (mem_range.2 (Nat.lt_succ_of_le hD))).trans
          (le_mul_of_one_le_right hC (one_le_pow₀ (by simp only [S]; linarith)))
    · have hDr : (n₀ : ℝ) ≤ D := by exact_mod_cast hD.le
      have hnorm : (D : ℝ) - ‖a‖ ≤ ‖(D : ℂ) + a‖ := by
        simpa using norm_sub_norm_le (D : ℂ) (-a)
      have hhead : ‖A 0 (c D)‖ ≤ M * ‖c D‖ :=
        (A 0).le_of_opNorm_le (by simpa using hA 0) _
      have htail : ‖∑ k ∈ range D, A (k + 1) (c (D - (k + 1)))‖ ≤ M * (C * S ^ D) := by
        have hgeom : ∑ k ∈ range D, (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := by
          simp only [pow_succ', ← mul_sum]
          linarith [sum_geometric_two_le D]
        calc ‖∑ k ∈ range D, A (k + 1) (c (D - (k + 1)))‖
            ≤ ∑ k ∈ range D, M * (C * S ^ D) * (1 / 2) ^ (k + 1) := by
              refine norm_sum_le_of_le _ fun k hk => ?_
              have hk' : k + 1 ≤ D := mem_range.1 hk
              have hRS : R ≤ S * (1 / 2) := by simp only [S]; linarith
              calc ‖A (k + 1) (c (D - (k + 1)))‖
                  ≤ M * R ^ (k + 1) * (C * S ^ (D - (k + 1))) :=
                    (A (k + 1)).le_of_opNorm_le_of_le (hA _) (ih _
                        (Nat.sub_lt ((Nat.succ_pos _).trans_le hk') (Nat.succ_pos _)))
                _ ≤ M * (S * (1 / 2)) ^ (k + 1) * (C * S ^ (D - (k + 1))) := by
                    gcongr
                _ = M * (C * S ^ D) * (1 / 2) ^ (k + 1) := by
                    rw [mul_pow, ← pow_mul_pow_sub S hk']
                    ring
          _ ≤ M * (C * S ^ D) := by
            rw [← mul_sum]
            exact mul_le_of_le_one_right (by positivity) hgeom
      have hsum := congrArg (‖·‖) (hc D)
      simp only [norm_smul, sum_range_succ', Nat.sub_zero] at hsum
      have hle := hsum.le.trans ((norm_add_le _ _).trans (add_le_add htail hhead))
      refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < M + 1)
      nlinarith [mul_le_mul_of_nonneg_right hnorm (norm_nonneg (c D)), norm_nonneg (c D),
        show 0 ≤ C * S ^ D by positivity]

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- A power series with geometrically bounded coefficients has summable norms inside its disc. -/
theorem summable_norm_pow_smul {c : ℕ → E} {C S : ℝ} (hc : ∀ D, ‖c D‖ ≤ C * S ^ D) {z : ℂ}
    (hz : ‖z‖ * |S| < 1) : Summable fun D : ℕ => ‖z ^ D • c D‖ := by
  refine Summable.of_nonneg_of_le (fun D => norm_nonneg _) (fun D => ?_)
    ((summable_geometric_of_lt_one (by positivity) hz).mul_left |C|)
  rw [norm_smul, norm_pow, mul_pow, mul_left_comm, ← abs_pow, ← abs_mul]
  exact mul_le_mul_of_nonneg_left ((hc D).trans (le_abs_self _)) (by positivity)

/-- The derivative of `t ^ a ∑ t ^ D c D` inside the disc of convergence. -/
theorem hasDerivAt_rpow_smul_powerSeries {c : ℕ → E} {C S : ℝ}
    (hc : ∀ D, ‖c D‖ ≤ C * S ^ D) {t : ℝ} (ht : 0 < t) (htS : t * |S| < 1) (a : ℝ) :
    HasDerivAt (fun s : ℝ => ((s ^ a : ℝ) : ℂ) • ∑' D : ℕ, (s : ℂ) ^ D • c D)
      (((t ^ (a - 1) : ℝ) : ℂ) • ∑' D : ℕ, (t : ℂ) ^ D • (((D : ℂ) + a) • c D)) t := by
  obtain ⟨r, hr, hrS⟩ : ∃ r, t < r ∧ r * |S| < 1 := by
    have h : ∀ᶠ r in 𝓝[>] t, r * |S| < 1 :=
      nhdsWithin_le_nhds (((continuous_id.mul continuous_const).tendsto t).eventually_lt_const htS)
    obtain ⟨r, h₁, h₂⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨r, h₂, h₁⟩
  have hr0 : 0 < r := ht.trans hr
  have hterm : ∀ D : ℕ, ∀ s ∈ Set.Ioo 0 r,
      HasDerivAt (fun y : ℝ => ((y ^ a : ℝ) : ℂ) • ((y : ℂ) ^ D • c D))
        (((s ^ (a - 1) : ℝ) : ℂ) • ((s : ℂ) ^ D • (((D : ℂ) + a) • c D))) s := by
    intro D s hs
    have h := ((Real.hasDerivAt_rpow_const (p := a) (Or.inl hs.1.ne')).ofReal_comp.mul
      ((Complex.ofRealCLM.hasDerivAt (x := s)).pow D)).smul_const (c D)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [smul_smul])
    rw [smul_smul, smul_smul]
    congr 1
    have hsa : (s : ℝ) ^ a = s ^ (a - 1) * s := by
      rw [← Real.rpow_add_one hs.1.ne' (a - 1), sub_add_cancel]
    simp only [Complex.ofRealCLM_apply, hsa, Complex.ofReal_mul, Complex.ofReal_one, mul_one]
    cases D with
    | zero => simp; ring
    | succ D =>
      simp only [Nat.add_sub_cancel, pow_succ, Pi.pow_apply, Complex.ofRealCLM_apply]
      push_cast
      ring
  obtain ⟨l, hl, hlt⟩ := exists_between ht
  obtain ⟨B, hB⟩ : ∃ B, ∀ s ∈ Set.Ioo l r, |s ^ (a - 1)| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := l) (b := r)).exists_bound_of_continuousOn
      (f := fun s : ℝ => s ^ (a - 1))
      (ContinuousOn.rpow_const continuousOn_id fun s hs => Or.inl (hl.trans_le hs.1).ne')
    exact ⟨B, fun s hs => hB s ⟨hs.1.le, hs.2.le⟩⟩
  have hu : Summable fun D : ℕ => B * (|C| * ((D : ℝ) + |a|) * (r * |S|) ^ D) := by
    have h := ((summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖r * |S|‖ < 1 by rwa [Real.norm_of_nonneg (by positivity)])).add
        ((summable_geometric_of_lt_one (by positivity) hrS).mul_left |a|)).mul_left (B * |C|)
    exact h.congr fun D => by ring
  have hmem : t ∈ Set.Ioo l r := ⟨hlt, hr⟩
  have hbound : ∀ (D : ℕ), ∀ s ∈ Set.Ioo l r,
      ‖((s ^ (a - 1) : ℝ) : ℂ) • ((s : ℂ) ^ D • (((D : ℂ) + a) • c D))‖ ≤
        B * (|C| * ((D : ℝ) + |a|) * (r * |S|) ^ D) := by
    intro D s hs
    have hs0 : 0 < s := hl.trans hs.1
    simp only [norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos hs0, mul_pow]
    refine mul_le_mul (hB s hs) ?_ (by positivity) ((abs_nonneg _).trans (hB s hs))
    rw [show |C| * ((D : ℝ) + |a|) * (r ^ D * |S| ^ D) =
      r ^ D * (((D : ℝ) + |a|) * (|C| * |S| ^ D)) by ring]
    refine mul_le_mul (pow_le_pow_left₀ hs0.le hs.2.le D) (mul_le_mul ?_ ?_ (norm_nonneg _)
      (by positivity)) (by positivity) (by positivity)
    · exact (norm_add_le _ _).trans (by simp)
    · exact (hc D).trans ((le_abs_self _).trans (by rw [abs_mul, abs_pow]))
  have hsum : Summable fun D : ℕ => ((t ^ a : ℝ) : ℂ) • ((t : ℂ) ^ D • c D) :=
    ((summable_norm_pow_smul hc (z := (t : ℂ))
      (by rwa [Complex.norm_real, Real.norm_of_nonneg ht.le])).of_norm).const_smul _
  have h := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun D s hs => hterm D s ⟨hl.trans hs.1, hs.2⟩) hbound hmem hsum hmem
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · exact tsum_const_smul'' _
  · exact Eventually.of_forall fun s => (tsum_const_smul'' _).symm

end FarTopology.ConformalBlocks
