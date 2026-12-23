/-
Log-convexity of solutions of differential inequalities: zeros propagate in both directions.
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Log-convexity

Let `h ≥ 0` and `g` be functions on an interval with `|h' - 2 g| ≤ K h` and, where `h` is
positive, `g' h - g h' ≥ -L h (|g| + h)`.  Then the inverse hyperbolic sine of the quotient `g / h`
decreases at most at the rate `2 |L|` where `h` is positive, so `log h` has a slope bounded below
towards the future and above towards the past: `h` vanishes everywhere or nowhere.  This is the
argument of Agmon.

## Main results

* `FarTopology.InstantonClosed.eq_zero_of_logConvex`: a zero spreads over the interval.
-/

open Set Filter
open scoped Topology

namespace FarTopology.InstantonClosed

variable {h h' g g' : ℝ → ℝ} {a b K L : ℝ}

/-- On an interval on whose interior and right end `h` is positive it is positive at the left
end. -/
theorem pos_left_of_logConvex (hh : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hK : ∀ t ∈ Icc a b, |h' t - 2 * g t| ≤ K * h t)
    (hL : ∀ t ∈ Icc a b, 0 < h t → -(L * h t * (|g t| + h t)) ≤ g' t * h t - g t * h' t)
    (hab : a < b) (hpos : ∀ t ∈ Ioc a b, 0 < h t) : 0 < h a := by
  have hQd : ∀ t ∈ Ioc a b, HasDerivAt (fun s => Real.arsinh (g s / h s) + 2 * |L| * s)
      ((√(1 + (g t / h t) ^ 2))⁻¹ * ((g' t * h t - g t * h' t) / h t ^ 2) + 2 * |L|) t :=
    fun t ht => by
    have hdiv := (hg t (Ioc_subset_Icc_self ht)).fun_div (hh t (Ioc_subset_Icc_self ht))
      (hpos t ht).ne'
    exact ((Real.hasDerivAt_arsinh _).comp t hdiv).fun_add
      (by simpa using (hasDerivAt_id t).const_mul (2 * |L|))
  have hQm : MonotoneOn (fun s => Real.arsinh (g s / h s) + 2 * |L| * s) (Ioc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc a b)
      (fun t ht => (hQd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hQd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have ht' : t ∈ Ioc a b := interior_subset ht
    have hp := hpos t ht'
    set S := √(1 + (g t / h t) ^ 2)
    have hS1 : 1 ≤ S := Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
    have hSQ : |g t| ≤ S * h t := by
      have h1 : |g t / h t| ≤ S :=
        Real.abs_le_sqrt (le_add_of_nonneg_left zero_le_one)
      rwa [abs_div, abs_of_pos hp, div_le_iff₀ hp] at h1
    have h2 : -(2 * |L| * S * h t ^ 2) ≤ g' t * h t - g t * h' t := by
      refine le_trans ?_ (hL t (Ioc_subset_Icc_self ht') hp)
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self L)
          (mul_nonneg hp.le (add_nonneg (abs_nonneg (g t)) hp.le)),
        mul_le_mul_of_nonneg_left (add_le_add hSQ (le_mul_of_one_le_left hp.le hS1))
          (mul_nonneg (abs_nonneg L) hp.le)]
    rw [← mul_div_assoc, div_add' _ _ _ (pow_ne_zero 2 hp.ne')]
    refine div_nonneg ?_ (sq_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (Real.sqrt_nonneg _) : 0 ≤ S⁻¹)
    rw [mul_neg, show S⁻¹ * (2 * |L| * S * h t ^ 2) = 2 * |L| * h t ^ 2 by
      field_simp] at h3
    linarith
  set B := Real.sinh (Real.arsinh (g b / h b) + 2 * |L| * (b - a))
  set N := 2 * B + K
  set m := fun s => h s * Real.exp (-(N * s)) with hm
  have hmd : ∀ t ∈ Icc a b, HasDerivAt m ((h' t - N * h t) * Real.exp (-(N * t))) t := fun t ht =>
    ((hh t ht).mul ((((hasDerivAt_id t).const_mul N).fun_neg).exp)).congr_deriv (by
      simp only [id_eq, mul_one]; ring)
  have hmono : AntitoneOn m (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
      (fun t ht => (hmd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hmd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    have hp := hpos t (Ioo_subset_Ioc_self ht)
    have hQ : Real.arsinh (g t / h t) + 2 * |L| * t ≤ Real.arsinh (g b / h b) + 2 * |L| * b :=
      hQm (Ioo_subset_Ioc_self ht) ⟨hab, le_rfl⟩ ht.2.le
    have hgt : g t ≤ B * h t := by
      refine (div_le_iff₀ hp).1 ?_
      rw [← Real.sinh_arsinh (g t / h t)]
      exact Real.sinh_le_sinh.2 (by nlinarith [abs_nonneg L, ht.1])
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have hr := (abs_le.1 (hK t (Ioo_subset_Icc_self ht))).2
    have hN : N * h t = 2 * (B * h t) + K * h t := by simp only [N]; ring
    linarith
  have h1 : m b ≤ m a := hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab.le
  exact (mul_pos_iff_of_pos_right (Real.exp_pos _)).1
    ((mul_pos (hpos b ⟨hab, le_rfl⟩) (Real.exp_pos _)).trans_le h1)

/-- A zero spreads to the right. -/
theorem eq_zero_right_of_logConvex (hh : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hK : ∀ t ∈ Icc a b, |h' t - 2 * g t| ≤ K * h t)
    (hL : ∀ t ∈ Icc a b, 0 < h t → -(L * h t * (|g t| + h t)) ≤ g' t * h t - g t * h' t)
    (hab : a ≤ b) (h0 : ∀ t ∈ Icc a b, 0 ≤ h t) (ha : h a = 0) : h b = 0 := by
  by_contra hb
  have hcont : ContinuousOn h (Icc a b) := fun t ht => (hh t ht).continuousAt.continuousWithinAt
  set S := Icc a b ∩ h ⁻¹' {0}
  have hS : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hbdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  have hc : sSup S ∈ S := hS.csSup_mem ⟨a, left_mem_Icc.2 hab, ha⟩ hbdd
  have hcb : sSup S < b := lt_of_le_of_ne hc.1.2 fun he => hb (he ▸ hc.2)
  have hsub : Icc (sSup S) b ⊆ Icc a b := Icc_subset_Icc hc.1.1 le_rfl
  have := pos_left_of_logConvex (fun t ht => hh t (hsub ht)) (fun t ht => hg t (hsub ht))
    (fun t ht => hK t (hsub ht)) (fun t ht => hL t (hsub ht)) hcb fun t ht =>
      lt_of_le_of_ne (h0 t (hsub (Ioc_subset_Icc_self ht))) fun he =>
        not_le.2 ht.1 (le_csSup hbdd ⟨hsub (Ioc_subset_Icc_self ht), he.symm⟩)
  exact this.ne' hc.2

/-- **Log-convexity**: a zero spreads over the whole interval. -/
theorem eq_zero_of_logConvex (hh : ∀ t ∈ Icc a b, HasDerivAt h (h' t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g' t) t)
    (hK : ∀ t ∈ Icc a b, |h' t - 2 * g t| ≤ K * h t)
    (hL : ∀ t ∈ Icc a b, 0 < h t → -(L * h t * (|g t| + h t)) ≤ g' t * h t - g t * h' t)
    (h0 : ∀ t ∈ Icc a b, 0 ≤ h t) {c t : ℝ} (hc : c ∈ Icc a b) (hc0 : h c = 0)
    (ht : t ∈ Icc a b) : h t = 0 := by
  rcases le_total c t with hct | hct
  · have hsub : Icc c t ⊆ Icc a b := Icc_subset_Icc hc.1 ht.2
    exact eq_zero_right_of_logConvex (fun s hs => hh s (hsub hs)) (fun s hs => hg s (hsub hs))
      (fun s hs => hK s (hsub hs)) (fun s hs => hL s (hsub hs)) hct (fun s hs => h0 s (hsub hs)) hc0
  -- the reflected functions
  have hsub : ∀ s ∈ Icc (-c) (-t), -s ∈ Icc a b := fun s hs =>
    ⟨by linarith [hs.2, ht.1], by linarith [hs.1, hc.2]⟩
  have hneg : ∀ {f f' : ℝ → ℝ}, (∀ s ∈ Icc a b, HasDerivAt f (f' s) s) →
      ∀ s ∈ Icc (-c) (-t), HasDerivAt (fun r => f (-r)) (-f' (-s)) s := fun hf s hs => by
    simpa [Function.comp_def] using (hf _ (hsub s hs)).scomp s (hasDerivAt_neg s)
  have hkey := eq_zero_right_of_logConvex (h := fun s => h (-s)) (g := fun s => -g (-s))
    (h' := fun s => -h' (-s)) (g' := fun s => g' (-s)) (K := K) (L := L) (hneg hh)
    (fun s hs => by simpa using (hneg hg s hs).fun_neg)
    (fun s hs => by
      rw [← abs_neg]
      convert hK _ (hsub s hs) using 2
      ring)
    (fun s hs hp => by rw [abs_neg]; exact (hL _ (hsub s hs) hp).trans_eq (by ring))
    (neg_le_neg hct) (fun s hs => h0 _ (hsub s hs)) (by simpa using hc0)
  simpa using hkey

end FarTopology.InstantonClosed
