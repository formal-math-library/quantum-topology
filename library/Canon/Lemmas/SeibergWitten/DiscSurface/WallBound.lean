/-
The walls behind the edges of a holomorphic disc are bounded.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bounded walls

The coefficients of a wall change slowly in the time, and more and more slowly at the ends of the
disc. So they are bounded.

## Main result

* `SeibergWitten.DiscSurface.exists_forall_abs_wall_le`: the coefficients are bounded.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

/-- A function of the time is bounded if its logarithm changes by an integrable rate. -/
private theorem abs_le_of_deriv_le {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) {A C κ : ℝ}
    (hA : 0 < A) (hC : 0 ≤ C) (hκ : 0 < κ)
    (h : ∀ t, |f' t| ≤ C * Real.exp (-κ * |t|) * (A + |f t|)) (t : ℝ) :
    |f t| ≤ (A + |f 0|) * Real.exp (2 * C / κ) := by
  wlog ht : 0 ≤ t generalizing f f' t
  · have h1 (t : ℝ) : HasDerivAt (fun t => f (-t)) (-f' (-t)) t :=
      ((hf (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
    have h2 := this h1 (fun t => by simpa using h (-t)) (-t) (by linarith)
    simpa using h2
  have h0 (t : ℝ) : 0 < A ^ 2 + f t ^ 2 := by positivity
  have h1 (t : ℝ) : HasDerivAt (fun t => Real.log (A ^ 2 + f t ^ 2) +
      3 * C / κ * Real.exp (-κ * t))
      (2 * f t * f' t / (A ^ 2 + f t ^ 2) - 3 * C * Real.exp (-κ * t)) t := by
    have h1 := (((hf t).fun_pow 2).const_add (A ^ 2)).log (h0 t).ne'
    have h2 := (((hasDerivAt_id t).const_mul (-κ)).exp).const_mul (3 * C / κ)
    refine (h1.add h2).congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
    ring
  have h2 := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ => (h1 t).continuousAt.continuousWithinAt)
    (fun t _ => (h1 t).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [interior_Ici] at ht
      rw [(h1 t).deriv, sub_nonpos, div_le_iff₀ (h0 t)]
      have h2 := h t
      rw [abs_of_pos (show 0 < t from ht)] at h2
      have h3 := le_abs_self (f t * f' t)
      rw [abs_mul] at h3
      have h4 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (f t))
      have h5 : |f t| * (A + |f t|) ≤ 3 / 2 * (A ^ 2 + f t ^ 2) := by
        nlinarith [sq_nonneg (A - |f t|), sq_abs (f t)]
      have h6 := mul_le_mul_of_nonneg_left h5 (mul_nonneg hC (Real.exp_pos (-κ * t)).le)
      linarith) self_mem_Ici ht ht
  have h3 : Real.log (A ^ 2 + f t ^ 2) ≤ Real.log (A ^ 2 + f 0 ^ 2) + 3 * C / κ := by
    have h4 : 0 ≤ 3 * C / κ * Real.exp (-κ * t) := by positivity
    simp only [mul_zero, Real.exp_zero, mul_one] at h2
    linarith
  have h4 : A ^ 2 + f t ^ 2 ≤ (A ^ 2 + f 0 ^ 2) * Real.exp (3 * C / κ) := by
    rwa [← Real.log_le_log_iff (h0 t) (mul_pos (h0 0) (Real.exp_pos _)),
      Real.log_mul (h0 0).ne' (Real.exp_pos _).ne', Real.log_exp]
  have h5 : Real.exp (3 * C / κ) ≤ Real.exp (2 * C / κ) ^ 2 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ hκ]
    push_cast
    field_simp
    linarith
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
  rw [mul_pow]
  have h6 : A ^ 2 + f 0 ^ 2 ≤ (A + |f 0|) ^ 2 := by nlinarith [sq_abs (f 0), abs_nonneg (f 0)]
  have h7 := mul_le_mul h6 h5 (Real.exp_pos _).le (sq_nonneg _)
  nlinarith [sq_nonneg A]

/-- **Walls are bounded**, if they change more and more slowly for large times. -/
theorem exists_forall_abs_wall_le {K κ ℓ r : ℝ} (hK : 0 < K) (hκ : 0 < κ) (hr : 0 < r) {p q : ℂ}
    {B U T : Set ℝ} {m c : ℂ → ℝ} (hU : IsOpen U)
    (h : ∀ (J : Set ℝ) (κ' : ℝ), IsOpen J → 0 ≤ κ' → (∀ x ∈ J, K * Real.exp (-κ * |x|) ≤ κ') →
      ∃ S, IsWalled K κ' ℓ r p q {z | z.im ∈ J ∧ z.re ∈ U} B m c S)
    (hT : IsCompact T) (hTU : T ⊆ U) : ∃ M, ∀ z : ℂ, z.re ∈ T → |m z| ≤ M ∧ |c z| ≤ M := by
  obtain ⟨S, hS⟩ := h univ K isOpen_univ hK.le fun x _ =>
    mul_le_of_le_one_right hK.le (Real.exp_le_one_iff.2 (by nlinarith [abs_nonneg x]))
  have hUo : IsOpen {z : ℂ | z.im ∈ univ ∧ z.re ∈ U} := by
    simp only [mem_univ, true_and]
    exact hU.preimage continuous_re
  have hm (z : ℂ) (hz : z.re ∈ U) : HasFDerivAt m (fderiv ℝ m z) z :=
    ((hS.contDiffOn_mass.contDiffAt (hUo.mem_nhds ⟨mem_univ _, hz⟩)).differentiableAt
      (by simp)).hasFDerivAt
  -- the values at the time zero
  obtain ⟨M₀, hM₀⟩ := hT.exists_bound_of_continuousOn (f := fun x : ℝ => m x) fun x hx =>
    ((hm x (hTU hx)).continuousAt.comp (f := fun x : ℝ => (x : ℂ))
      continuous_ofReal.continuousAt).continuousWithinAt
  refine ⟨max ((K / r + M₀) * Real.exp (2 * (K * Real.exp κ) / κ)) (K / r), fun z hz => ?_⟩
  have hzU := hTU hz
  have hKr : 0 < K / r := div_pos hK hr
  by_cases hz1 : z.re ∈ Icc 0 ℓ
  · obtain ⟨h1, h2, -⟩ := hS.page z ⟨mem_univ _, hzU⟩ hz1
    rw [h1, h2, abs_zero]
    exact ⟨hKr.le.trans (le_max_right _ _), hKr.le.trans (le_max_right _ _)⟩
  constructor
  · refine le_trans ?_ (le_max_left _ _)
    have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => m ⟨z.re, t⟩) (fderiv ℝ m ⟨z.re, t⟩ I) t := by
      have h2 : HasDerivAt (fun t : ℝ => (⟨z.re, t⟩ : ℂ)) I t := by
        have h3 := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (z.re : ℂ)
        refine (h3.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun x => ?_)
        simp [mk_eq_add_mul_I]
      exact (hm ⟨z.re, t⟩ hzU).comp_hasDerivAt t h2
    have h2 := abs_le_of_deriv_le h1 hKr (C := K * Real.exp κ) (by positivity) hκ (fun t => ?_) z.im
    · refine h2.trans (mul_le_mul_of_nonneg_right (by gcongr; exact hM₀ z.re hz) (by positivity))
    · obtain ⟨S', hS'⟩ := h {x | |t| - 1 < |x|} (K * Real.exp κ * Real.exp (-κ * |t|))
        (isOpen_lt continuous_const continuous_abs) (by positivity) fun x hx => by
          rw [mul_assoc, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hK.le
          nlinarith [mul_pos hκ (sub_pos.2 (show |t| - 1 < |x| from hx))]
      have ht : (⟨z.re, t⟩ : ℂ) ∈ {w : ℂ | w.im ∈ {x : ℝ | |t| - 1 < |x|} ∧ w.re ∈ U} :=
        ⟨show |t| - 1 < |t| from sub_one_lt _, hzU⟩
      by_cases hzB : z.re ∈ B
      · exact (hS'.layer _ ht hzB).2.2.1
      · refine (hS'.mass _ ht hzB hz1).2.2.1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        linarith [le_abs_self (m ⟨z.re, t⟩)]
  · refine le_trans ?_ (le_max_right _ _)
    by_cases hzB : z.re ∈ B
    · exact (hS.layer z ⟨mem_univ _, hzU⟩ hzB).2.1
    · rw [(hS.mass z ⟨mem_univ _, hzU⟩ hzB hz1).2.1, abs_zero]
      exact hKr.le

end SeibergWitten.DiscSurface
