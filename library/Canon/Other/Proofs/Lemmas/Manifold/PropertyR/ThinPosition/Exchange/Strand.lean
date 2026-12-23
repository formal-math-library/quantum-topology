import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith

/-!
# The strand of a periodic function through a value

In a band of values free of critical points a periodic function runs from each point monotonically
to every value of the band.

## Main results

* `Canon.ThinPosition.exists_strand_forward`, `Canon.ThinPosition.exists_strand`
-/

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Canon.ThinPosition

/-- A periodic function rising at a point rises on to every value above it below which it has no
critical value. -/
theorem exists_strand_forward {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1) {t v : ℝ}
    (hd : 0 < deriv f t) (hv : f t ≤ v) (hreg : ∀ x, f x ∈ Icc (f t) v → deriv f x ≠ 0) :
    ∃ u ∈ Ico t (t + 1), f u = v ∧ ∀ x ∈ Icc t u, 0 < deriv f x ∧ f x ∈ Icc (f t) v := by
  have hdc : Continuous (deriv f) := (contDiff_infty_iff_deriv.1 hf).2.continuous
  have hfc := hf.continuous
  set A : Set ℝ := Ici t ∩ ({x | v ≤ f x} ∪ {x | deriv f x ≤ 0}) with hA
  have hAc : IsClosed A := isClosed_Ici.inter
    ((isClosed_le continuous_const hfc).union (isClosed_le hdc continuous_const))
  obtain ⟨z, hz, hz0⟩ := exists_deriv_eq_zero (show t < t + 1 by linarith) hfc.continuousOn
    (hper t).symm
  have hne : z ∈ A := ⟨hz.1.le, Or.inr hz0.le⟩
  have hbdd : BddBelow A := ⟨t, fun x hx => hx.1⟩
  set u := sInf A
  have huA : u ∈ A := hAc.csInf_mem ⟨z, hne⟩ hbdd
  have hlt : ∀ x ∈ Ico t u, f x < v ∧ 0 < deriv f x := fun x hx => by
    by_contra h
    rw [not_and_or, not_lt, not_lt] at h
    exact hx.2.not_ge (csInf_le hbdd ⟨hx.1, h⟩)
  have hmono : StrictMonoOn f (Icc t u) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc.continuousOn fun x hx => by
      rw [interior_Icc] at hx
      exact (hlt x (Ioo_subset_Ico_self hx)).2
  have hle : f u ≤ v := by
    rcases (show t ≤ u from huA.1).eq_or_lt with h | h
    · exact h ▸ hv
    · exact le_of_tendsto (hfc.continuousAt.continuousWithinAt (s := Iio u))
        (eventually_of_mem (Ioo_mem_nhdsLT h) fun x hx => (hlt x (Ioo_subset_Ico_self hx)).1.le)
  have hdu : 0 ≤ deriv f u := by
    rcases (show t ≤ u from huA.1).eq_or_lt with h | h
    · exact h ▸ hd.le
    · exact ge_of_tendsto (hdc.continuousAt.continuousWithinAt (s := Iio u))
        (eventually_of_mem (Ioo_mem_nhdsLT h) fun x hx => (hlt x (Ioo_subset_Ico_self hx)).2.le)
  have hpos : 0 < deriv f u := hdu.lt_of_ne'
    (hreg u ⟨hmono.monotoneOn ⟨le_rfl, huA.1⟩ ⟨huA.1, le_rfl⟩ huA.1, hle⟩)
  refine ⟨u, ⟨huA.1, (csInf_le hbdd hne).trans_lt hz.2⟩,
    le_antisymm hle (huA.2.resolve_right (fun h : deriv f u ≤ 0 => h.not_gt hpos)), fun x hx => ?_⟩
  refine ⟨?_, hmono.monotoneOn ⟨le_rfl, huA.1⟩ hx hx.1,
    (hmono.monotoneOn hx ⟨huA.1, le_rfl⟩ hx.2).trans hle⟩
  rcases hx.2.eq_or_lt with h | h
  · exact h ▸ hpos
  · exact (hlt x ⟨hx.1, h⟩).2

/-- From a point of a band free of critical values a periodic function runs monotonically to each
value of the band. -/
theorem exists_strand {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hper : Periodic f 1) {t v : ℝ}
    (hreg : ∀ x, f x ∈ uIcc (f t) v → deriv f x ≠ 0) :
    ∃ u, |u - t| < 1 ∧ f u = v ∧ InjOn f (uIcc t u) ∧
      ∀ x ∈ uIcc t u, f x ∈ uIcc (f t) v ∧ deriv f x ≠ 0 := by
  wlog hv : f t ≤ v generalizing f v
  · obtain ⟨u, hu, huv, hinj, hmem⟩ := this hf.neg (fun x => by simp [hper x]) (v := -v)
      (fun x hx => by
        rw [deriv.fun_neg, neg_ne_zero]
        refine hreg x ?_
        simp only [mem_uIcc] at hx ⊢
        rcases hx with h | h
        · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
        · exact Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩) (by linarith)
    refine ⟨u, hu, by simpa using huv, fun x hx y hy h => hinj hx hy (by simp [h]),
      fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := hmem x hx
    rw [deriv.fun_neg, neg_ne_zero] at h2
    refine ⟨?_, h2⟩
    simp only [mem_uIcc] at h1 ⊢
    rcases h1 with h | h
    · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
    · exact Or.inl ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [uIcc_of_le hv] at hreg ⊢
  rcases lt_or_gt_of_ne (hreg t ⟨le_rfl, hv⟩) with hd | hd
  · -- falling: run backwards
    have hd' : ∀ x, deriv (fun x => f (-x)) x = -deriv f (-x) := fun x =>
      deriv_comp_neg (f := f) x
    obtain ⟨u, hu, huv, hmem⟩ := exists_strand_forward (f := fun x => f (-x)) (t := -t)
      (hf.comp contDiff_neg) (fun x => by
        show f (-(x + 1)) = f (-x)
        rw [← hper (-(x + 1))]; ring_nf) (by rw [hd', neg_neg]; linarith) (by simpa using hv)
      fun x hx => by
        rw [hd', neg_ne_zero]
        exact hreg _ (by simpa using hx)
    have hmem' : ∀ x ∈ Icc (-u) t, deriv f x < 0 ∧ f x ∈ Icc (f t) v := fun x hx => by
      have h := hmem (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [hd', neg_neg] at h
      exact ⟨by linarith [h.1], by simpa using h.2⟩
    have hI : uIcc t (-u) = Icc (-u) t := uIcc_of_ge (by linarith [hu.1])
    refine ⟨-u, abs_lt.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩, huv,
      hI ▸ (strictAntiOn_of_deriv_neg (convex_Icc _ _) hf.continuous.continuousOn
        fun x hx => (hmem' x (interior_subset hx)).1).injOn, fun x hx => ?_⟩
    rw [hI] at hx
    exact ⟨(hmem' x hx).2, (hmem' x hx).1.ne⟩
  · obtain ⟨u, hu, huv, hmem⟩ := exists_strand_forward hf hper hd hv hreg
    have hI : uIcc t u = Icc t u := uIcc_of_le hu.1
    refine ⟨u, abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩, huv,
      hI ▸ (strictMonoOn_of_deriv_pos (convex_Icc _ _) hf.continuous.continuousOn
        fun x hx => (hmem x (interior_subset hx)).1).injOn, fun x hx => ?_⟩
    rw [hI] at hx
    exact ⟨(hmem x hx).2, (hmem x hx).1.ne'⟩

end Canon.ThinPosition

end
