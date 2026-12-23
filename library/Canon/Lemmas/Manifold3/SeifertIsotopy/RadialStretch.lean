/-
Stretching an annulus of the plane along rays, by an amount that depends on the ray.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Jordan.DiscNormal

/-!
# Stretches along rays

A piecewise linear profile moves the radius `A + p` to `A + q` and fixes the radii outside
`[A, A + R]`.  With `p` and `q` depending on the direction this gives homeomorphisms of the plane
that move points along their rays only, and only in the directions in which `p` and `q` differ.

## Main results

* `Manifold3.SeifertIsotopy.exists_rayStretch`: the homeomorphism.

This file contains lemmas and an auxiliary definition only.
-/

open Set Function Topology
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The piecewise linear function through `(0, 0)`, `(p, q)` and `(R, R)` that is the identity
outside `[0, R]`. -/
def shiftProfile (p q R s : ℝ) : ℝ := s + (q - p) * max 0 (min (s / p) ((R - s) / (R - p)))

variable {p q R s : ℝ}

/-- The profile is the identity below zero and above `R`. -/
theorem shiftProfile_of_notMem (hp : p ∈ Ioo 0 R) (h : s ≤ 0 ∨ R ≤ s) :
    shiftProfile p q R s = s := by
  have : max 0 (min (s / p) ((R - s) / (R - p))) = 0 := by
    refine max_eq_left ?_
    rcases h with h | h
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg h hp.1.le)
    · exact (min_le_right _ _).trans
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hp.2]))
  rw [shiftProfile, this, mul_zero, add_zero]

/-- Between the ends the profile is the radial profile. -/
theorem shiftProfile_of_mem (hp : p ∈ Ioo 0 R) (h : s ∈ Icc 0 R) :
    shiftProfile p q R s = Jordan.radialProfile p q R s := by
  have hp0 := hp.1
  have hRp : 0 < R - p := sub_pos.2 hp.2
  rcases le_or_gt s p with hs | hs
  · have : max 0 (min (s / p) ((R - s) / (R - p))) = s / p := by
      rw [min_eq_left, max_eq_right (div_nonneg h.1 hp0.le)]
      rw [div_le_div_iff₀ hp0 hRp]
      nlinarith [h.2]
    rw [shiftProfile, this, Jordan.radialProfile_of_le hs]
    field_simp
    ring
  · have : max 0 (min (s / p) ((R - s) / (R - p))) = (R - s) / (R - p) := by
      rw [min_eq_right, max_eq_right (div_nonneg (by linarith [h.2]) hRp.le)]
      rw [div_le_div_iff₀ hRp hp0]
      nlinarith [h.1]
    rw [shiftProfile, this, Jordan.radialProfile, if_neg hs.not_ge, if_pos h.2]
    field_simp
    ring

/-- Up to `p` the profile is linear. -/
theorem shiftProfile_of_le (hp : p ∈ Ioo 0 R) (h : s ∈ Icc 0 p) :
    shiftProfile p q R s = q / p * s := by
  rw [shiftProfile_of_mem hp ⟨h.1, h.2.trans hp.2.le⟩, Jordan.radialProfile_of_le h.2]

/-- The profile keeps the sides of zero and of `R`. -/
theorem shiftProfile_mem (hp : p ∈ Ioo 0 R) (hq : q ∈ Ioo 0 R) (h : s ∈ Icc 0 R) :
    shiftProfile p q R s ∈ Icc 0 R := by
  rw [shiftProfile_of_mem hp h]
  refine ⟨Jordan.radialProfile_nonneg hp.1 hp.2 hq.1 hq.2 h.1, ?_⟩
  rcases le_or_gt s p with hs | hs
  · rw [Jordan.radialProfile_of_le hs, div_mul_eq_mul_div, div_le_iff₀ hp.1]
    nlinarith [hq.1, hq.2, hp.1]
  · have hRp : 0 < R - p := sub_pos.2 hp.2
    rw [Jordan.radialProfile, if_neg hs.not_ge, if_pos h.2]
    have : (R - q) / (R - p) * (s - p) ≤ R - q := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hRp]
      nlinarith [hq.2, h.2]
    linarith

/-- The profiles through `(p, q)` and through `(q, p)` are inverse to each other. -/
theorem shiftProfile_shiftProfile (hp : p ∈ Ioo 0 R) (hq : q ∈ Ioo 0 R) (s : ℝ) :
    shiftProfile q p R (shiftProfile p q R s) = s := by
  by_cases h : s ∈ Icc 0 R
  · rw [shiftProfile_of_mem hq (shiftProfile_mem hp hq h), shiftProfile_of_mem hp h,
      Jordan.radialProfile_radialProfile hp.1 hp.2 hq.1 hq.2]
  · have h' : s ≤ 0 ∨ R ≤ s := by
      rw [mem_Icc, not_and_or, not_le, not_le] at h
      exact h.imp le_of_lt le_of_lt
    rw [shiftProfile_of_notMem hp h', shiftProfile_of_notMem hq h']

/-- The profile carries the radii up to `p` onto those up to `q`. -/
theorem shiftProfile_le_iff (hp : p ∈ Ioo 0 R) (hq : q ∈ Ioo 0 R) :
    shiftProfile p q R s ≤ q ↔ s ≤ p := by
  have hu : ∀ {a b : ℝ}, a ∈ Ioo 0 R → b ∈ Ioo 0 R → ∀ {t : ℝ}, t ≤ a →
      shiftProfile a b R t ≤ b := by
    intro a b ha hb t ht
    rcases le_or_gt t 0 with h0 | h0
    · rw [shiftProfile_of_notMem ha (Or.inl h0)]
      linarith [hb.1]
    · rw [shiftProfile_of_le ha ⟨h0.le, ht⟩, div_mul_eq_mul_div, div_le_iff₀ ha.1]
      exact mul_le_mul_of_nonneg_left ht hb.1.le
  exact ⟨fun h => shiftProfile_shiftProfile hp hq s ▸ hu hq hp h, hu hp hq⟩

/-- The profile carries the radii below `p` onto those below `q`. -/
theorem shiftProfile_lt_iff (hp : p ∈ Ioo 0 R) (hq : q ∈ Ioo 0 R) :
    shiftProfile p q R s < q ↔ s < p := by
  have hpp : shiftProfile p q R p = q := by
    rw [shiftProfile_of_le hp ⟨hp.1.le, le_rfl⟩, div_mul_cancel₀ _ hp.1.ne']
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, shiftProfile_le_iff hp hq]
  refine and_congr_right fun _ => not_congr ⟨fun h => ?_, fun h => h ▸ hpp⟩
  have hinv := shiftProfile_shiftProfile hp hq
  exact (hinv s).symm.trans ((congrArg _ (h.trans hpp.symm)).trans (hinv p))

/-- **A stretch along rays.**  For radii `p u`, `q u` between `0` and `R` that depend continuously
on the direction `u` a homeomorphism of the plane carries, for `A > 0`, the points of norm at most
`A + p` onto those of norm at most `A + q`, ray by ray; it fixes the points of norm at most `A` or
at least `A + R` and the rays on which `p` and `q` agree. -/
theorem exists_rayStretch {A R : ℝ} (hA : 0 < A) {p q : Circle → ℝ} (hpc : Continuous p)
    (hqc : Continuous q) (hp : ∀ u, p u ∈ Ioo 0 R) (hq : ∀ u, q u ∈ Ioo 0 R) :
    ∃ G : ℂ ≃ₜ ℂ, (∀ v, ‖v‖ ≤ A ∨ A + R ≤ ‖v‖ → G v = v) ∧
      (∀ v, p (dir v) = q (dir v) → G v = v) ∧
      (∀ v, v ≠ 0 → G v ≠ 0 ∧ dir (G v) = dir v) ∧
      (∀ v, ‖G v‖ ≤ A + q (dir v) ↔ ‖v‖ ≤ A + p (dir v)) ∧
      ∀ v, ‖G v‖ < A + q (dir v) ↔ ‖v‖ < A + p (dir v) := by
  let F : (Circle → ℝ) → (Circle → ℝ) → ℂ → ℂ := fun p q v =>
    (((A + shiftProfile (p (dir v)) (q (dir v)) R (max ‖v‖ A - A)) / max ‖v‖ A : ℝ) : ℂ) * v
  have hmax : ∀ v : ℂ, 0 < max ‖v‖ A := fun v => hA.trans_le (le_max_right _ _)
  have hsmall : ∀ {p q : Circle → ℝ}, (∀ u, p u ∈ Ioo 0 R) → ∀ {v : ℂ}, ‖v‖ ≤ A →
      F p q v = v := by
    intro p q hp v hv
    simp only [F, max_eq_right hv, sub_self, shiftProfile_of_notMem (hp _) (Or.inl le_rfl),
      add_zero, div_self hA.ne', Complex.ofReal_one, one_mul]
  have hlarge : ∀ {p q : Circle → ℝ}, (∀ u, p u ∈ Ioo 0 R) → (∀ u, q u ∈ Ioo 0 R) →
      ∀ {v : ℂ}, A ≤ ‖v‖ → A ≤ A + shiftProfile (p (dir v)) (q (dir v)) R (‖v‖ - A) := by
    intro p q hp hq v hv
    by_cases h : ‖v‖ - A ∈ Icc 0 R
    · linarith [(shiftProfile_mem (hp (dir v)) (hq (dir v)) h).1]
    · rw [shiftProfile_of_notMem (hp _) (Or.inr (le_of_lt (lt_of_not_ge fun h' =>
        h ⟨sub_nonneg.2 hv, h'⟩)))]
      linarith
  have hnorm : ∀ {p q : Circle → ℝ}, (∀ u, p u ∈ Ioo 0 R) → (∀ u, q u ∈ Ioo 0 R) →
      ∀ {v : ℂ}, A ≤ ‖v‖ → ‖F p q v‖ = A + shiftProfile (p (dir v)) (q (dir v)) R (‖v‖ - A) ∧
        dir (F p q v) = dir v := by
    intro p q hp hq v hv
    have hn : 0 < ‖v‖ := hA.trans_le hv
    have hv' : (v : ℂ) = ((‖v‖ : ℝ) : ℂ) * (dir v : ℂ) := by
      rw [Jordan.coe_dir (norm_pos_iff.1 hn), mul_div_cancel₀ _
        (Complex.ofReal_ne_zero.2 hn.ne')]
    have hF : F p q v =
        ((A + shiftProfile (p (dir v)) (q (dir v)) R (‖v‖ - A) : ℝ) : ℂ) * (dir v : ℂ) := by
      simp only [F, max_eq_left hv]
      conv_lhs => arg 2; rw [hv']
      rw [← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hn.ne']
    have hpos := hA.trans_le (hlarge hp hq hv)
    rw [hF]
    exact ⟨by rw [Jordan.norm_ofReal_mul_circle hpos.le], Jordan.dir_ofReal_mul hpos _⟩
  have hcont : ∀ {p q : Circle → ℝ}, Continuous p → Continuous q → (∀ u, p u ∈ Ioo 0 R) →
      Continuous (F p q) := by
    intro p q hpc hqc hp
    rw [continuous_iff_continuousAt]
    intro v
    rcases eq_or_ne v 0 with rfl | hv
    · refine continuousAt_id.congr ?_
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) hA] with w hw
      exact (hsmall hp (mem_closedBall_zero_iff.1 hw)).symm
    · have hd : ContinuousAt dir v :=
        Jordan.continuousOn_dir.continuousAt (isOpen_compl_singleton.mem_nhds hv)
      have hP : ContinuousAt (fun w : ℂ => p (dir w)) v := hpc.continuousAt.comp hd
      have hQ : ContinuousAt (fun w : ℂ => q (dir w)) v := hqc.continuousAt.comp hd
      have hS : ContinuousAt (fun w : ℂ => max ‖w‖ A - A) v := by fun_prop
      have hprof : ContinuousAt
          (fun w : ℂ => shiftProfile (p (dir w)) (q (dir w)) R (max ‖w‖ A - A)) v := by
        refine hS.add ((hQ.sub hP).mul ((continuousAt_const.max ?_)))
        exact (hS.div hP (hp _).1.ne').min
          ((continuousAt_const.sub hS).div (continuousAt_const.sub hP) (sub_pos.2 (hp _).2).ne')
      exact (Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.add hprof).div (by fun_prop) (hmax v).ne')).mul continuousAt_id
  have hinv : ∀ {p q : Circle → ℝ}, (∀ u, p u ∈ Ioo 0 R) → (∀ u, q u ∈ Ioo 0 R) →
      ∀ v, F q p (F p q v) = v := by
    intro p q hp hq v
    rcases le_or_gt ‖v‖ A with hv | hv
    · rw [hsmall hp hv, hsmall hq hv]
    obtain ⟨h1, h2⟩ := hnorm hp hq hv.le
    have hv1 : A ≤ ‖F p q v‖ := h1 ▸ hlarge hp hq hv.le
    obtain ⟨h3, h4⟩ := hnorm hq hp hv1
    rw [h1, h2, add_sub_cancel_left, shiftProfile_shiftProfile (hp _) (hq _),
      add_sub_cancel] at h3
    have hne : v ≠ 0 := norm_pos_iff.1 (hA.trans hv)
    have hne' : F q p (F p q v) ≠ 0 := norm_pos_iff.1 (h3 ▸ hA.trans hv)
    have := Jordan.coe_dir hne'
    rw [h4, h2, Jordan.coe_dir hne, h3] at this
    exact ((div_left_inj' (Complex.ofReal_ne_zero.2 (hA.trans hv).ne')).1 this).symm
  refine ⟨⟨⟨F p q, F q p, hinv hp hq, hinv hq hp⟩, hcont hpc hqc hp, hcont hqc hpc hq⟩,
    fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v => ?_, fun v => ?_⟩
  · show F p q v = v
    rcases le_or_gt ‖v‖ A with h | h
    · exact hsmall hp h
    · have hv' : A + R ≤ ‖v‖ := hv.resolve_left h.not_ge
      simp only [F, max_eq_left h.le, shiftProfile_of_notMem (hp _) (Or.inr (by linarith :
        R ≤ ‖v‖ - A)), add_sub_cancel, div_self (hA.trans h).ne', Complex.ofReal_one, one_mul]
  · show F p q v = v
    simp only [F, shiftProfile, hv, sub_self, zero_mul, add_zero, add_sub_cancel,
      div_self (hmax v).ne', Complex.ofReal_one, one_mul]
  · show F p q v ≠ 0 ∧ dir (F p q v) = dir v
    rcases le_or_gt ‖v‖ A with h | h
    · rw [hsmall hp h]
      exact ⟨hv, rfl⟩
    · obtain ⟨h1, h2⟩ := hnorm hp hq h.le
      exact ⟨norm_pos_iff.1 (h1 ▸ hA.trans_le (hlarge hp hq h.le)), h2⟩
  · show ‖F p q v‖ ≤ _ ↔ _
    rcases le_or_gt ‖v‖ A with h | h
    · rw [hsmall hp h]
      exact iff_of_true (by linarith [(hq (dir v)).1]) (by linarith [(hp (dir v)).1])
    · rw [(hnorm hp hq h.le).1, add_le_add_iff_left, shiftProfile_le_iff (hp _) (hq _),
        sub_le_iff_le_add']
  · show ‖F p q v‖ < _ ↔ _
    rcases le_or_gt ‖v‖ A with h | h
    · rw [hsmall hp h]
      exact iff_of_true (by linarith [(hq (dir v)).1]) (by linarith [(hp (dir v)).1])
    · rw [(hnorm hp hq h.le).1, add_lt_add_iff_left, shiftProfile_lt_iff (hp _) (hq _),
        sub_lt_iff_lt_add']

end Manifold3.SeifertIsotopy

end
