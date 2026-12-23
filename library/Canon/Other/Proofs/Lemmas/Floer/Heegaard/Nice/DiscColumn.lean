import Canon.Other.Proofs.Lemmas.Topology.InverseOn
import Canon.Other.Proofs.Lemmas.Topology.Plane.LogBranch
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A column across an open disc separates it

A closed rectangle in a surface whose top and bottom lie outside an open disc and whose inside
lies in the disc separates the disc: the two sides of the column are not joined in its complement.

## Main results

* `Canon.Floer.Heegaard.not_mem_both_of_column`.
-/

open Set Metric Function Complex
open scoped Topology Real

noncomputable section

namespace Canon.Floer.Heegaard

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- A connected part of a disc off an open column across it does not meet both sides of the
column. -/
theorem not_mem_both_of_column {R : Set S}
    (hR : Nonempty (R ≃ₜ ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) {g : ℝ × ℝ → S} {c a b : ℝ}
    (hc : 0 < c) (hg : ContinuousOn g (Icc (-c) c ×ˢ Icc a b))
    (hinj : InjOn g (Icc (-c) c ×ˢ Icc a b)) (hin : g '' (Icc (-c) c ×ˢ Ioo a b) ⊆ R)
    (hends : ∀ x ∈ Icc (-c) c, g (x, a) ∉ R ∧ g (x, b) ∉ R)
    (hopen : IsOpen (g '' (Ioo (-c) c ×ˢ Ioo a b))) {y y' : ℝ} (hy : y ∈ Ioo a b)
    (hy' : y' ∈ Ioo a b) {T : Set S} (hT : IsPreconnected T)
    (hTR : T ⊆ R \ g '' (Ioo (-c) c ×ˢ Ioo a b)) : ¬ (g (-c, y) ∈ T ∧ g (c, y') ∈ T) := by
  classical
  rintro ⟨h1, h2⟩
  obtain ⟨e⟩ := hR
  set Q := Icc (-c) c ×ˢ Icc a b
  set K := g '' Q
  set U := g '' (Ioo (-c) c ×ˢ Ioo a b)
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hinv : ContinuousOn (invFunOn g Q) K := continuousOn_invFunOn hQ hg hinj
  have hleft : ∀ q ∈ Q, invFunOn g Q (g q) = q := hinj.leftInvOn_invFunOn
  set f : S → ℂ := fun z =>
    if z ∈ K then exp (π * ((invFunOn g Q z).1 / c : ℝ) * I) else -1 with hf
  have hedge : ∀ z ∈ K ∩ R, z ∉ U → f z = -1 := by
    rintro _ ⟨⟨⟨x, w⟩, hq, rfl⟩, hzR⟩ hzU
    have hw : w ∈ Ioo a b := by
      refine ⟨lt_of_le_of_ne hq.2.1 fun h => ?_, lt_of_le_of_ne hq.2.2 fun h => ?_⟩
      · exact (hends x hq.1).1 (by rw [show (x, a) = (x, w) by rw [h]]; exact hzR)
      · exact (hends x hq.1).2 (by rw [show (x, b) = (x, w) by rw [h]]; exact hzR)
    have hx : x = -c ∨ x = c := by
      by_contra! hne
      exact hzU ⟨(x, w),
        ⟨⟨lt_of_le_of_ne hq.1.1 (Ne.symm hne.1), lt_of_le_of_ne hq.1.2 hne.2⟩, hw⟩, rfl⟩
    rw [hf]
    simp only [if_pos (show g (x, w) ∈ K from mem_image_of_mem g hq), hleft _ hq]
    rcases hx with rfl | rfl
    · rw [neg_div, div_self hc.ne']
      simp [exp_neg, exp_pi_mul_I]
    · rw [div_self hc.ne']
      simp [exp_pi_mul_I]
  have hfR : ContinuousOn f R := by
    have hK : IsClosed K := (hQ.image_of_continuousOn hg).isClosed
    have h₁ : ContinuousOn f K := by
      refine ContinuousOn.congr (f := fun z => exp (π * ((invFunOn g Q z).1 / c : ℝ) * I)) ?_
        fun z hz => if_pos hz
      exact continuous_exp.comp_continuousOn ((continuousOn_const.mul
        (continuous_ofReal.comp_continuousOn ((continuous_fst.comp_continuousOn hinv).div_const c)
          )).mul continuousOn_const)
    intro z hz
    by_cases hzU : z ∈ U
    · exact (h₁.continuousAt (Filter.mem_of_superset (hopen.mem_nhds hzU)
        (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))).continuousWithinAt
    have hconst : EqOn f (fun _ => -1) (R \ U) := fun w hw => by
      by_cases hwK : w ∈ K
      exacts [hedge w ⟨hwK, hw.1⟩ hw.2, if_neg hwK]
    have h₂ : ContinuousWithinAt f (R \ U) z :=
      (continuousOn_const.congr hconst) z ⟨hz, hzU⟩
    by_cases hzK : z ∈ K
    · refine ((h₁ z hzK).union h₂).mono fun w hw => ?_
      by_cases hwU : w ∈ U
      exacts [Or.inl (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hwU),
        Or.inr ⟨hw, hwU⟩]
    · refine (h₂.mono_of_mem_nhdsWithin ?_)
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds hzK)]
        with w hw hwK
      exact ⟨hw, fun h => hwK (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) h)⟩
  have hf0 : ∀ z, f z ≠ 0 := fun z => by
    rw [hf]
    by_cases hzK : z ∈ K <;> simp [hzK, exp_ne_zero]
  -- a logarithm on the disc
  obtain ⟨θ, hθ, hθe⟩ : HasLogOn f R := by
    let u : S → EuclideanSpace ℝ (Fin 2) := fun z => if h : z ∈ R then e ⟨z, h⟩ else 0
    let back : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun v => if h : v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) 1 then f (e.symm ⟨v, h⟩) else 1
    have hu : ContinuousOn u R := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (continuous_subtype_val.comp e.continuous).congr fun z => by simp [u, z.2]
    have hb : ContinuousOn back (ball 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hfR.comp_continuous (continuous_subtype_val.comp e.symm.continuous) fun v =>
        (e.symm v).2).congr fun v => by simp [back, mem_ball_zero_iff.1 v.2]
    have hlog : HasLogOn back (ball 0 1) :=
      hasLogOn_of_convex (convex_ball _ _) hb fun v hv => by
        simp [back, mem_ball_zero_iff.1 hv, hf0]
    have hmaps : MapsTo u R (ball 0 1) := fun z hz => by simp [u, hz]
    refine (hlog.comp hu hmaps).congr fun z hz => ?_
    have hb1 := mem_ball_zero_iff.1 (e ⟨z, hz⟩).2
    simp [back, u, hz, hb1]
  -- along the column
  have hcol : ∀ q ∈ Icc (-c) c ×ˢ Ioo a b,
      θ (g q) - θ (g (-c, y)) = π * ((q.1 + c) / c : ℝ) * I := by
    have hbase : (-c, y) ∈ Icc (-c) c ×ˢ Ioo a b := ⟨⟨le_rfl, by linarith⟩, hy⟩
    have hsub : Icc (-c) c ×ˢ Ioo a b ⊆ Q := prod_mono Subset.rfl Ioo_subset_Icc_self
    intro q hq
    have := eqOn_of_isPreconnected (θ := fun p => θ (g p))
      (η := fun p : ℝ × ℝ => θ (g (-c, y)) + π * ((p.1 + c) / c : ℝ) * I)
      (isPreconnected_Icc.prod isPreconnected_Ioo)
      (hθ.comp (hg.mono hsub) fun p hp => hin (mem_image_of_mem g hp)) (by fun_prop)
      (fun p hp => by
        have hb1 := hθe _ (hin (mem_image_of_mem g hbase))
        have hp1 := hθe _ (hin (mem_image_of_mem g hp))
        have hKp : g p ∈ K := mem_image_of_mem g (hsub hp)
        have hKb : g (-c, y) ∈ K := mem_image_of_mem g (hsub hbase)
        rw [exp_add, hb1, hp1, hf]
        simp only [if_pos hKp, if_pos hKb, hleft _ (hsub hp), hleft _ (hsub hbase), ← exp_add]
        congr 1
        push_cast
        field_simp
        ring)
      hbase (by simp) hq
    exact sub_eq_of_eq_add' this
  have hTconst : ∀ z ∈ T, exp (θ z) = exp (π * I) := fun z hz => by
    rw [hθe z (hTR hz).1, exp_pi_mul_I]
    by_cases hzK : z ∈ K
    exacts [hedge z ⟨hzK, (hTR hz).1⟩ (hTR hz).2, if_neg hzK]
  have heq := eqOn_of_isPreconnected hT (hθ.mono fun z hz => (hTR hz).1) continuousOn_const
    (η := fun _ => θ (g (-c, y))) (fun z hz => (hTconst z hz).trans (hTconst _ h1).symm) h1 rfl h2
  have h := hcol (c, y') ⟨⟨by linarith, le_rfl⟩, hy'⟩
  rw [show θ (g (c, y')) = θ (g (-c, y)) from heq, sub_self,
    show ((c + c) / c : ℝ) = 2 by field_simp; norm_num] at h
  simp [Real.pi_ne_zero] at h

end Canon.Floer.Heegaard

end
