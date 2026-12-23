import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone

/-!
# Reparametrisations of an interval into a smaller one

For connected open subsets `A ⊆ B` of `[-1, 1]` containing the same end points there is an
increasing diffeomorphism of the line onto its image which carries `B` into `A` and is the identity
near the end points in `B`.

## Main results

* `Canon.exists_reparametrisation_mapsTo`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Canon

/-- For `a ≤ c < 1` some increasing smooth function carries `a` to `c` and is the identity near
`1`. -/
theorem exists_increasing_apply_eq {a c : ℝ} (hac : a ≤ c) (hc : c < 1) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ y, 0 < deriv R y) ∧ R a = c ∧ R =ᶠ[𝓝 1] id := by
  obtain ⟨m, hcm, hm⟩ := exists_between hc
  obtain ⟨m', hmm, hm'⟩ := exists_between hm
  let w : ℝ → ℝ := fun u ↦ Real.smoothTransition ((m' - u) / (m' - m))
  have hw : ContDiff ℝ ∞ w :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  let P : ℝ → ℝ := fun y ↦ ∫ u in a..y, w u
  have hP : ∀ y, HasDerivAt P (w y) y := fun y ↦
    (hw.continuous.integral_hasStrictDerivAt a y).hasDerivAt
  have hW : c - a < P m' := by
    have h₁ : P m = m - a := by
      have e : EqOn w (fun _ ↦ (1 : ℝ)) (uIcc a m) := fun u hu ↦ by
        rw [uIcc_of_le (hac.trans hcm.le)] at hu
        refine Real.smoothTransition.one_of_one_le ?_
        rw [one_le_div (by linarith)]; linarith [hu.2]
      simp [P, intervalIntegral.integral_congr e]
    have h₂ : Monotone P := monotone_of_deriv_nonneg (fun y ↦ (hP y).differentiableAt) fun y ↦ by
      rw [(hP y).deriv]; exact Real.smoothTransition.nonneg _
    linarith [h₂ hmm.le]
  have hW₀ : 0 < P m' := by linarith
  have hconst : ∀ y, m' ≤ y → P y = P m' := fun y hy ↦ by
    have e : EqOn w (fun _ ↦ (0 : ℝ)) (uIcc m' y) := fun u hu ↦ by
      rw [uIcc_of_le hy] at hu
      exact Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [hu.1]) (by linarith))
    have := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
      (hw.continuous.intervalIntegrable a m') (hw.continuous.intervalIntegrable m' y)
    simpa [P, intervalIntegral.integral_congr e] using this.symm
  let R : ℝ → ℝ := fun y ↦ y + (c - a) * (1 - P y / P m')
  have hR : ∀ y, HasDerivAt R (1 + (c - a) * -(w y / P m')) y := fun y ↦
    (hasDerivAt_id y).add ((((hP y).div_const (P m')).const_sub 1).const_mul (c - a))
  refine ⟨R, ?_, fun y ↦ ?_, ?_, ?_⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun y ↦ (hR y).differentiableAt, ?_⟩
    rw [funext fun y ↦ (hR y).deriv]
    exact contDiff_const.add (contDiff_const.mul (hw.div_const _).neg)
  · rw [(hR y).deriv]
    have h₁ : w y / P m' ≤ 1 / P m' :=
      div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) hW₀.le
    have h₂ : (c - a) * (1 / P m') < 1 := by
      rw [mul_one_div, div_lt_one hW₀]; exact hW
    nlinarith
  · simp [R, P]
  · filter_upwards [Ioi_mem_nhds hm'] with y hy
    simp [R, hconst y hy.le, hW₀.ne']

/-- Connected open subsets `A ⊆ B` of `[-1, 1]` containing the same end points: some increasing
smooth function carries `B` into `A` and is the identity near the end points in `B`. -/
theorem exists_reparametrisation_mapsTo {A B : Set ℝ} (hA : A.Nonempty)
    (hAc : A.OrdConnected) (hAB : A ⊆ B) (hB : B ⊆ Icc (-1) 1)
    (hBo : ∀ y ∈ B, y ∈ Ioo (-1 : ℝ) 1 → B ∈ 𝓝 y)
    (hAo : ∀ y ∈ A, y ∈ Ioo (-1 : ℝ) 1 → A ∈ 𝓝 y)
    (hA1 : (1 : ℝ) ∈ A → ∃ z ∈ A, z < 1) (hA0 : (-1 : ℝ) ∈ A → ∃ z ∈ A, -1 < z)
    (hend : ∀ t : ℝ, t = -1 ∨ t = 1 → t ∈ B → t ∈ A) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ (∀ y, 0 < deriv R y) ∧ MapsTo R B A ∧
      ∀ t : ℝ, (t = -1 ∨ t = 1) → t ∈ B → R =ᶠ[𝓝 t] id := by
  have hBA := bddAbove_Icc.mono hB
  have hBB := bddBelow_Icc.mono hB
  have hAA := hBA.mono hAB
  have hAb := hBB.mono hAB
  have hleft : ∀ {S : Set ℝ}, (∀ y ∈ S, y ∈ Ioo (-1 : ℝ) 1 → S ∈ 𝓝 y) → BddBelow S →
      ∀ y ∈ S, y ∈ Ioo (-1 : ℝ) 1 → sInf S < y := fun ho hb y hy hy' ↦ by
    obtain ⟨z, hz, hzS⟩ := (frequently_lt_nhds y).and_eventually (ho y hy hy') |>.exists
    exact (csInf_le hb hzS).trans_lt hz
  have hright : ∀ {S : Set ℝ}, (∀ y ∈ S, y ∈ Ioo (-1 : ℝ) 1 → S ∈ 𝓝 y) → BddAbove S →
      ∀ y ∈ S, y ∈ Ioo (-1 : ℝ) 1 → y < sSup S := fun ho hb y hy hy' ↦ by
    obtain ⟨z, hz, hzS⟩ := (frequently_gt_nhds y).and_eventually (ho y hy hy') |>.exists
    exact hz.trans_le (le_csSup hb hzS)
  have hle := csInf_le_csInf hBB hA hAB
  have hge := csSup_le_csSup hBA hA hAB
  by_cases h₀ : (-1 : ℝ) ∈ B <;> by_cases h₁ : (1 : ℝ) ∈ B
  · exact ⟨id, contDiff_id, fun y ↦ by simp, fun y hy ↦
      hAc.out (hend _ (Or.inl rfl) h₀) (hend _ (Or.inr rfl) h₁) (hB hy),
      fun _ _ _ ↦ EventuallyEq.rfl⟩
  · -- the mirror image of the next case
    obtain ⟨z, hz, hz'⟩ := hA0 (hend _ (Or.inl rfl) h₀)
    obtain ⟨S, hS, hS', hSa, hS1⟩ := exists_increasing_apply_eq (a := -sSup B) (c := -sSup A)
      (neg_le_neg hge) (by linarith [le_csSup hAA hz])
    have hdS : ∀ y, HasDerivAt S (deriv S y) y := fun y ↦
      ((hS.differentiable (by simp)) y).hasDerivAt
    have hd : ∀ y, HasDerivAt (fun y ↦ -S (-y)) (deriv S (-y)) y := fun y ↦ by
      simpa [Function.comp_def] using ((hdS (-y)).comp y (hasDerivAt_neg y)).fun_neg
    refine ⟨fun y ↦ -S (-y), (hS.comp contDiff_neg).neg, fun y ↦ (hd y).deriv ▸ hS' _,
      fun y hy ↦ ?_, fun t ht htB ↦ ?_⟩
    · have hmono := strictMono_of_deriv_pos hS'
      have hy1 : y < 1 := lt_of_le_of_ne (hB hy).2 fun e ↦ h₁ (e ▸ hy)
      have hSy : S (-y) ≤ 1 := by
        have := hmono.monotone (show -y ≤ 1 by linarith [(hB hy).1])
        rwa [hS1.self_of_nhds] at this
      have hlt : -S (-y) < sSup A := by
        rcases (hB hy).1.eq_or_lt with e | hy0
        · subst e
          have h : S (- -1) = 1 := by rw [neg_neg]; exact hS1.self_of_nhds
          linarith [le_csSup hAA hz]
        · have h := hmono (neg_lt_neg (hright hBo hBA y hy ⟨hy0, hy1⟩))
          rw [hSa] at h
          linarith
      obtain ⟨v, hv, hyv⟩ := exists_lt_of_lt_csSup hA hlt
      exact hAc.out (hend _ (Or.inl rfl) h₀) hv ⟨by linarith, hyv.le⟩
    · rcases ht with rfl | rfl
      · have h' : Tendsto (fun y : ℝ ↦ -y) (𝓝 (-1)) (𝓝 1) := by
          simpa using (continuous_neg (G := ℝ)).tendsto (-1)
        filter_upwards [h'.eventually hS1] with y hy
        simp [hy]
      · exact absurd htB h₁
  · obtain ⟨z, hz, hz'⟩ := hA1 (hend _ (Or.inr rfl) h₁)
    obtain ⟨R, hR, hR', hRa, hR1⟩ := exists_increasing_apply_eq (a := sInf B) (c := sInf A) hle
      ((csInf_le hAb hz).trans_lt hz')
    refine ⟨R, hR, hR', fun y hy ↦ ?_, fun t ht htB ↦ ?_⟩
    · have hmono := strictMono_of_deriv_pos hR'
      have hy0 : -1 < y := lt_of_le_of_ne (hB hy).1 fun e ↦ h₀ (e ▸ hy)
      have hRy : R y ≤ 1 := by
        have := hmono.monotone (hB hy).2
        rwa [hR1.self_of_nhds] at this
      have hlt : sInf A < R y := by
        rcases (hB hy).2.eq_or_lt with e | hy1
        · subst e
          rw [hR1.self_of_nhds]
          exact (csInf_le hAb hz).trans_lt hz'
        · exact hRa ▸ hmono (hleft hBo hBB y hy ⟨hy0, hy1⟩)
      obtain ⟨v, hv, hyv⟩ := exists_lt_of_csInf_lt hA hlt
      exact hAc.out hv (hend _ (Or.inr rfl) h₁) ⟨hyv.le, hRy⟩
    · rcases ht with rfl | rfl
      · exact absurd htB h₀
      · exact hR1
  · have hI : ∀ y ∈ B, y ∈ Ioo (-1 : ℝ) 1 := fun y hy ↦
      ⟨lt_of_le_of_ne (hB hy).1 fun e ↦ h₀ (e ▸ hy),
        lt_of_le_of_ne (hB hy).2 fun e ↦ h₁ (e ▸ hy)⟩
    obtain ⟨x, hx⟩ := hA
    have hAne : A.Nonempty := ⟨x, hx⟩
    have hcd : sInf A < sSup A := (hleft hAo hAb x hx (hI x (hAB hx))).trans_le (le_csSup hAA hx)
    have hab : sInf B < sSup B := by linarith
    let r := (sSup A - sInf A) / (sSup B - sInf B)
    have hr : 0 < r := div_pos (sub_pos.2 hcd) (sub_pos.2 hab)
    have hd : ∀ y, HasDerivAt (fun y ↦ sInf A + r * (y - sInf B)) r y := fun y ↦ by
      simpa using (((hasDerivAt_id y).sub_const (sInf B)).const_mul r).const_add (sInf A)
    refine ⟨fun y ↦ sInf A + r * (y - sInf B),
      contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)),
      fun y ↦ (hd y).deriv.symm ▸ hr, fun y hy ↦ ?_, fun t ht htB ↦ ?_⟩
    · have h₂ := hleft hBo hBB y hy (hI y hy)
      have h₃ := hright hBo hBA y hy (hI y hy)
      have hlt : sInf A < sInf A + r * (y - sInf B) :=
        lt_add_of_pos_right _ (mul_pos hr (sub_pos.2 h₂))
      have hgt : sInf A + r * (y - sInf B) < sSup A := by
        have hlt' := mul_lt_mul_of_pos_left (sub_lt_sub_right h₃ (sInf B)) hr
        have : r * (sSup B - sInf B) = sSup A - sInf A := div_mul_cancel₀ _ (sub_pos.2 hab).ne'
        linarith
      obtain ⟨u, hu, hu'⟩ := exists_lt_of_csInf_lt hAne hlt
      obtain ⟨v, hv, hv'⟩ := exists_lt_of_lt_csSup hAne hgt
      exact hAc.out hu hv ⟨hu'.le, hv'.le⟩
    · rcases ht with rfl | rfl
      · exact absurd htB h₀
      · exact absurd htB h₁

end Canon
