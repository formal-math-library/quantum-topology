import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.BigonStraightening
import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.LevelArc
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Straightening the region under a level arc made of a disc and a rectangle

A closed disc lies above a horizontal line and meets it in its lower half circle; its upper half
circle, continued down to the axis along two vertical segments, consists of regular zeros of a
smooth function. A map of the plane that keeps the half plane carries the half disc into the disc
with the rectangle below it, onto a region at whose rim these are the only zeros nearby.

## Main results

* `Canon.PlaneCurves.eventually_mem_image_of_regular_zero`
* `Canon.PlaneCurves.exists_straightened_loopRegion`
-/

noncomputable section

open Complex Set Filter Metric Function
open scoped ContDiff Topology Real

namespace Canon.PlaneCurves

/-- Near an inner point of an arc of regular zeros of a function there are no other zeros. -/
theorem eventually_mem_image_of_regular_zero {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g) {e : ℝ → ℂ}
    {p q t : ℝ} (he : ContinuousOn e (Icc p q)) (hei : InjOn e (Icc p q))
    (ht : t ∈ Ioo p q) (hzero : ∀ s ∈ Icc p q, g (e s) = 0) (hreg : fderiv ℝ g (e t) ≠ 0) :
    ∀ᶠ z in 𝓝 (e t), g z = 0 → z ∈ e '' Icc p q := by
  set v := Alexander.turned (fderiv ℝ g (e t))
  have hv : v ≠ 0 := Alexander.turned_ne_zero hreg
  set l : ℂ →L[ℝ] ℝ := v.re • reCLM + v.im • imCLM
  have hlv : l v ≠ 0 := by
    simpa [l, normSq_apply] using (Complex.normSq_pos.2 hv).ne'
  set L : ℂ →L[ℝ] ℝ × ℝ := (fderiv ℝ g (e t)).prod l
  have hLi : Injective L := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hz
    obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ g (e t) w ≠ 0 := by
      by_contra! h
      exact hreg (ContinuousLinearMap.ext h)
    obtain ⟨α, β, rfl⟩ : ∃ α β : ℝ, z = α • v + β • w := by
      have hli : LinearIndependent ℝ ![v, w] := by
        rw [LinearIndependent.pair_iff]
        intro α β hαβ
        have := congrArg (fderiv ℝ g (e t)) hαβ
        rw [map_add, map_smul, map_smul, Alexander.apply_turned, smul_zero, zero_add, map_zero,
          smul_eq_mul, mul_eq_zero] at this
        obtain rfl := this.resolve_right hw
        rw [zero_smul, add_zero, smul_eq_zero] at hαβ
        exact ⟨hαβ.resolve_right hv, rfl⟩
      have hsp := hli.span_eq_top_of_card_eq_finrank (by simp [Complex.finrank_real_complex])
      have hz : z ∈ Submodule.span ℝ (range ![v, w]) := hsp ▸ Submodule.mem_top
      rw [Matrix.range_cons_cons_empty] at hz
      obtain ⟨α, β, h⟩ := Submodule.mem_span_pair.1 hz
      exact ⟨α, β, h.symm⟩
    have hβ : β = 0 := by
      change fderiv ℝ g (e t) (α • v + β • w) = 0 at h1
      rw [map_add, map_smul, map_smul, Alexander.apply_turned, smul_zero, zero_add] at h1
      exact (smul_eq_zero.1 h1).resolve_right hw
    subst hβ
    have hα : α = 0 := by
      change l (α • v + (0 : ℝ) • w) = 0 at h2
      rw [zero_smul, add_zero, map_smul] at h2
      exact (smul_eq_zero.1 h2).resolve_right hlv
    simp [hα]
  let E : ℂ ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective L.toLinearMap ⟨hLi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Complex.finrank_real_complex])).1 hLi⟩).toContinuousLinearEquiv
  have hd : HasStrictFDerivAt (fun z => (g z, l z)) (E : ℂ →L[ℝ] ℝ × ℝ) (e t) :=
    (hg.contDiffAt.hasStrictFDerivAt (by simp)).prodMk l.hasStrictFDerivAt
  set P := hd.toOpenPartialHomeomorph _
  have hP : ∀ z, P z = (g z, l z) := fun z => by
    simp [P, HasStrictFDerivAt.toOpenPartialHomeomorph_coe]
  have hsrc : P.source ∈ 𝓝 (e t) :=
    P.open_source.mem_nhds hd.mem_toOpenPartialHomeomorph_source
  obtain ⟨r, hr, hrsub⟩ : ∃ r > 0, ∀ s ∈ Icc (t - r) (t + r), s ∈ Icc p q ∧ e s ∈ P.source := by
    have h := (he.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds hsrc
    obtain ⟨r, hr, hball⟩ :=
      Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (Icc_mem_nhds ht.1 ht.2) h)
    exact ⟨r, hr, fun s hs => hball (by rwa [Real.closedBall_eq_Icc])⟩
  set φ : ℝ → ℝ := fun s => l (e s)
  have hφc : ContinuousOn φ (Icc (t - r) (t + r)) :=
    l.continuous.comp_continuousOn (he.mono fun s hs => (hrsub s hs).1)
  have hφi : InjOn φ (Icc (t - r) (t + r)) := fun a ha b hb hab =>
    hei (hrsub a ha).1 (hrsub b hb).1 (P.injOn (hrsub a ha).2 (hrsub b hb).2 (by
      rw [hP, hP, hzero _ (hrsub a ha).1, hzero _ (hrsub b hb).1]
      exact congrArg (Prod.mk 0) hab))
  have hle : t - r ≤ t + r := by linarith
  have hnhds : φ '' Icc (t - r) (t + r) ∈ 𝓝 (φ t) := by
    have htm : t ∈ Icc (t - r) (t + r) := ⟨by linarith, by linarith⟩
    rcases hφc.strictMonoOn_of_injOn_Icc' hle hφi with h | h
    · exact mem_of_superset (Icc_mem_nhds (h (left_mem_Icc.2 hle) htm (by linarith))
        (h htm (right_mem_Icc.2 hle) (by linarith))) (intermediate_value_Icc hle hφc)
    · exact mem_of_superset (Icc_mem_nhds (h htm (right_mem_Icc.2 hle) (by linarith))
        (h (left_mem_Icc.2 hle) htm (by linarith))) (intermediate_value_Icc' hle hφc)
  filter_upwards [hsrc, l.continuous.continuousAt.preimage_mem_nhds hnhds] with z hz hzl hgz
  obtain ⟨s, hs, hse⟩ := hzl
  refine ⟨s, (hrsub s hs).1, P.injOn (hrsub s hs).2 hz ?_⟩
  rw [hP, hP, hzero _ (hrsub s hs).1, hgz, ← hse]

/-- The disc `ℓ` above the height `h` and the rectangle below its lower half circle. -/
def loopRegion (ℓ : ℂ → ℂ) (h : ℝ) : Set ℂ :=
  (uIcc (ℓ (-1)).re (ℓ 1).re ×ℂ Icc 0 h) ∪ ℓ '' closedBall 0 1

variable {ℓ : ℂ → ℂ} {g : ℂ → ℝ} {h : ℝ}

/-- The half disc is carried into the region under a level arc made of a disc and a rectangle, by a
map of the plane that keeps the half plane and near whose semicircle there are no other zeros. -/
theorem exists_straightened_loopRegion (hg : ContDiff ℝ ∞ g) (hh : 0 < h)
    (hℓc : ContinuousOn ℓ (closedBall 0 1)) (hℓi : InjOn ℓ (closedBall 0 1))
    (hlow : ∀ w, ‖w‖ = 1 → w.im ≤ 0 → (ℓ w).im = h)
    (habove : ∀ w ∈ closedBall (0 : ℂ) 1, ¬(‖w‖ = 1 ∧ w.im ≤ 0) → h < (ℓ w).im)
    (hside : ∀ y ∈ Icc (-h) h, g ⟨(ℓ (-1)).re, y⟩ = 0 ∧ g ⟨(ℓ 1).re, y⟩ = 0)
    (hsideReg : ∀ y ∈ Icc 0 h,
      fderiv ℝ g ⟨(ℓ (-1)).re, y⟩ 1 ≠ 0 ∧ fderiv ℝ g ⟨(ℓ 1).re, y⟩ 1 ≠ 0)
    (hup : ∀ w, ‖w‖ = 1 → 0 < w.im → g (ℓ w) = 0 ∧ fderiv ℝ g (ℓ w) ≠ 0) :
    ∃ Γ : ℂ → ℂ, ContDiff ℝ ∞ Γ ∧ (∀ z, Bijective (fderiv ℝ Γ z)) ∧ Injective Γ ∧
      (∀ z, (Γ z).im = 0 ↔ z.im = 0) ∧ (∀ z, 0 < (Γ z).im ↔ 0 < z.im) ∧
      (∀ z, 0 ≤ z.im → ‖z‖ ≤ 1 → Γ z ∈ loopRegion ℓ h) ∧
      (Γ 1 = ((ℓ (-1)).re : ℂ) ∨ Γ 1 = ((ℓ 1).re : ℂ)) ∧
      ∀ w, 0 ≤ w.im → ‖w‖ = 1 → ∀ᶠ v in 𝓝 w, 0 ≤ v.im → g (Γ v) = 0 → ‖v‖ = 1 := by
  classical
  set a := (ℓ (-1)).re with hadef
  set b := (ℓ 1).re with hbdef
  have h1 : ℓ 1 = ⟨b, h⟩ := Complex.ext rfl (hlow 1 (by simp) (by simp))
  have hm1 : ℓ (-1) = ⟨a, h⟩ := Complex.ext rfl (hlow (-1) (by simp) (by simp))
  have hab : a ≠ b := fun e => by
    have := hℓi (by simp) (by simp) (show ℓ (-1) = ℓ 1 by rw [h1, hm1, e])
    norm_num at this
  -- the lower half circle goes onto the segment between the feet
  set lam : ℝ → ℂ := fun s => exp ((-(π * s) : ℝ) * I) with hlamdef
  set mu : ℝ → ℂ := fun s => exp ((π * s : ℝ) * I) with hmudef
  have hlam : ∀ s ∈ Icc (0 : ℝ) 1, lam s ∈ closedBall (0 : ℂ) 1 ∧ ‖lam s‖ = 1 ∧ (lam s).im ≤ 0 := by
    intro s hs
    refine ⟨mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le,
      Complex.norm_exp_ofReal_mul_I _, ?_⟩
    rw [show (lam s).im = Real.sin (-(π * s)) from exp_ofReal_mul_I_im _, Real.sin_neg]
    exact neg_nonpos.2 (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_nonneg hs.1)
      (mul_le_of_le_one_right Real.pi_nonneg hs.2))
  have hmu : ∀ s, mu s ∈ closedBall (0 : ℂ) 1 ∧ ‖mu s‖ = 1 := fun s =>
    ⟨mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le,
      Complex.norm_exp_ofReal_mul_I _⟩
  have hmupos : ∀ s ∈ Ioo (0 : ℝ) 1, 0 < (mu s).im := fun s hs => by
    rw [show (mu s).im = Real.sin (π * s) from exp_ofReal_mul_I_im _]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs.1)
      (mul_lt_of_lt_one_right Real.pi_pos hs.2)
  have hmu0 : mu 0 = 1 := by simp [mu]
  have hmu1 : mu 1 = -1 := by simp [mu, Complex.exp_pi_mul_I]
  have hlam0 : lam 0 = 1 := by simp [lam]
  have hlam1 : lam 1 = -1 := by
    simp [lam, Complex.exp_neg, Complex.exp_pi_mul_I]
  have hlower : ∀ w, ‖w‖ = 1 → w.im ≤ 0 → ∃ s ∈ Icc (0 : ℝ) 1, w = lam s := by
    intro w hw hwi
    refine ⟨Real.arccos w.re / π, ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_nonneg,
      (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩, ?_⟩
    have hsq : w.re * w.re + w.im * w.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
    refine Complex.ext ?_ ?_
    · rw [show (lam _).re = Real.cos (-(π * _)) from exp_ofReal_mul_I_re _, Real.cos_neg,
        mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (by nlinarith) (by nlinarith)]
    · rw [show (lam _).im = Real.sin (-(π * _)) from exp_ofReal_mul_I_im _, Real.sin_neg,
        mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos]
      have : 1 - w.re ^ 2 = (-w.im) ^ 2 := by nlinarith
      rw [this, Real.sqrt_sq (neg_nonneg.2 hwi), neg_neg]
  set x : ℝ → ℝ := fun s => (ℓ (lam s)).re
  have hxc : ContinuousOn x (Icc 0 1) := continuous_re.comp_continuousOn
    (hℓc.comp (by fun_prop : Continuous lam).continuousOn fun s hs => (hlam s hs).1)
  have hxi : InjOn x (Icc 0 1) := fun s hs t ht hst => by
    have he := hℓi (hlam s hs).1 (hlam t ht).1 (Complex.ext hst (by
      rw [hlow _ (hlam s hs).2.1 (hlam s hs).2.2, hlow _ (hlam t ht).2.1 (hlam t ht).2.2]))
    have hre : Real.cos (π * s) = Real.cos (π * t) := by
      have := congrArg Complex.re he
      rwa [show (lam s).re = Real.cos (-(π * s)) from exp_ofReal_mul_I_re _,
        show (lam t).re = Real.cos (-(π * t)) from exp_ofReal_mul_I_re _, Real.cos_neg,
        Real.cos_neg] at this
    exact mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
      ⟨mul_nonneg Real.pi_nonneg hs.1, mul_le_of_le_one_right Real.pi_nonneg hs.2⟩
      ⟨mul_nonneg Real.pi_nonneg ht.1, mul_le_of_le_one_right Real.pi_nonneg ht.2⟩ hre)
  have hximg : ∀ y, y ∈ uIcc a b ↔ ∃ s ∈ Icc (0 : ℝ) 1, x s = y := by
    intro y
    have hx0 : x 0 = b := by simp [x, hlam0, b]
    have hx1 : x 1 = a := by simp [x, hlam1, a]
    rcases hxc.strictMonoOn_of_injOn_Icc' zero_le_one hxi with hm | hm
    · have := hm.monotoneOn.image_Icc_subset
      rw [hx0, hx1] at this
      have hba : b ≤ a := hx0 ▸ hx1 ▸ hm.monotoneOn (by simp) (by simp) zero_le_one
      rw [uIcc_comm, uIcc_of_le hba]
      refine ⟨fun hy => ?_, fun ⟨s, hs, e⟩ => e ▸ this ⟨s, hs, rfl⟩⟩
      exact intermediate_value_Icc zero_le_one hxc (by rwa [hx0, hx1])
    · have := hm.antitoneOn.image_Icc_subset
      rw [hx0, hx1] at this
      have hba : a ≤ b := hx0 ▸ hx1 ▸ hm.antitoneOn (by simp) (by simp) zero_le_one
      rw [uIcc_of_le hba]
      refine ⟨fun hy => ?_, fun ⟨s, hs, e⟩ => e ▸ this ⟨s, hs, rfl⟩⟩
      exact intermediate_value_Icc' zero_le_one hxc (by rwa [hx0, hx1])
  -- the arc, continued a little below the axis
  set e : ℝ → ℂ := fun s => if s ≤ 0 then ⟨b, h + s⟩ else if s ≤ 1 then ℓ (mu s)
    else ⟨a, h - (s - 1)⟩ with hedef
  set J := Icc (-(2 * h)) (1 + 2 * h)
  have eq₁ : EqOn e (fun s => ⟨b, h + s⟩) (Iic 0) := fun s hs => if_pos hs
  have eq₂ : EqOn e (fun s => ℓ (mu s)) (Icc 0 1) := fun s hs => by
    rcases hs.1.eq_or_lt with rfl | h0
    · simp [e, hmu0, h1]
    · simp [e, not_le.2 h0, hs.2]
  have eq₃ : EqOn e (fun s => ⟨a, h - (s - 1)⟩) (Ici 1) := fun s hs => by
    have hs' : (1 : ℝ) ≤ s := hs
    rcases hs'.eq_or_lt with rfl | h0
    · simp [e, hmu1, hm1]
    · simp [e, not_le.2 h0, not_le.2 (zero_lt_one.trans h0)]
  have hec : Continuous fun s : Icc (0 : ℝ) 1 => ℓ (mu s) :=
    (hℓc.comp_continuous ((by fun_prop : Continuous mu).comp continuous_subtype_val)
      fun s => (hmu _).1)
  have hJ : ContinuousOn e J := by
    have c1 : ContinuousOn e (Iic 0) := ((by
      simp only [Complex.mk_eq_add_mul_I]; fun_prop :
        Continuous fun s : ℝ => (⟨b, h + s⟩ : ℂ)).continuousOn).congr eq₁
    have c2 : ContinuousOn e (Icc 0 1) :=
      (continuousOn_iff_continuous_domRestrict.2 hec).congr eq₂
    have c3 : ContinuousOn e (Ici 1) := ((by
      simp only [Complex.mk_eq_add_mul_I]; fun_prop :
        Continuous fun s : ℝ => (⟨a, h - (s - 1)⟩ : ℂ)).continuousOn).congr eq₃
    refine ((c1.union_of_isClosed c2 isClosed_Iic isClosed_Icc).union_of_isClosed c3
      (isClosed_Iic.union isClosed_Icc) isClosed_Ici).mono fun s _ => ?_
    rcases le_total s 0 with h0 | h0
    · exact .inl (.inl h0)
    rcases le_total s 1 with h1 | h1
    · exact .inl (.inr ⟨h0, h1⟩)
    · exact .inr h1
  have hpos : ∀ s ∈ Ioo (0 : ℝ) 1, h < (e s).im := fun s hs => by
    rw [eq₂ (Ioo_subset_Icc_self hs)]
    exact habove _ (hmu s).1 fun hn => absurd hn.2 (not_le.2 (hmupos s hs))
  have hei : InjOn e J := by
    suffices H : ∀ s t, s < t → e s ≠ e t by
      intro s _ t _ hst
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      exacts [H s t hlt hst, H t s hlt hst.symm]
    intro s t hlt heq
    have hlef : ∀ r, r ≤ 0 → (e r).re = b ∧ (e r).im = h + r := fun r hr => by rw [eq₁ hr]; simp
    have hrig : ∀ r : ℝ, 1 ≤ r → (e r).re = a ∧ (e r).im = h - (r - 1) := fun r hr => by
      rw [eq₃ hr]; simp
    rcases le_or_gt t 0 with ht | ht
    · have := (hlef s (hlt.le.trans ht)).2.symm.trans ((congrArg im heq).trans (hlef t ht).2)
      linarith
    rcases le_or_gt 1 s with hs | hs
    · have := (hrig s hs).2.symm.trans ((congrArg im heq).trans (hrig t (hs.trans hlt.le)).2)
      linarith
    rcases le_or_gt s 0 with hs0 | hs0
    · rcases lt_or_ge t 1 with ht1 | ht1
      · have := hpos t ⟨ht, ht1⟩
        rw [← heq, (hlef s hs0).2] at this
        linarith
      · exact hab ((hrig t ht1).1.symm.trans ((congrArg re heq).symm.trans (hlef s hs0).1))
    · rcases lt_or_ge t 1 with ht1 | ht1
      · rw [eq₂ ⟨hs0.le, hs.le⟩, eq₂ ⟨ht.le, ht1.le⟩] at heq
        have := congrArg Complex.re (hℓi (hmu s).1 (hmu t).1 heq)
        rw [show (mu s).re = Real.cos (π * s) from exp_ofReal_mul_I_re _,
          show (mu t).re = Real.cos (π * t) from exp_ofReal_mul_I_re _] at this
        have := mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos
          ⟨mul_nonneg Real.pi_nonneg hs0.le, mul_le_of_le_one_right Real.pi_nonneg hs.le⟩
          ⟨mul_nonneg Real.pi_nonneg ht.le, mul_le_of_le_one_right Real.pi_nonneg ht1.le⟩ this)
        linarith
      · have := hpos s ⟨hs0, hs⟩
        rw [heq, (hrig t ht1).2] at this
        linarith
  have hezero : ∀ s ∈ J, g (e s) = 0 := fun s hs => by
    rcases le_or_gt s 0 with h0 | h0
    · rw [eq₁ h0]; exact (hside _ ⟨by linarith [hs.1], by linarith⟩).2
    rcases lt_or_ge s 1 with h1 | h1
    · rw [eq₂ ⟨h0.le, h1.le⟩]; exact (hup _ (hmu s).2 (hmupos s ⟨h0, h1⟩)).1
    · rw [eq₃ h1]; exact (hside _ ⟨by linarith [hs.2], by linarith⟩).1
  have hereg : ∀ s ∈ Icc (-h) (1 + h), fderiv ℝ g (e s) ≠ 0 := fun s hs => by
    rcases le_or_gt s 0 with h0 | h0
    · rw [eq₁ h0]
      exact fun hz => (hsideReg (h + s) ⟨by linarith [hs.1], by linarith⟩).2 (by rw [hz]; rfl)
    rcases lt_or_ge s 1 with h1 | h1
    · rw [eq₂ ⟨h0.le, h1.le⟩]; exact (hup _ (hmu s).2 (hmupos s ⟨h0, h1⟩)).2
    · rw [eq₃ h1]
      exact fun hz => (hsideReg (h - (s - 1)) ⟨by linarith [hs.2], by linarith⟩).1 (by rw [hz]; rfl)
  have hhalf : ∀ s ∈ J, 0 ≤ (e s).im ↔ s ∈ Icc (-h) (1 + h) := fun s hs => by
    rcases le_or_gt s 0 with h0 | h0
    · rw [eq₁ h0]
      exact ⟨fun hi => ⟨by simpa using (show -h ≤ s by simp at hi; linarith), by linarith⟩,
        fun hi => by simp; linarith [hi.1]⟩
    rcases lt_or_ge s 1 with h1 | h1
    · exact iff_of_true (hh.trans (hpos s ⟨h0, h1⟩)).le ⟨by linarith, by linarith⟩
    · rw [eq₃ h1]
      exact ⟨fun hi => ⟨by linarith, by simp at hi; linarith⟩, fun hi => by simp; linarith [hi.2]⟩
  have hIJ : Icc (-h) (1 + h) ⊆ J := Icc_subset_Icc (by linarith) (by linarith)
  have hiso : ∀ s ∈ Icc (-h) (1 + h),
      ∀ᶠ z in 𝓝 (e s), g z = 0 → 0 ≤ z.im → z ∈ e '' Icc (-h) (1 + h) := fun s hs => by
    filter_upwards [eventually_mem_image_of_regular_zero hg hJ hei
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ hezero (hereg s hs)] with z hz hgz hzi
    obtain ⟨r, hr, rfl⟩ := hz hgz
    exact mem_image_of_mem e ((hhalf r hr).1 hzi)
  -- the level arc and its straightening
  set θ : ℝ → ℝ := fun t => -h + t * (1 + 2 * h)
  have hθ : θ '' Icc 0 1 = Icc (-h) (1 + h) := by
    ext s
    refine ⟨?_, fun hs => ⟨(s + h) / (1 + 2 * h), ⟨div_nonneg (by linarith [hs.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hs.2])⟩, by simp only [θ]; field_simp; ring⟩⟩
    rintro ⟨t, ht, rfl⟩
    exact ⟨by simp only [θ]; nlinarith [ht.1], by simp only [θ]; nlinarith [ht.2]⟩
  have hθm : ∀ t ∈ Icc (0 : ℝ) 1, θ t ∈ Icc (-h) (1 + h) := fun t ht => hθ ▸ mem_image_of_mem θ ht
  have hθ0 : e (θ 0) = (b : ℂ) := by
    rw [eq₁ (show θ 0 ≤ (0 : ℝ) by simp [θ]; linarith)]; apply Complex.ext <;> simp [θ]
  have hθ1 : e (θ 1) = (a : ℂ) := by
    rw [eq₃ (show (1 : ℝ) ≤ θ 1 by simp [θ]; linarith)]; apply Complex.ext <;> simp [θ]; ring
  obtain ⟨u, hu, huA, hu0, hu1⟩ := exists_levelArc hg (e := e ∘ θ)
    (hJ.comp (by fun_prop : Continuous θ).continuousOn fun t ht => hIJ (hθm t ht))
    (fun s hs t ht hst => mul_right_cancel₀ (show (1 + 2 * h) ≠ 0 by linarith)
      (add_left_cancel (hei (hIJ (hθm s hs)) (hIJ (hθm t ht)) hst)))
    (fun t ht => by
      have h1 : -h < θ t := by simp only [θ]; nlinarith [ht.1]
      have h2 : θ t < 1 + h := by simp only [θ]; nlinarith [ht.2]
      show 0 < (e (θ t)).im
      rcases le_or_gt (θ t) 0 with h0 | h0
      · rw [eq₁ h0]; simp; linarith
      rcases lt_or_ge (θ t) 1 with h3 | h3
      · exact hh.trans (hpos _ ⟨h0, h3⟩)
      · rw [eq₃ h3]; simp; linarith)
    (by simp [hθ0]) (by simp [hθ1]) (fun t ht => hezero _ (hIJ (hθm t ht)))
    (fun t ht => hereg _ (hθm t ht))
    (by simpa [hθ0, Complex.mk_eq_add_mul_I] using (hsideReg 0 ⟨le_rfl, hh.le⟩).2)
    (by simpa [hθ1, Complex.mk_eq_add_mul_I] using (hsideReg 0 ⟨le_rfl, hh.le⟩).1)
    fun t ht => by
      rw [image_comp, hθ]
      exact hiso _ (hθm t ht)
  rw [image_comp, hθ] at huA
  rw [comp_apply, hθ0] at hu0
  rw [comp_apply, hθ1] at hu1
  obtain ⟨F, G, hF, hG, hGF, hFG, hFax, hFim, hFu⟩ := hu.exists_straightening
  rw [huA, hu0, hu1, ofReal_re, ofReal_re] at hFu
  set m := (b + a) / 2
  set c := |b - a| / 2
  have hc : 0 < c := half_pos (abs_pos.2 (sub_ne_zero.2 hab.symm))
  set A : ℂ → ℂ := fun z => (m : ℂ) + (c : ℂ) * z
  have hAim : ∀ z, (A z).im = c * z.im := fun z => by simp [A]
  have hGax : ∀ z : ℂ, z.im = 0 → G z = z := fun z hz => by
    conv_lhs => rw [← hFax z hz, hGF]
  have hG0 : ∀ z, (G z).im = 0 ↔ z.im = 0 := fun z =>
    ⟨fun hz => by rwa [← hFG z, hFax _ hz], fun hz => by rwa [hGax z hz]⟩
  have hGnn : ∀ z, 0 ≤ (G z).im ↔ 0 ≤ z.im := fun z => by rw [← hFim (G z), hFG]
  have hGpos : ∀ z, 0 < (G z).im ↔ 0 < z.im := fun z => by
    rw [lt_iff_le_and_ne, hGnn, lt_iff_le_and_ne, ne_comm, Ne, hG0, ne_comm]
  have hΓ0 : ∀ z, (G (A z)).im = 0 ↔ z.im = 0 := fun z => by
    rw [hG0, hAim, mul_eq_zero_iff_left hc.ne']
  have hΓpos : ∀ z, 0 < (G (A z)).im ↔ 0 < z.im := fun z => by
    rw [hGpos, hAim, mul_pos_iff_of_pos_left hc]
  have hnorm : ∀ z, ‖A z - m‖ = c * ‖z‖ := fun z => by
    simp [A, abs_of_pos hc]
  -- the arc goes to the semicircle
  have hEsemi : ∀ z : ℂ, 0 ≤ z.im → (G (A z) ∈ e '' Icc (-h) (1 + h) ↔ ‖z‖ = 1) := fun z hz => by
    rw [← (hGF.injective).mem_set_image, hFu, hFG]
    refine ⟨fun hm => ?_, fun hm => ⟨by rw [hAim]; exact mul_nonneg hc.le hz, by
      rw [hnorm, hm, mul_one]⟩⟩
    have := hm.2
    rw [hnorm] at this
    exact (mul_eq_left₀ hc.ne').1 this
  -- the open half disc stays in the region
  set R := loopRegion ℓ h
  have hRc : IsClosed R := ((isCompact_uIcc.reProdIm isCompact_Icc).union
    ((isCompact_closedBall 0 1).image_of_continuousOn hℓc)).isClosed
  have hball : ℓ '' ball 0 1 ⊆ {z | h < z.im} := by
    rintro _ ⟨w, hw, rfl⟩
    exact habove w (ball_subset_closedBall hw) fun hn => (mem_ball_zero_iff.1 hw).ne hn.1
  have hopen : IsOpen (ℓ '' ball 0 1) :=
    isOpen_image_of_continuousOn_injOn isOpen_ball (hℓc.mono ball_subset_closedBall)
      (hℓi.mono ball_subset_closedBall)
  have hclosed : IsClosed (e '' Icc (-h) (1 + h)) :=
    (isCompact_Icc.image_of_continuousOn (hJ.mono hIJ)).isClosed
  have hint : ∀ z ∈ R, 0 < z.im → z ∉ e '' Icc (-h) (1 + h) → R ∈ 𝓝 z := by
    intro z hz hzi hze
    have hupper : ∀ w, ‖w‖ = 1 → 0 < w.im → ℓ w ∈ e '' Icc (-h) (1 + h) := fun w hw hwi => by
      have hsq : w.re * w.re + w.im * w.im = 1 := by
        rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
      set r := Real.arccos w.re / π
      have hr : r ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_nonneg,
        (div_le_one Real.pi_pos).2 (Real.arccos_le_pi _)⟩
      refine ⟨r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_⟩
      rw [eq₂ hr]
      refine congrArg ℓ (Complex.ext ?_ ?_)
      · rw [show (mu r).re = Real.cos (π * r) from exp_ofReal_mul_I_re _,
          mul_div_cancel₀ _ Real.pi_ne_zero, Real.cos_arccos (by nlinarith) (by nlinarith)]
      · rw [show (mu r).im = Real.sin (π * r) from exp_ofReal_mul_I_im _,
          mul_div_cancel₀ _ Real.pi_ne_zero, Real.sin_arccos,
          show 1 - w.re ^ 2 = w.im ^ 2 by nlinarith, Real.sqrt_sq hwi.le]
    have hrect : z.re ∈ uIcc a b → z.im ≤ h → R ∈ 𝓝 z := fun hzr hzh => by
      have hne : z.re ≠ a ∧ z.re ≠ b := by
        constructor <;> intro heq <;> refine hze ?_
        · exact ⟨1 + (h - z.im), ⟨by linarith, by linarith⟩, by
            rw [eq₃ (show (1 : ℝ) ≤ 1 + (h - z.im) by linarith)]
            apply Complex.ext <;> simp [heq]⟩
        · exact ⟨z.im - h, ⟨by linarith, by linarith⟩, by
            rw [eq₁ (show z.im - h ≤ (0 : ℝ) by linarith)]
            apply Complex.ext <;> simp [heq]⟩
      have hreo : uIcc a b ∈ 𝓝 z.re := by
        rcases le_total a b with hab' | hab'
        · rw [uIcc_of_le hab'] at hzr ⊢
          exact Icc_mem_nhds (lt_of_le_of_ne hzr.1 hne.1.symm) (lt_of_le_of_ne hzr.2 hne.2)
        · rw [uIcc_of_ge hab'] at hzr ⊢
          exact Icc_mem_nhds (lt_of_le_of_ne hzr.1 hne.2.symm) (lt_of_le_of_ne hzr.2 hne.1)
      have hre' : ∀ᶠ v in 𝓝 z, v.re ∈ uIcc a b := continuous_re.continuousAt.preimage_mem_nhds hreo
      rcases hzh.lt_or_eq with hzh' | hzh'
      · filter_upwards [hre', continuous_im.continuousAt.preimage_mem_nhds
          (Icc_mem_nhds hzi hzh')] with v hv hv'
        exact .inl ⟨hv, hv'⟩
      obtain ⟨r, hr, hrb⟩ := Metric.eventually_nhds_iff_ball.1 (hre'.and
        ((hclosed.isOpen_compl.eventually_mem hze).and
          ((continuous_im.continuousAt.eventually (lt_mem_nhds hzi)))))
      set V := ball z r ∩ {v | h < v.im}
      have hV : IsPreconnected V :=
        ((convex_ball z r).inter (convex_halfSpace_im_gt h)).isPreconnected
      obtain ⟨s, hs, hxs⟩ := (hximg z.re).1 hzr
      have hzs : ℓ (lam s) = z := Complex.ext hxs (by
        rw [hlow _ (hlam s hs).2.1 (hlam s hs).2.2, hzh'])
      have hcl : z ∈ closure (ℓ '' ball 0 1) := hzs ▸
        ((hℓc _ (hlam s hs).1).mono ball_subset_closedBall).mem_closure_image
          (by rw [closure_ball _ one_ne_zero]; exact (hlam s hs).1)
      obtain ⟨y, hyr, hy⟩ := mem_closure_iff.1 hcl _ isOpen_ball (mem_ball_self hr)
      have hsub : V ⊆ ℓ '' ball 0 1 := by
        refine hV.subset_of_closure_inter_subset hopen ⟨y, ⟨hyr, hball hy⟩, hy⟩ ?_
        rintro v ⟨hv, hvV⟩
        obtain ⟨w, hw, rfl⟩ : v ∈ ℓ '' closedBall 0 1 :=
          closure_minimal (image_mono ball_subset_closedBall)
            ((isCompact_closedBall 0 1).image_of_continuousOn hℓc).isClosed hv
        refine mem_image_of_mem ℓ (mem_ball_zero_iff.2 (lt_of_le_of_ne
          (mem_closedBall_zero_iff.1 hw) fun hn => ?_))
        rcases le_or_gt w.im 0 with hwi | hwi
        · exact absurd (hlow w hn hwi) hvV.2.ne'
        · exact (hrb _ hvV.1).2.1 (hupper w hn hwi)
      refine mem_of_superset (ball_mem_nhds z hr) fun v hv => ?_
      rcases le_or_gt v.im h with hvh | hvh
      · exact .inl ⟨(hrb v hv).1, (hrb v hv).2.2.le, hvh⟩
      · exact .inr (image_mono ball_subset_closedBall (hsub ⟨hv, hvh⟩))
    rcases hz with ⟨hzr, hzh⟩ | ⟨w, hw, rfl⟩
    · exact hrect hzr hzh.2
    · rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with hlt | heq
      · exact mem_of_superset (hopen.mem_nhds (mem_image_of_mem ℓ (mem_ball_zero_iff.2 hlt)))
          ((image_mono ball_subset_closedBall).trans subset_union_right)
      · rcases le_or_gt w.im 0 with hwi | hwi
        · obtain ⟨s, hs, rfl⟩ := hlower w heq hwi
          exact hrect ((hximg _).2 ⟨s, hs, rfl⟩) (hlow _ heq hwi).le
        · exact absurd (hupper w heq hwi) hze
  set Hd : Set ℂ := ball 0 1 ∩ {z | 0 < z.im}
  have hHd : IsPreconnected ((G ∘ A) '' Hd) :=
    ((convex_ball 0 1).inter (convex_halfSpace_im_gt 0)).isPreconnected.image _
      (hG.continuous.comp (by fun_prop)).continuousOn
  have hHdR : (G ∘ A) '' Hd ⊆ R := by
    have key : ∀ z ∈ (G ∘ A) '' Hd, z ∈ R → z ∈ interior R := by
      rintro _ ⟨v, hv, rfl⟩ hvR
      exact mem_interior_iff_mem_nhds.2 (hint _ hvR ((hΓpos v).2 hv.2) fun hm =>
        (mem_ball_zero_iff.1 hv.1).ne ((hEsemi v hv.2.le).1 hm))
    refine (hHd.subset_of_closure_inter_subset isOpen_interior ?_ ?_).trans interior_subset
    · have hm : m ∈ uIcc a b := by
        rcases le_total a b with hab' | hab'
        · rw [uIcc_of_le hab']; constructor <;> simp only [m] <;> linarith
        · rw [uIcc_of_ge hab']; constructor <;> simp only [m] <;> linarith
      have hev : ∀ᶠ η : ℝ in 𝓝 0, η < h ∧ ‖(c : ℂ)⁻¹ * (F ⟨m, η⟩ - m)‖ < 1 := by
        have hc' : Continuous fun η : ℝ => ‖(c : ℂ)⁻¹ * (F ⟨m, η⟩ - m)‖ :=
          (continuous_const.mul ((hF.continuous.comp (by
            show Continuous fun η : ℝ => (⟨m, η⟩ : ℂ)
            simp only [Complex.mk_eq_add_mul_I]; fun_prop)).sub continuous_const)).norm
        refine (gt_mem_nhds hh).and ((hc'.tendsto 0).eventually (gt_mem_nhds ?_))
        rw [show (⟨m, 0⟩ : ℂ) = (m : ℂ) from rfl, hFax _ (ofReal_im m), sub_self, mul_zero,
          norm_zero]
        exact zero_lt_one
      obtain ⟨η, ⟨hη1, hη2⟩, hη : (0 : ℝ) < η⟩ :=
        ((hev.filter_mono nhdsWithin_le_nhds).and
          (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
      set v := (c : ℂ)⁻¹ * (F ⟨m, η⟩ - m)
      have hGv : G (A v) = ⟨m, η⟩ := by
        rw [show A v = F ⟨m, η⟩ by
          simp only [A, v]; rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.2 hc.ne')]; ring, hGF]
      have hvmem : v ∈ Hd := ⟨mem_ball_zero_iff.2 hη2, (hΓpos v).1 (by rw [hGv]; exact hη)⟩
      exact ⟨G (A v), mem_image_of_mem _ hvmem, key _ (mem_image_of_mem _ hvmem)
        (hGv ▸ .inl ⟨hm, hη.le, hη1.le⟩)⟩
    · exact fun z hz => key z hz.2 (closure_minimal interior_subset hRc hz.1)
  refine ⟨G ∘ A, hG.comp (contDiff_const.add (contDiff_const.mul contDiff_id)), fun z => ?_,
    hFG.injective.comp fun x y hxy => mul_left_cancel₀ (ofReal_ne_zero.2 hc.ne')
      (add_left_cancel hxy), hΓ0, hΓpos, fun z hz hz1 => ?_, ?_, fun w hw hw1 => ?_⟩
  · have hA : HasFDerivAt A ((c : ℂ) • ContinuousLinearMap.id ℝ ℂ) z :=
      ((hasFDerivAt_id z).const_mul (c : ℂ)).const_add _
    rw [(((hG.differentiable (by simp) _).hasFDerivAt.comp z hA)).fderiv,
      ContinuousLinearMap.coe_comp]
    have hGd : Bijective (fderiv ℝ G (A z)) := by
      have h1 : (fderiv ℝ F (G (A z))).comp (fderiv ℝ G (A z)) = ContinuousLinearMap.id ℝ ℂ := by
        rw [← fderiv_comp _ (hF.differentiable (by simp) _) (hG.differentiable (by simp) _),
          show F ∘ G = id from funext hFG, fderiv_id]
      have hi : Injective (fderiv ℝ G (A z)) := fun x y hxy => by
        have := congrArg (fderiv ℝ F (G (A z))) hxy
        rwa [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h1] at this
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    refine hGd.comp ⟨fun x y hxy => ?_, fun y => ⟨(c : ℂ)⁻¹ * y, ?_⟩⟩
    · exact mul_left_cancel₀ (ofReal_ne_zero.2 hc.ne') hxy
    · simp [hc.ne']
  · have hcl : z ∈ closure Hd := by
      refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
        (f := fun ε : ℝ => (1 - ε : ℝ) • z + (ε / 2 : ℝ) • I) ?_ ?_
      · exact Tendsto.mono_left ((Continuous.tendsto' (by fun_prop) _ _ (by simp)))
          nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
        · refine (norm_add_le _ _).trans_lt ?_
          rw [norm_smul, norm_smul, norm_I, Real.norm_of_nonneg (by linarith [hε.2]),
            Real.norm_of_nonneg (by linarith [hε.1])]
          nlinarith [hε.1, hε.2]
        · show 0 < ((1 - ε : ℝ) • z + (ε / 2 : ℝ) • I).im
          simp
          nlinarith [hε.1, hε.2]
    exact closure_minimal hHdR hRc
      (image_closure_subset_closure_image (hG.continuous.comp (by fun_prop)) ⟨z, hcl, rfl⟩)
  · show G (A 1) = _ ∨ G (A 1) = _
    rw [hGax _ (by simp [A])]
    rcases abs_cases (b - a) with ⟨hab', -⟩ | ⟨hab', -⟩
    · right; simp [A, m, c, hab']; ring
    · left; simp [A, m, c, hab']; ring
  · obtain ⟨s, hs, hsw⟩ := (hEsemi w hw).2 hw1
    have hcont : ContinuousAt (G ∘ A) w := (hG.continuous.comp (by fun_prop)).continuousAt
    filter_upwards [hcont.eventually (hsw ▸ hiso s hs)] with v hv hvi hvg
    exact (hEsemi v hvi).1 (hv hvg (by
      rw [comp_apply, hGnn, hAim]; exact mul_nonneg hc.le hvi))

end Canon.PlaneCurves

end
