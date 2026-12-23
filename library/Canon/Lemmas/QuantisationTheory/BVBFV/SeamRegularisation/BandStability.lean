/-
Forms over feet, heights and width on velocities tame in the width.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Tame velocities in a window

A form over feet, two heights and a width is stable in a window of some widths if, on velocities
whose heights and width move at most like the square root of the width, it depends on the feet
alone up to an error which tends to zero with the width.  It is then small on velocities one of
which moves no foot.  So its integrals along stages homogeneous of degree one are small like the
square root of the width, and its differential cut off by a function homogeneous of degree zero
is small.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsTameStable`: stable.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsTameSmall`: small like a function of the width.
* `QuantisationTheory.BVBFV.SeamRegularisation.IsVerticalSmall`: small if one velocity moves no
  foot.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsVerticalSmall.stage`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsTameStable.pullback_sub`
* `QuantisationTheory.BVBFV.SeamRegularisation.IsTameSmall.cutOff`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function MeasureTheory
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- The two heights within `C` widths, at the width `w`. -/
def windowHeights (C w : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {h | |h.1| ≤ C * w ∧ |h.2.1| ≤ C * w ∧ h.2.2 = w}

theorem windowHeights_mono {C C' w : ℝ} (hw : 0 ≤ w) (hC : C ≤ C') :
    windowHeights C w ⊆ windowHeights C' w := fun _ h =>
  ⟨h.1.trans (mul_le_mul_of_nonneg_right hC hw), h.2.1.trans (mul_le_mul_of_nonneg_right hC hw),
    h.2.2⟩

theorem isCompact_windowHeights (C w : ℝ) : IsCompact (windowHeights C w) := by
  refine (((isCompact_Icc (a := -(C * w)) (b := C * w)).prod
    ((isCompact_Icc (a := -(C * w)) (b := C * w)).prod (isCompact_singleton (x := w)))
    ).of_isClosed_subset ?_ fun h hh => ⟨abs_le.1 hh.1, abs_le.1 hh.2.1, hh.2.2⟩)
  exact (isClosed_le continuous_fst.abs continuous_const).inter
    ((isClosed_le (continuous_fst.comp continuous_snd).abs continuous_const).inter
      (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const))

/-- A height in the window, divided by its width, is in the window of width one. -/
theorem inv_smul_mem_windowHeights {C w : ℝ} (hw : 0 < w) {h : ℝ × ℝ × ℝ}
    (hh : h ∈ windowHeights C w) : w⁻¹ • h ∈ windowHeights C 1 := by
  obtain ⟨h1, h2, h3⟩ := hh
  simp only [windowHeights, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
    abs_inv, abs_of_pos hw, mul_one, h3, inv_mul_cancel₀ hw.ne', and_true]
  exact ⟨by rwa [inv_mul_le_iff₀ hw, mul_comm], by rwa [inv_mul_le_iff₀ hw, mul_comm]⟩

/-- **A bound for each positive error gives one tending to zero.** -/
theorem exists_tendsto_bound_of_forall {α : Type*} (P : α → Prop) (wd : α → ℝ) (f : α → ℝ)
    (h : ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ a, P a → wd a ≤ r → |f a| ≤ ε) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ κ : ℝ → ℝ, Tendsto κ (𝓝[>] 0) (𝓝 0) ∧
      ∀ r ∈ Ioc 0 r₀, ∀ a, P a → wd a ≤ r → |f a| ≤ κ r := by
  obtain ⟨r₀, hr₀, hb⟩ := h 1 one_pos
  set S : ℝ → Set ℝ := fun r => insert 0 ((fun a => |f a|) '' {a | P a ∧ wd a ≤ r}) with hS
  refine ⟨r₀, hr₀, fun r => sSup (S r), ?_, fun r hr a ha har => ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨r₁, hr₁, hε₁⟩ := h (ε / 2) (half_pos hε)
    filter_upwards [Ioo_mem_nhdsGT hr₁] with r hr
    have hle : ∀ x ∈ S r, x ≤ ε / 2 := by
      rintro x (rfl | ⟨a, ⟨ha, har⟩, rfl⟩)
      · exact (half_pos hε).le
      · exact hε₁ a ha (har.trans hr.2.le)
    have h0 : 0 ≤ sSup (S r) := le_csSup ⟨ε / 2, hle⟩ (mem_insert 0 _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
    exact (csSup_le (insert_nonempty _ _) hle).trans_lt (half_lt_self hε)
  · refine le_csSup ⟨1, ?_⟩ (mem_insert_of_mem _ ⟨a, ⟨ha, har⟩, rfl⟩)
    rintro x (rfl | ⟨b, ⟨hb1, hb2⟩, rfl⟩)
    · exact zero_le_one
    · exact hb b hb1 (hb2.trans hr.2)

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {q : ℕ}

/-- **Tame velocities**: the feet move at most by `C`, the heights and width by `C` times the
square root of the width. -/
def IsTame (C w : ℝ) (u : Fin q → X × (ℝ × ℝ × ℝ)) : Prop :=
  ∀ i, ‖(u i).1‖ ≤ C ∧ ‖(u i).2‖ ≤ C * √w

omit [NormedSpace ℝ X] in
theorem IsTame.mono {C C' w : ℝ} {u : Fin q → X × (ℝ × ℝ × ℝ)} (h : IsTame C w u) (hC : C ≤ C') :
    IsTame C' w u := fun i =>
  ⟨(h i).1.trans hC, (h i).2.trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg w))⟩

/-- **Stable**: in windows at small widths, on tame velocities, the form depends on the feet and
their velocities alone up to any given error. -/
def IsTameStable (O : Set X)
    (D : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ r > (0 : ℝ), ∀ v ∈ O, ∀ w ∈ Ioc 0 r,
    ∀ h ∈ windowHeights C w, ∀ h' ∈ windowHeights C w, ∀ u u' : Fin q → X × (ℝ × ℝ × ℝ),
      IsTame C w u → IsTame C w u' → (∀ i, (u' i).1 = (u i).1) →
        |D (v, h) u - D (v, h') u'| ≤ ε

/-- **Small like `m`**: in windows at small widths, at heights in `H`, on tame velocities, the
form is at most any given multiple of `m` of the width. -/
def IsTameSmall (O : Set X) (H : Set (ℝ × ℝ × ℝ)) (m : ℝ → ℝ)
    (D : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ r > (0 : ℝ), ∀ v ∈ O, ∀ w ∈ Ioc 0 r, ∀ h ∈ windowHeights C w, h ∈ H →
    ∀ u, IsTame C w u → |D (v, h) u| ≤ ε * m w

/-- **Small if the first velocity moves no foot.** -/
def IsVerticalSmall (O : Set X) (H : Set (ℝ × ℝ × ℝ)) (m : ℝ → ℝ)
    (D : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ) : Prop :=
  ∀ C ε : ℝ, 0 < ε → ∃ r > (0 : ℝ), ∀ v ∈ O, ∀ w ∈ Ioc 0 r, ∀ h ∈ windowHeights C w, h ∈ H →
    ∀ u, IsTame C w u → (u 0).1 = 0 → |D (v, h) u| ≤ ε * m w

/-- A map of heights and time which keeps windows and moves heights at most like the width in the
time. -/
def IsStageBounded (f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∀ C : ℝ, ∃ C' ≥ (0 : ℝ), ∀ w > (0 : ℝ), ∀ h ∈ windowHeights C w, ∀ τ ∈ Icc (0 : ℝ) 1,
    f (h, τ) ∈ windowHeights C' w ∧
      ∀ a ρ, ‖fderiv ℝ f (h, τ) (a, ρ)‖ ≤ C' * (‖a‖ + w * |ρ|)

/-- **A map homogeneous of degree one which keeps the width is bounded like a stage.** -/
theorem isStageBounded_of_homogeneous {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ}
    (hf : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ∀ τ, ContDiffAt ℝ ∞ f (h, τ))
    (hhom : ∀ w : ℝ, 0 < w → ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ∀ τ, f (w • h, τ) = w • f (h, τ))
    (hwd : ∀ h τ, (f (h, τ)).2.2 = h.2.2) : IsStageBounded f := by
  intro C
  have hK := (isCompact_windowHeights C 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
  have hpos : ∀ x ∈ windowHeights C 1 ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ f x := fun x hx =>
    hf x.1 (by rw [hx.1.2.2]; exact one_pos) x.2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => (hpos x hx).continuousAt.continuousWithinAt : ContinuousOn f _)
  obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn
    (fun x hx => ((hpos x hx).continuousAt_fderiv (by simp)).continuousWithinAt :
      ContinuousOn (fderiv ℝ f) _)
  refine ⟨|M| + |M'|, by positivity, fun w hw h hh τ hτ => ?_⟩
  set h₁ := w⁻¹ • h
  have hh₁ : h₁ ∈ windowHeights C 1 := inv_smul_mem_windowHeights hw hh
  have h₁p : 0 < h₁.2.2 := by rw [hh₁.2.2]; exact one_pos
  have hwh : w • h₁ = h := smul_inv_smul₀ hw.ne' h
  refine ⟨?_, fun a ρ => ?_⟩
  · have hle : ‖f (h₁, τ)‖ ≤ |M| + |M'| :=
      (hM (h₁, τ) ⟨hh₁, hτ⟩).trans ((le_abs_self M).trans (le_add_of_nonneg_right (abs_nonneg _)))
    refine ⟨?_, ?_, by rw [hwd, hh.2.2]⟩ <;>
      rw [← hwh, hhom w hw h₁ h₁p τ] <;>
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_pos hw] <;>
      rw [mul_comm w]
    · exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans
        ((norm_fst_le _).trans hle)) hw.le
    · exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.le.trans
        ((norm_fst_le _).trans ((norm_snd_le _).trans hle))) hw.le
  · set L : (ℝ × ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ × ℝ) × ℝ :=
      (w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).prodMap (ContinuousLinearMap.id ℝ ℝ) with hL
    have heq : f =ᶠ[𝓝 (h, τ)] fun x => w • f (L x) := by
      filter_upwards [(isOpen_lt continuous_const
        ((continuous_snd.comp continuous_snd).comp continuous_fst)).mem_nhds
          (show 0 < (h, τ).1.2.2 by rw [hh.2.2]; exact hw)] with x hx
      have hx' : 0 < (w⁻¹ • x.1).2.2 := mul_pos (inv_pos.2 hw) hx
      show f x = w • f (w⁻¹ • x.1, x.2)
      rw [← hhom w hw _ hx', smul_inv_smul₀ hw.ne']
    have hd : HasFDerivAt (fun x => w • f (L x)) (w • (fderiv ℝ f (h₁, τ)).comp L) (h, τ) :=
      (((hf h₁ h₁p τ).differentiableAt (by simp)).hasFDerivAt.comp (h, τ)
        (L.hasFDerivAt)).const_smul w
    rw [heq.fderiv_eq, hd.fderiv]
    show ‖w • fderiv ℝ f (h₁, τ) (w⁻¹ • a, ρ)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw]
    refine (mul_le_mul_of_nonneg_left (((fderiv ℝ f (h₁, τ)).le_opNorm _).trans (mul_le_mul
      ((hM' (h₁, τ) ⟨hh₁, hτ⟩).trans ((le_abs_self M').trans
        (le_add_of_nonneg_left (abs_nonneg M))))
      (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _) (by positivity)))
      hw.le).trans_eq ?_
    rw [norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hw]
    field_simp

/-- A function of heights which is bounded in windows, with derivative there at most the inverse
of the width. -/
def IsCutBounded (c : ℝ × ℝ × ℝ → ℝ) : Prop :=
  ∀ C : ℝ, ∃ C' ≥ (0 : ℝ), ∀ w > (0 : ℝ), ∀ h ∈ windowHeights C w,
    |c h| ≤ C' ∧ ∀ a, |fderiv ℝ c h a| ≤ C' * (‖a‖ / w)

/-- **A function homogeneous of degree zero is bounded like a cut-off.** -/
theorem isCutBounded_of_homogeneous {c : ℝ × ℝ × ℝ → ℝ}
    (hc : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → ContDiffAt ℝ ∞ c h)
    (hhom : ∀ w : ℝ, 0 < w → ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → c (w • h) = c h) : IsCutBounded c := by
  intro C
  have hpos : ∀ h ∈ windowHeights C 1, ContDiffAt ℝ ∞ c h := fun h hh =>
    hc h (by rw [hh.2.2]; exact one_pos)
  obtain ⟨M, hM⟩ := (isCompact_windowHeights C 1).exists_bound_of_continuousOn
    (fun x hx => (hpos x hx).continuousAt.continuousWithinAt : ContinuousOn c _)
  obtain ⟨M', hM'⟩ := (isCompact_windowHeights C 1).exists_bound_of_continuousOn
    (fun x hx => ((hpos x hx).continuousAt_fderiv (by simp)).continuousWithinAt :
      ContinuousOn (fderiv ℝ c) _)
  refine ⟨|M| + |M'|, by positivity, fun w hw h hh => ?_⟩
  have hh₁ := inv_smul_mem_windowHeights hw hh
  have h₁p : 0 < (w⁻¹ • h).2.2 := by rw [hh₁.2.2]; exact one_pos
  refine ⟨?_, fun a => ?_⟩
  · rw [← smul_inv_smul₀ hw.ne' h, hhom w hw _ h₁p]
    exact (Real.norm_eq_abs _).symm.le.trans ((hM _ hh₁).trans
      ((le_abs_self M).trans (le_add_of_nonneg_right (abs_nonneg _))))
  · have heq : c =ᶠ[𝓝 h] fun x => c (w⁻¹ • x) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).mem_nhds
        (show 0 < h.2.2 by rw [hh.2.2]; exact hw)] with x hx
      have h' := hhom w hw (w⁻¹ • x) (mul_pos (inv_pos.2 hw) hx)
      rwa [smul_inv_smul₀ hw.ne'] at h'
    have hd : HasFDerivAt (fun x => c (w⁻¹ • x))
        ((fderiv ℝ c (w⁻¹ • h)).comp (w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ))) h :=
      ((hc _ h₁p).differentiableAt (by simp)).hasFDerivAt.comp h
        ((w⁻¹ • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)).hasFDerivAt)
    rw [heq.fderiv_eq, hd.fderiv]
    show |fderiv ℝ c (w⁻¹ • h) (w⁻¹ • a)| ≤ _
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ c (w⁻¹ • h)).le_opNorm _).trans (mul_le_mul ((hM' _ hh₁).trans
      ((le_abs_self M').trans (le_add_of_nonneg_left (abs_nonneg M)))) ?_ (norm_nonneg _)
        (by positivity))
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hw, inv_mul_eq_div]

variable {O O' : Set X} {H H' : Set (ℝ × ℝ × ℝ)} {m : ℝ → ℝ}
  {D D' : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ}

theorem IsTameStable.mono (h : IsTameStable O D) (hO : O' ⊆ O) : IsTameStable O' D :=
  fun C ε hε => let ⟨r, hr, hb⟩ := h C ε hε; ⟨r, hr, fun v hv => hb v (hO hv)⟩

/-- The difference of stable forms is stable. -/
theorem IsTameStable.sub (h : IsTameStable O D) (h' : IsTameStable O D') :
    IsTameStable O (D - D') := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C (ε / 2) (half_pos hε)
  obtain ⟨r', hr', hb'⟩ := h' C (ε / 2) (half_pos hε)
  refine ⟨min r r', lt_min hr hr', fun v hv w hw a ha a' ha' u u' hu hu' he => ?_⟩
  have h1 := hb v hv w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩ a ha a' ha' u u' hu hu' he
  have h2 := hb' v hv w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩ a ha a' ha' u u' hu hu' he
  simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply]
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (by linarith)

/-- A sum of small forms is small. -/
theorem IsTameSmall.add (h : IsTameSmall O H m D) (h' : IsTameSmall O H m D') :
    IsTameSmall O H m (D + D') := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C (ε / 2) (half_pos hε)
  obtain ⟨r', hr', hb'⟩ := h' C (ε / 2) (half_pos hε)
  refine ⟨min r r', lt_min hr hr', fun v hv w hw a ha hH u hu => ?_⟩
  have h1 := hb v hv w ⟨hw.1, hw.2.trans (min_le_left _ _)⟩ a ha hH u hu
  have h2 := hb' v hv w ⟨hw.1, hw.2.trans (min_le_right _ _)⟩ a ha hH u hu
  simp only [Pi.add_apply, ContinuousAlternatingMap.add_apply]
  exact (abs_add_le _ _).trans (by linarith)

theorem IsTameSmall.neg (h : IsTameSmall O H m D) : IsTameSmall O H m (-D) := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C ε hε
  refine ⟨r, hr, fun v hv w hw a ha hH u hu => ?_⟩
  simpa only [Pi.neg_apply, ContinuousAlternatingMap.neg_apply, abs_neg] using
    hb v hv w hw a ha hH u hu

theorem IsTameSmall.sub (h : IsTameSmall O H m D) (h' : IsTameSmall O H m D') :
    IsTameSmall O H m (D - D') :=
  sub_eq_add_neg D D' ▸ h.add h'.neg

/-- **A stable form is small if the first velocity moves no foot.** -/
theorem IsTameStable.isVerticalSmall
    {D : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ} (h : IsTameStable O D) :
    IsVerticalSmall O H (fun _ => 1) D := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C ε hε
  refine ⟨r, hr, fun v hv w hw a ha _ u hu h0 => ?_⟩
  have hC : 0 ≤ C := (norm_nonneg _).trans (hu 0).1
  have hb' := hb v hv w hw a ha a ha u (update u 0 0) hu (fun i => ?_) fun i => ?_
  · rw [mul_one]
    rwa [ContinuousAlternatingMap.map_coord_zero _ (m := update u 0 0) (0 : Fin (q + 1))
      (update_self (0 : Fin (q + 1)) 0 u), sub_zero] at hb'
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [update_self]
      exact ⟨norm_zero.trans_le hC, norm_zero.trans_le (mul_nonneg hC (Real.sqrt_nonneg w))⟩
    · rw [update_of_ne hi]
      exact hu i
  · rcases eq_or_ne i 0 with rfl | hi
    · rw [update_self, h0, Prod.fst_zero]
    · rw [update_of_ne hi]

theorem IsTameSmall.isVerticalSmall
    {D : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ} (h : IsTameSmall O H m D) :
    IsVerticalSmall O H m D := fun C ε hε => by
  obtain ⟨r, hr, hb⟩ := h C ε hε
  exact ⟨r, hr, fun v hv w hw a ha hH u hu _ => hb v hv w hw a ha hH u hu⟩

/-- **The integral along a stage is small like the square root of the width times.** -/
theorem IsVerticalSmall.stage
    {D : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hD : IsVerticalSmall O H' m D) {f : (ℝ × ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ} (hf : IsStageBounded f)
    (hH : ∀ h ∈ H, 0 < h.2.2 → ∀ τ ∈ Icc (0 : ℝ) 1, f (h, τ) ∈ H')
    {D' : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ}
    (hD' : ∀ C : ℝ, ∃ r > (0 : ℝ), ∀ v ∈ O, ∀ w ∈ Ioc 0 r, ∀ h ∈ windowHeights C w, h ∈ H →
      ∀ u : Fin q → X × (ℝ × ℝ × ℝ), D' (v, h) u = ∫ τ in (0 : ℝ)..1, D (v, f (h, τ))
        (Fin.cons (0, fderiv ℝ f (h, τ) (0, 1))
          fun i => ((u i).1, fderiv ℝ f (h, τ) ((u i).2, 0)))) :
    IsTameSmall O H (fun w => √w * m w) D' := fun C ε hε => by
  obtain ⟨C', hC', hfb⟩ := hf C
  obtain ⟨r₁, hr₁, hb⟩ := hD (C' * (1 + |C|) + |C|) ε hε
  obtain ⟨r₂, hr₂, he⟩ := hD' C
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun v hv w hw h hh hhH u hu => ?_⟩
  have hw0 := hw.1
  rw [he v hv w ⟨hw0, hw.2.trans (min_le_right _ _)⟩ h hh hhH u]
  refine (Real.norm_eq_abs _).symm.le.trans
    ((intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * (√w * m w)) fun τ hτ => ?_
      ).trans_eq (by rw [sub_zero, abs_one, mul_one]))
  rw [uIoc_of_le zero_le_one] at hτ
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  obtain ⟨hfw, hfd⟩ := hfb w hw0 h hh τ hτ'
  have hs : 0 < √w := Real.sqrt_pos.2 hw0
  set rest : Fin q → X × (ℝ × ℝ × ℝ) := fun i => ((u i).1, fderiv ℝ f (h, τ) ((u i).2, 0))
  set u₀ : X × (ℝ × ℝ × ℝ) := (0, (√w)⁻¹ • fderiv ℝ f (h, τ) (0, 1)) with hu₀
  have hC₁ : C' ≤ C' * (1 + |C|) + |C| := by nlinarith [abs_nonneg C]
  have htame : IsTame (C' * (1 + |C|) + |C|) w
      (Fin.cons (α := fun _ => X × (ℝ × ℝ × ℝ)) u₀ rest) := by
    refine Fin.cases ?_ fun i => ?_
    · rw [Fin.cons_zero, hu₀]
      refine ⟨norm_zero.trans_le (by positivity), ?_⟩
      rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hs, inv_mul_le_iff₀ hs]
      refine (hfd 0 1).trans ?_
      rw [norm_zero, zero_add, abs_one, mul_one, mul_left_comm √w, Real.mul_self_sqrt hw0.le]
      exact mul_le_mul_of_nonneg_right hC₁ hw0.le
    · rw [Fin.cons_succ]
      refine ⟨(hu i).1.trans ((le_abs_self C).trans (le_add_of_nonneg_left (by positivity))), ?_⟩
      refine (hfd (u i).2 0).trans ?_
      rw [abs_zero, mul_zero, add_zero]
      refine (mul_le_mul_of_nonneg_left ((hu i).2.trans
        (mul_le_mul_of_nonneg_right (le_abs_self C) hs.le)) hC').trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg C]) hs.le
  have hkey := hb v hv w ⟨hw0, hw.2.trans (min_le_left _ _)⟩ _
    (windowHeights_mono hw0.le hC₁ hfw) (hH h hhH (by rw [hh.2.2]; exact hw0) τ hτ') _ htame rfl
  have e : (Fin.cons (α := fun _ => X × (ℝ × ℝ × ℝ)) (0, fderiv ℝ f (h, τ) (0, 1)) rest) =
      update (Fin.cons (α := fun _ => X × (ℝ × ℝ × ℝ)) u₀ rest) 0 (√w • u₀) := by
    rw [Fin.update_cons_zero, hu₀, Prod.smul_mk, smul_zero, smul_inv_smul₀ hs.ne']
  rw [e, ContinuousAlternatingMap.map_update_smul, smul_eq_mul, Fin.update_cons_zero, norm_mul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hkey hs.le

/-- **The change of a stable form under a map of heights is small.** -/
theorem IsTameStable.pullback_sub (hD : IsTameStable O D) {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : IsStageBounded fun x => g x.1)
    {D' : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ}
    (hD' : ∀ C : ℝ, ∃ r > (0 : ℝ), ∀ v ∈ O, ∀ w ∈ Ioc 0 r, ∀ h ∈ windowHeights C w,
      ∀ u : Fin q → X × (ℝ × ℝ × ℝ),
        D' (v, h) u = D (v, g h) fun i => ((u i).1, fderiv ℝ g h (u i).2))
    (hgd : ∀ h : ℝ × ℝ × ℝ, 0 < h.2.2 → DifferentiableAt ℝ g h) :
    IsTameSmall O univ (fun _ => 1) (D' - D) := fun C ε hε => by
  obtain ⟨C', hC', hgb⟩ := hg C
  obtain ⟨r₁, hr₁, hb⟩ := hD (C' * (1 + |C|) + |C|) ε hε
  obtain ⟨r₂, hr₂, he⟩ := hD' C
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun v hv w hw h hh _ u hu => ?_⟩
  have hw0 := hw.1
  obtain ⟨hgw, hgd'⟩ := hgb w hw0 h hh 0 ⟨le_rfl, zero_le_one⟩
  have hd : ∀ a, fderiv ℝ (fun x : (ℝ × ℝ × ℝ) × ℝ => g x.1) (h, (0 : ℝ)) (a, 0) =
      fderiv ℝ g h a := fun a => by
    have hd0 : HasFDerivAt (fun x : (ℝ × ℝ × ℝ) × ℝ => g x.1)
        ((fderiv ℝ g h).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)) (h, (0 : ℝ)) :=
      (hgd h (by rw [hh.2.2]; exact hw0)).hasFDerivAt.comp (h, (0 : ℝ)) hasFDerivAt_fst
    rw [hd0.fderiv]
    rfl
  simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, mul_one]
  rw [he v hv w ⟨hw0, hw.2.trans (min_le_right _ _)⟩ h hh u]
  refine hb v hv w ⟨hw0, hw.2.trans (min_le_left _ _)⟩ _
    (windowHeights_mono hw0.le (by nlinarith [abs_nonneg C]) hgw) h
    (windowHeights_mono hw0.le (by nlinarith [le_abs_self C, abs_nonneg C]) hh) _ _
    (fun i => ⟨?_, ?_⟩) (hu.mono (by nlinarith [le_abs_self C, abs_nonneg C])) fun i => rfl
  · exact (hu i).1.trans ((le_abs_self C).trans (le_add_of_nonneg_left (by positivity)))
  · rw [← hd]
    refine (hgd' (u i).2 0).trans ?_
    rw [abs_zero, mul_zero, add_zero]
    refine (mul_le_mul_of_nonneg_left ((hu i).2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg w))) hC').trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg C]) (Real.sqrt_nonneg w)

/-- **A differential cut off is small**, if the form is small like the square root of the width
times. -/
theorem IsTameSmall.cutOff {P : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin q]→L[ℝ] ℝ}
    (hP : IsTameSmall O H (fun w => √w * m w) P)
    {L D' : X × (ℝ × ℝ × ℝ) → (X × (ℝ × ℝ × ℝ)) [⋀^Fin (q + 1)]→L[ℝ] ℝ}
    (hL : IsTameSmall O H m L) {c : ℝ × ℝ × ℝ → ℝ} (hc : IsCutBounded c)
    (hm : ∀ w > (0 : ℝ), 0 ≤ m w)
    (hD' : ∀ C : ℝ, ∃ r > (0 : ℝ), ∀ v ∈ O, ∀ w ∈ Ioc 0 r, ∀ h ∈ windowHeights C w, h ∈ H →
      ∀ u : Fin (q + 1) → X × (ℝ × ℝ × ℝ), D' (v, h) u = ∑ i : Fin (q + 1),
        (-1 : ℤ) ^ (i : ℕ) • (fderiv ℝ c h (u i).2 * P (v, h) (i.removeNth u)) +
          c h * L (v, h) u) :
    IsTameSmall O H m D' := fun C ε hε => by
  obtain ⟨C', hC', hcb⟩ := hc C
  set K := C' * (|C| * (q + 1) + 1) + 1
  have hK : 0 < K := by positivity
  obtain ⟨r₁, hr₁, hb⟩ := hP C (ε / K) (by positivity)
  obtain ⟨r₂, hr₂, hb'⟩ := hL C (ε / K) (by positivity)
  obtain ⟨r₃, hr₃, he⟩ := hD' C
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), fun v hv w hw h hh hH u hu => ?_⟩
  obtain ⟨hw0, hwr⟩ := hw
  simp only [le_min_iff] at hwr
  obtain ⟨hcv, hcd⟩ := hcb w hw0 h hh
  rw [he v hv w ⟨hw0, hwr.2.2⟩ h hh hH u]
  have hterm : ∀ i : Fin (q + 1),
      |(-1 : ℤ) ^ (i : ℕ) • (fderiv ℝ c h (u i).2 * P (v, h) (i.removeNth u))| ≤
        C' * |C| * (ε / K * m w) := fun i => by
    rw [zsmul_eq_mul, abs_mul, Int.cast_pow, abs_pow, Int.cast_neg, Int.cast_one, abs_neg, abs_one,
      one_pow, one_mul, abs_mul]
    refine (mul_le_mul (hcd (u i).2) (hb v hv w ⟨hw0, hwr.1⟩ h hh hH (i.removeNth u)
      fun j => hu _) (abs_nonneg _) (by positivity)).trans ?_
    calc C' * (‖(u i).2‖ / w) * (ε / K * (√w * m w))
        ≤ C' * (|C| * √w / w) * (ε / K * (√w * m w)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC') (mul_nonneg
            (by positivity) (mul_nonneg (Real.sqrt_nonneg w) (hm w hw0)))
          exact div_le_div_of_nonneg_right ((hu i).2.trans
            (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg w))) hw0.le
      _ = C' * |C| * (ε / K * m w) * (√w * √w / w) := by ring
      _ = C' * |C| * (ε / K * m w) := by
          rw [Real.mul_self_sqrt hw0.le, div_self hw0.ne', mul_one]
  have hlast : |c h * L (v, h) u| ≤ C' * (ε / K * m w) := by
    rw [abs_mul]
    exact mul_le_mul hcv (hb' v hv w ⟨hw0, hwr.2.1⟩ h hh hH u hu) (abs_nonneg _) hC'
  refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => hterm i)) hlast).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : 0 ≤ ε / K * m w := mul_nonneg (by positivity) (hm w hw0)
  have h1 : K * (ε / K * m w) = ε * m w := by field_simp
  have h2 : K * (ε / K * m w) =
      C' * |C| * (q + 1) * (ε / K * m w) + C' * (ε / K * m w) + ε / K * m w := by ring
  push_cast
  linarith

end QuantisationTheory.BVBFV.SeamRegularisation

end
