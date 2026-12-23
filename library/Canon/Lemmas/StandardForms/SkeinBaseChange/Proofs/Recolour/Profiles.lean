/-
Bounded increasing profiles that are affine on an interval, and their inverses.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Profiles for boxes and tubes

The boxes and tubes of a system of tubes are cut out of charts by changes of the coordinates that
are affine where an expression has to be read exactly and stay within a small distance of the
interval that they have to cover.

## Main results

* `StandardForms.SkeinBaseChange.exists_boundedProfile`: such changes of a coordinate.
* `StandardForms.SkeinBaseChange.contDiffOn_invFun_of_deriv_pos`: their inverses are smooth.
-/

open Set Function
open scoped ContDiff Topology

noncomputable section

namespace StandardForms.SkeinBaseChange

open RibbonGraphB

/-- A profile that tends to `c` and to `c + d` at the two ends of the line. -/
private theorem exists_arctanProfile (c : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ ∀ t, f t ∈ Ioo c (c + d) := by
  refine ⟨fun t => c + d / 2 + d / Real.pi * Real.arctan t,
    contDiff_const.add (contDiff_const.mul Real.contDiff_arctan), fun t => ?_, fun t => ?_⟩
  · rw [(((Real.hasDerivAt_arctan t).const_mul (d / Real.pi)).const_add (c + d / 2)).deriv]
    positivity
  · have h1 : d / Real.pi * Real.arctan t < d / Real.pi * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two t) (by positivity)
    have h2 : d / Real.pi * -(Real.pi / 2) < d / Real.pi * Real.arctan t :=
      mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan t) (by positivity)
    have h3 : d / Real.pi * (Real.pi / 2) = d / 2 := by field_simp
    rw [mul_neg, h3] at h2
    rw [h3] at h1
    constructor <;> dsimp only <;> linarith

/-- **Bounded profiles.** An increasing affine map on an interval extends to an increasing
smooth map of the line with values within `δ` of the image of the interval. -/
theorem exists_boundedProfile {m k a b δ : ℝ} (hm : 0 < m) (hab : a ≤ b) (hδ : 0 < δ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ t ∈ Icc a b, f t = m * t + k) ∧
      ∀ t, f t ∈ Ioo (m * a + k - δ) (m * b + k + δ) := by
  set g : ℝ → ℝ := fun t => m * t + k with hg
  have hgs : ContDiff ℝ ∞ g := (contDiff_const.mul contDiff_id).add contDiff_const
  have hgd : ∀ t, 0 < deriv g t := fun t => by
    rw [show deriv g t = m * 1 from (((hasDerivAt_id t).const_mul m).add_const k).deriv, mul_one]
    exact hm
  obtain ⟨lo, hlo, hlo', hlom⟩ := exists_arctanProfile (g a - δ) hδ
  obtain ⟨hi, hhi, hhi', hhim⟩ := exists_arctanProfile (g b) hδ
  obtain ⟨h, hh, hh', hha, hhb⟩ := exists_smooth_increasing_glue hlo hgs hlo' hgd
    (a := a - 1) (b := a) (by linarith) (by linarith [(hlom (a - 1)).2])
  have hhg : ∀ t ∈ Icc a b, h t = g t := fun t ht => hhb t ht.1
  obtain ⟨f, hf, hf', hfb, hft⟩ := exists_smooth_increasing_glue hh hhi hh' hhi' (a := b)
    (b := b + 1) (by linarith) (by rw [hhg b ⟨hab, le_rfl⟩]; exact (hhim _).1)
  refine ⟨f, hf, hf', fun t ht => (hfb t ht.2).trans (hhg t ht), fun t => ?_⟩
  have hmono := (strictMono_of_deriv_pos hf').monotone
  constructor
  · rcases le_or_gt t (a - 1) with h1 | h1
    · rw [hfb t (by linarith), hha t h1]; exact (hlom t).1
    · refine lt_of_lt_of_le ?_ (hmono h1.le)
      rw [hfb _ (by linarith), hha _ le_rfl]; exact (hlom _).1
  · rcases le_or_gt (b + 1) t with h1 | h1
    · rw [hft t h1]; exact (hhim t).2
    · refine lt_of_le_of_lt (hmono h1.le) ?_
      rw [hft _ le_rfl]; exact (hhim _).2

/-- The inverse of a smooth map of the line with positive derivative is smooth on its range, an
open set. -/
theorem contDiffOn_invFun_of_deriv_pos {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ t, 0 < deriv f t) :
    IsOpen (range f) ∧ ContDiffOn ℝ ∞ (invFun f) (range f) := by
  have hinj := (strictMono_of_deriv_pos hf').injective
  have hd : ∀ t, Bijective (fderiv ℝ f t) := fun t => by
    refine ⟨fun v w h => ?_, fun w => ⟨w / deriv f t, ?_⟩⟩
    · rw [fderiv_eq_smul_deriv, fderiv_eq_smul_deriv, smul_eq_mul, smul_eq_mul] at h
      exact mul_right_cancel₀ (hf' t).ne' h
    · rw [fderiv_eq_smul_deriv, smul_eq_mul, div_mul_cancel₀ _ (hf' t).ne']
  obtain ⟨h1, h2⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv isOpen_univ hf.contDiffOn
    hinj.injOn fun t _ => hd t
  rw [image_univ] at h1 h2
  refine ⟨h1, h2.congr ?_⟩
  rintro _ ⟨t, rfl⟩
  rw [leftInverse_invFun hinj t]
  exact (hinj.injOn.leftInvOn_invFunOn (mem_univ t)).symm

end StandardForms.SkeinBaseChange

end
