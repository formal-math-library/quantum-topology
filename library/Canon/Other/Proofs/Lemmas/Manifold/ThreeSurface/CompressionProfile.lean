import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue

/-!
# The profile of a compression

A smooth even function of the height that is `-1` at height zero, increases strictly up to height
`3/4` and is `1` from there on. The surface on which the squared radius is the profile consists of
the cylinder of radius one at heights above `3/4` in absolute value and of two discs, the graphs
of a height function and of its negative.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Canon

/-- The squared radius of a compressed surface at a height. -/
def compressionProfile (t : ℝ) : ℝ :=
  1 - 2 * (expNegInvGlue (9 / 16 - t ^ 2) / expNegInvGlue (9 / 16))

namespace compressionProfile

/-- The profile is smooth. -/
theorem contDiff : ContDiff ℝ ∞ compressionProfile :=
  contDiff_const.sub (contDiff_const.mul
    ((expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))).div_const _))

/-- The profile is one at heights of modulus at least three quarters. -/
theorem eq_one {t : ℝ} (h : 3 / 4 ≤ |t|) : compressionProfile t = 1 := by
  have : 9 / 16 - t ^ 2 ≤ 0 := by nlinarith [sq_abs t, abs_nonneg t]
  simp [compressionProfile, expNegInvGlue.zero_of_nonpos this]

/-- The profile is below one at heights of modulus less than three quarters. -/
theorem lt_one {t : ℝ} (h : |t| < 3 / 4) : compressionProfile t < 1 := by
  have hs : 0 < 9 / 16 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have h0 : 0 < expNegInvGlue (9 / 16) := expNegInvGlue.pos_of_pos (by norm_num)
  have h1 := expNegInvGlue.pos_of_pos hs
  have : 0 < expNegInvGlue (9 / 16 - t ^ 2) / expNegInvGlue (9 / 16) := div_pos h1 h0
  unfold compressionProfile
  linarith

/-- The profile is at most one. -/
theorem le_one (t : ℝ) : compressionProfile t ≤ 1 := by
  rcases lt_or_ge |t| (3 / 4) with h | h
  · exact (lt_one h).le
  · exact (eq_one h).le

/-- The profile is minus one at height zero. -/
theorem apply_zero : compressionProfile 0 = -1 := by
  have h0 : expNegInvGlue (9 / 16) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  norm_num [compressionProfile, div_self h0]

/-- The profile is even. -/
theorem apply_neg (t : ℝ) : compressionProfile (-t) = compressionProfile t := by
  simp [compressionProfile]

/-- The profile depends only on the modulus of the height. -/
theorem apply_abs (t : ℝ) : compressionProfile |t| = compressionProfile t := by
  rcases abs_choice t with h | h <;> simp [h, apply_neg]

/-- The profile increases up to height three quarters. -/
theorem strictMonoOn : StrictMonoOn compressionProfile (Icc 0 (3 / 4)) := by
  intro a ha b hb hab
  rcases hb.2.eq_or_lt with rfl | hb'
  · rw [eq_one (t := 3 / 4) (by norm_num)]
    exact lt_one (by rwa [abs_of_nonneg ha.1])
  have hsb : 0 < 9 / 16 - b ^ 2 := by nlinarith [hb.1]
  have hlt : 9 / 16 - b ^ 2 < 9 / 16 - a ^ 2 := by nlinarith [ha.1]
  have hG : expNegInvGlue (9 / 16 - b ^ 2) < expNegInvGlue (9 / 16 - a ^ 2) := by
    rw [expNegInvGlue, if_neg (not_le.mpr hsb), expNegInvGlue, if_neg (not_le.mpr (hsb.trans hlt))]
    exact exp_lt_exp.mpr (neg_lt_neg ((inv_lt_inv₀ (hsb.trans hlt) hsb).mpr hlt))
  have h0 : 0 < expNegInvGlue (9 / 16) := expNegInvGlue.pos_of_pos (by norm_num)
  have := div_lt_div_of_pos_right hG h0
  unfold compressionProfile
  linarith

/-- The profile has non-zero derivative at the heights strictly between zero and three quarters in
modulus. -/
theorem deriv_ne_zero {t : ℝ} (h : |t| < 3 / 4) (ht : t ≠ 0) :
    deriv compressionProfile t ≠ 0 := by
  have hs : 0 < 9 / 16 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have he : compressionProfile =ᶠ[nhds t]
      fun s => 1 - 2 * (exp (-(9 / 16 - s ^ 2)⁻¹) / expNegInvGlue (9 / 16)) := by
    filter_upwards [(isOpen_Ioi.preimage
      (by fun_prop : Continuous fun s : ℝ => 9 / 16 - s ^ 2)).mem_nhds
      (show t ∈ (fun s : ℝ => 9 / 16 - s ^ 2) ⁻¹' Ioi 0 from hs)] with s hs'
    rw [compressionProfile, expNegInvGlue, if_neg (not_le.mpr hs')]
  have hd := (((((hasDerivAt_pow 2 t).const_sub (9 / 16)).fun_inv hs.ne').neg.exp.div_const
    (expNegInvGlue (9 / 16))).const_mul 2).const_sub 1
  rw [he.deriv_eq]
  refine hd.deriv ▸ ?_
  have h0 : expNegInvGlue (9 / 16) ≠ 0 := (expNegInvGlue.pos_of_pos (by norm_num)).ne'
  simp [ht, hs.ne', h0, exp_ne_zero]

/-- The profile takes every value of the unit interval at a height in `[0, 3/4]`. -/
theorem exists_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ t ∈ Icc (0 : ℝ) (3 / 4), compressionProfile t = s := by
  refine intermediate_value_Icc (by norm_num) contDiff.continuous.continuousOn ⟨?_, ?_⟩
  · rw [apply_zero]; linarith [hs.1]
  · rw [eq_one (t := 3 / 4) (by norm_num)]; exact hs.2

end compressionProfile

open Classical in
/-- The height in `(0, 3/4]` at which the profile has a given value in `[0, 1]`. -/
def compressionHeight (s : ℝ) : ℝ :=
  if hs : s ∈ Icc (0 : ℝ) 1 then (compressionProfile.exists_eq hs).choose else 3 / 4

namespace compressionHeight

/-- The height of a value lies in `[0, 3/4]` and has that value. -/
theorem spec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    compressionHeight s ∈ Icc (0 : ℝ) (3 / 4) ∧
      compressionProfile (compressionHeight s) = s := by
  rw [compressionHeight, dif_pos hs]
  exact (compressionProfile.exists_eq hs).choose_spec

/-- A height in `[0, 3/4]` with a given value is the height of that value. -/
theorem eq_of_apply {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) (3 / 4))
    (h : compressionProfile t = s) : compressionHeight s = t :=
  compressionProfile.strictMonoOn.injOn (spec hs).1 ht ((spec hs).2.trans h.symm)

/-- Heights of values in the unit interval are positive. -/
theorem pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < compressionHeight s := by
  refine (spec hs).1.1.lt_of_ne fun h => ?_
  have := (spec hs).2
  rw [← h, compressionProfile.apply_zero] at this
  linarith [hs.1]

/-- Values below one have heights below three quarters. -/
theorem lt_of_lt_one {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : s < 1) :
    compressionHeight s < 3 / 4 := by
  refine (spec hs).1.2.lt_of_ne fun he => ?_
  have := (spec hs).2
  rw [he, compressionProfile.eq_one (t := 3 / 4) (by norm_num)] at this
  linarith

/-- The height of one is three quarters. -/
theorem apply_one : compressionHeight 1 = 3 / 4 :=
  eq_of_apply (by simp) (by norm_num) (compressionProfile.eq_one (by norm_num))

/-- The height is continuous on the unit interval. -/
theorem continuousOn : ContinuousOn compressionHeight (Icc 0 1) := by
  set P : Set ℝ := Icc 0 (3 / 4) ∩ compressionProfile ⁻¹' Icc 0 1
  have : CompactSpace P := isCompact_iff_compactSpace.mp
    (isCompact_Icc.inter_right (isClosed_Icc.preimage compressionProfile.contDiff.continuous))
  let F : P → Icc (0 : ℝ) 1 := fun t => ⟨compressionProfile t, t.2.2⟩
  have hF : Function.Bijective F := by
    refine ⟨fun a b h => Subtype.ext (compressionProfile.strictMonoOn.injOn a.2.1 b.2.1
      (congrArg Subtype.val h)), fun s => ?_⟩
    refine ⟨⟨compressionHeight s, (spec s.2).1, ?_⟩, Subtype.ext (spec s.2).2⟩
    show compressionProfile (compressionHeight s) ∈ Icc (0 : ℝ) 1
    rw [(spec s.2).2]
    exact s.2
  let e : P ≃ₜ Icc (0 : ℝ) 1 :=
    ((compressionProfile.contDiff.continuous.comp continuous_subtype_val).subtype_mk
      _).homeoOfEquivCompactToT2 (f := Equiv.ofBijective F hF)
  rw [continuousOn_iff_continuous_domRestrict]
  refine (continuous_subtype_val.comp e.symm.continuous).congr fun s => ?_
  refine (eq_of_apply s.2 (e.symm s).2.1 ?_).symm
  exact congrArg Subtype.val (e.apply_symm_apply s)

end compressionHeight

/-- The compressed surface in the model consists of the outer cylinder and two discs. -/
theorem sq_norm_eq_compressionProfile_iff {E : Type*} [SeminormedAddCommGroup E] {x : E} {t : ℝ} :
    ‖x‖ ^ 2 = compressionProfile t ↔ (‖x‖ = 1 ∧ 3 / 4 ≤ |t|) ∨
      (‖x‖ ≤ 1 ∧ (t = compressionHeight (‖x‖ ^ 2) ∨ t = -compressionHeight (‖x‖ ^ 2))) := by
  constructor
  · intro h
    have hs : ‖x‖ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, h ▸ compressionProfile.le_one t⟩
    have hx : ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x, hs.2]
    rcases lt_or_ge |t| (3 / 4) with ht | ht
    · refine .inr ⟨hx, ?_⟩
      rw [compressionHeight.eq_of_apply hs ⟨abs_nonneg t, ht.le⟩
        (by rw [compressionProfile.apply_abs, h])]
      rcases abs_choice t with h' | h' <;> simp [h']
    · refine .inl ⟨?_, ht⟩
      rw [compressionProfile.eq_one ht] at h
      nlinarith [norm_nonneg x]
  · rintro (⟨hx, ht⟩ | ⟨hx, ht⟩)
    · simp [hx, compressionProfile.eq_one ht]
    · have hs : ‖x‖ ^ 2 ∈ Icc (0 : ℝ) 1 := ⟨sq_nonneg _, by nlinarith [norm_nonneg x]⟩
      rcases ht with rfl | rfl <;>
        simp [compressionProfile.apply_neg, (compressionHeight.spec hs).2]

end Canon

end
