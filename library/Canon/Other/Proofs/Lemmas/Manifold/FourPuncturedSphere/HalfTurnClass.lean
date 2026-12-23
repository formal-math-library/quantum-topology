import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.HalfTurn

/-!
# The twists are squares of half turns

The half turn about two neighbours among the three points is a marked diffeomorphism of the plane.
Its square is a full turn of the disc with the small discs turned back, so it is isotopic, with
the three points fixed, to the rotation that represents the twist about the two points.

## Main definitions

* `Canon.FourPuncturedSphere.halfTurn`: the half turn as a marked diffeomorphism.

## Main results

* `Canon.FourPuncturedSphere.twistHom_eq_halfTurn_sq`: a twist is the square of a half turn.
-/

noncomputable section

open Set Complex Function
open scoped Manifold ContDiff

namespace Canon.FourPuncturedSphere

variable {c : ℝ} {z : ℂ} (o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ)

/-- Each motion is a diffeomorphism of the plane. -/
theorem turnPath_mem_diffeomorphismGroup (c t : ℝ) :
    turnPath c t ∈ diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ :=
  ⟨((contDiff_turnPath c).comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    ((contDiff_turnPath_symm c).comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩

/-- Each motion is smoothly isotopic to the identity. -/
theorem turnPath_isotopic (c t : ℝ) :
    IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) (∅ : Set ℂ) (turnPath c t) := by
  refine ⟨fun p => turnPath c (p.1 * t) p.2, fun p => (turnPath c (p.1 * t)).symm p.2, ?_, ?_,
    fun s x => Homeomorph.symm_apply_apply _ _, fun s x => Homeomorph.apply_symm_apply _ _,
    fun s p hp => hp.elim, fun x => by simp [turnPath_zero], fun x => by simp⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact (contDiff_turnPath c).comp (f := fun p : ℝ × ℂ => (p.1 * t, p.2))
      ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact (contDiff_turnPath_symm c).comp (f := fun p : ℝ × ℂ => (p.1 * t, p.2))
      ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)

/-- The half turn about two neighbours among the three points. -/
def halfTurn (hc : IsTurnCentre c) : markedDiffeomorphismGroup o (points : Set ℂ) :=
  ⟨turnPath c (1 / 2), turnPath_mem_diffeomorphismGroup c _,
    (turnPath_isotopic c _).isOrientationPreserving o, by
      refine subset_antisymm (image_subset_iff.2 fun p hp => turnPath_half_mem_points hc hp)
        fun p hp => ⟨(turnPath c (1 / 2)).symm p, ?_, Homeomorph.apply_symm_apply _ _⟩
      refine Finset.mem_coe.2 ?_
      by_contra h
      exact turnPath_half_notMem_points hc h (by rw [Homeomorph.apply_symm_apply]; exact hp)⟩

/-- The map underlying the half turn. -/
@[simp] theorem coe_halfTurn (hc : IsTurnCentre c) :
    (halfTurn o hc : ℂ ≃ₜ ℂ) = turnPath c (1 / 2) := rfl

/-- Two half turns make a full turn. -/
theorem turnPath_half_half (c : ℝ) (z : ℂ) :
    turnPath c (1 / 2) (turnPath c (1 / 2) z) = turnPath c 1 z := by
  have h1 : circlePoint 1 = 1 := by simp [circlePoint, Complex.exp_two_pi_mul_I]
  have hph : ∀ w : ℂ, phase spinProfile (-(1 / 2)) w * phase spinProfile (-(1 / 2)) w =
      phase spinProfile (-1) w := fun w => by
    rw [phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  by_cases hA : ∃ side, ‖z - pairPoint c side‖ < 1 / 4
  · obtain ⟨side, h⟩ := hA
    rw [turnPath_of_lt side h, turnPath_of_lt side h, circlePoint_half, h1,
      pairPoint_half c side rfl]
    set v := (z - pairPoint c side) * phase spinProfile (-(1 / 2)) (z - pairPoint c side) * -1
    have hv : ‖v‖ = ‖z - pairPoint c side‖ := by
      simp only [v, norm_mul, phase, Complex.norm_exp_ofReal_mul_I, norm_neg, norm_one, mul_one]
    rw [turnPath_of_lt (!side) (by rwa [add_sub_cancel_left, hv]), circlePoint_half,
      pairPoint_half c (!side) rfl, Bool.not_not, add_sub_cancel_left]
    have e : phase spinProfile (-(1 / 2)) v =
        phase spinProfile (-(1 / 2)) (z - pairPoint c side) := by
      rw [phase, phase, Complex.normSq_eq_norm_sq v, hv, ← Complex.normSq_eq_norm_sq]
    rw [e]
    simp only [v]
    linear_combination (z - pairPoint c side) * hph (z - pairPoint c side)
  push Not at hA
  rw [turnPath_apply c 1, spins_of_forall_le hA, turnPath_apply c (1 / 2) z, spins_of_forall_le hA]
  set y := rotation (c : ℂ) discProfile contDiff_discProfile (1 / 2) z with hy
  have hfar : ∀ side, 1 / 4 ≤ ‖y - pairPoint c side‖ := fun side => by
    by_contra hlt
    have hyc : ‖z - c‖ ≤ 4 / 5 := by
      rw [← norm_rotation_sub contDiff_discProfile (1 / 2) z, ← hy]
      linarith [norm_sub_le_norm_sub_add_norm_sub y (pairPoint c side) c,
        (norm_pairPoint_sub c side).2]
    rw [hy, rotation_disc_of_le _ hyc, circlePoint_half,
      show (c : ℂ) + (z - c) * -1 - pairPoint c side = -(z - pairPoint c (!side)) by
        rw [← pairPoint_half c side rfl]; ring, norm_neg] at hlt
    exact hlt (hA _)
  rw [turnPath_apply, spins_of_forall_le hfar, hy]
  show (c : ℂ) + ((c : ℂ) + (z - c) * phase discProfile (1 / 2) (z - c) - c) *
      phase discProfile (1 / 2) ((c : ℂ) + (z - c) * phase discProfile (1 / 2) (z - c) - c) =
    (c : ℂ) + (z - c) * phase discProfile 1 (z - c)
  rw [add_sub_cancel_left, phase_mul_phase, mul_assoc, phase, phase, ← Complex.exp_add]
  congr 3
  push_cast
  ring

/-- The profile of the rotations between the twist representative and the turn of the disc. -/
def slideProfile (s u : ℝ) : ℝ := nearProfile ((1 + 2 * s) * u)

/-- The profiles are smooth. -/
theorem contDiff_slideProfile (s : ℝ) : ContDiff ℝ ∞ (slideProfile s) :=
  contDiff_nearProfile.comp (contDiff_const.mul contDiff_id)

/-- The rotations with centre sliding from `a` to halfway to `0`. -/
def slide (a : ℝ) (s : ℝ) : ℂ ≃ₜ ℂ :=
  rotation ((a * (1 - s / 2) : ℝ) : ℂ) (slideProfile s) (contDiff_slideProfile s) 1

/-- The sliding rotations in time and space, and their inverses, are smooth. -/
theorem contDiff_slide (a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => slide a p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => (slide a p.1).symm p.2) := by
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℂ => ((a * (1 - p.1 / 2) : ℝ) : ℂ) :=
    ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_const.sub (contDiff_fst.div_const 2)))
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      slideProfile p.1 (Complex.normSq (p.2 - ((a * (1 - p.1 / 2) : ℝ) : ℂ))) := by
    simp only [Complex.normSq_eq_norm_sq, slideProfile]
    exact contDiff_nearProfile.comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).mul
      ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub hc)))
  have hrot : ∀ t : ℝ, ContDiff ℝ ∞ fun p : ℝ × ℂ =>
      ((a * (1 - p.1 / 2) : ℝ) : ℂ) + (p.2 - ((a * (1 - p.1 / 2) : ℝ) : ℂ)) *
        phase (slideProfile p.1) t (p.2 - ((a * (1 - p.1 / 2) : ℝ) : ℂ)) := fun t =>
    hc.add ((contDiff_snd.sub hc).mul (Complex.contDiff_exp.comp
      ((ofRealCLM.contDiff.comp (contDiff_const.mul hn)).mul contDiff_const)))
  exact ⟨hrot 1, hrot (-1)⟩

/-- The sliding rotations fix the three points. -/
theorem slide_apply_point {a : ℝ} (ha : a = -1 ∨ a = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hz : z ∈ points) : slide a s z = z := by
  have hn : ∀ x : ℝ, Complex.normSq ((x : ℂ) - ((a * (1 - s / 2) : ℝ) : ℂ)) =
      (x - a * (1 - s / 2)) ^ 2 := fun x => by
    rw [← ofReal_sub, Complex.normSq_ofReal, sq]
  have hin : ∀ x : ℝ, (1 + 2 * s) * (x - a * (1 - s / 2)) ^ 2 ≤ 2 →
      slide a s (x : ℂ) = x := fun x hx => rotation_one_apply _ (by
    rw [hn]; exact Real.smoothTransition.one_of_one_le (by linarith))
  have hout : ∀ x : ℝ, 3 ≤ (1 + 2 * s) * (x - a * (1 - s / 2)) ^ 2 →
      slide a s (x : ℂ) = x := fun x hx => rotation_apply_eq_self _ (.inr (by
    rw [hn]; exact Real.smoothTransition.zero_of_nonpos (by linarith)))
  obtain ⟨hs0, hs1⟩ := hs
  simp only [points, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases ha with rfl | rfl <;> rcases hz with rfl | rfl | rfl
  · simpa using hin (-1) (by nlinarith)
  · simpa using hin 0 (by nlinarith [mul_nonneg (mul_nonneg hs0 hs0) (show (0 : ℝ) ≤ 7 / 4 - s / 2 by linarith)])
  · simpa using hout 1 (by nlinarith [mul_nonneg hs0 (show (0 : ℝ) ≤ 6 - 15 / 4 * s by linarith), pow_nonneg hs0 3])
  · simpa using hout (-1) (by nlinarith [mul_nonneg hs0 (show (0 : ℝ) ≤ 6 - 15 / 4 * s by linarith), pow_nonneg hs0 3])
  · simpa using hin 0 (by nlinarith [mul_nonneg (mul_nonneg hs0 hs0) (show (0 : ℝ) ≤ 7 / 4 - s / 2 by linarith)])
  · simpa using hin 1 (by nlinarith)

/-- A smooth family of diffeomorphisms that moves no point of a set joins the class of its start
to that of its end. -/
theorem isotopic_of_family {K : ℝ → ℂ ≃ₜ ℂ}
    (hK : ContDiff ℝ ∞ fun p : ℝ × ℂ => K p.1 p.2)
    (hK' : ContDiff ℝ ∞ fun p : ℝ × ℂ => (K p.1).symm p.2) {P : Set ℂ}
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ P, K s p = p) :
    IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) P ((K 0).symm ∘ K 1) := by
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℂ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine ⟨fun p => (K 0).symm (K (Real.smoothTransition p.1) p.2),
    fun p => (K (Real.smoothTransition p.1)).symm (K 0 p.2), ?_, ?_, fun t x => by simp,
    fun t x => by simp, fun t p hp => ?_, fun x => by simp, fun x => by simp⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact (hK'.comp (contDiff_const.prodMk contDiff_id)).comp
      (hK.comp (hσs.prodMk contDiff_snd))
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact hK'.comp (hσs.prodMk ((hK.comp (contDiff_const.prodMk contDiff_id)).comp contDiff_snd))
  · show (K 0).symm (K (Real.smoothTransition t) p) = p
    rw [hP _ (hσ t) p hp, Homeomorph.symm_apply_eq, hP 0 ⟨le_rfl, zero_le_one⟩ p hp]

/-- The small turns fix the three points. -/
theorem spins_apply_point (hc : IsTurnCentre c) (hz : z ∈ points) (t : ℝ) : spins c t z = z := by
  rcases pairPoint_or_far hc hz with ⟨side, rfl⟩ | hfar
  · rw [spins_of_lt side (by simp)]
    exact rotation_apply_eq_self _ (.inl rfl)
  · exact spins_of_forall_le (fun side => by
      linarith [(norm_pairPoint_sub c side).2,
        norm_sub_le_norm_sub_add_norm_sub z (pairPoint c side) c]) t

/-- The turn of the disc fixes the three points. -/
theorem rotation_disc_apply_point (hc : IsTurnCentre c) (hz : z ∈ points) :
    rotation (c : ℂ) discProfile contDiff_discProfile 1 z = z := by
  rcases pairPoint_or_far hc hz with ⟨side, rfl⟩ | hfar
  · exact rotation_one_apply _ (discProfile_of_le (by
      rw [Complex.normSq_eq_norm_sq, (norm_pairPoint_sub c side).2]; norm_num))
  · exact rotation_apply_eq_self _ (.inr (discProfile_of_ge (by
      rw [Complex.normSq_eq_norm_sq, hfar]; norm_num)))

/-- The turn of the disc is isotopic to the full motion with the three points fixed. -/
theorem rotation_disc_isotopic_turnPath (hc : IsTurnCentre c) :
    IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) (points : Set ℂ)
      ((rotation (c : ℂ) discProfile contDiff_discProfile 1).symm ∘ turnPath c 1) := by
  let K : ℝ → ℂ ≃ₜ ℂ := fun s =>
    (spins c s).trans (rotation (c : ℂ) discProfile contDiff_discProfile 1)
  have hneg : ContDiff ℝ ∞ fun p : ℝ × ℂ => -p.1 := contDiff_fst.neg
  have hneg' : ContDiff ℝ ∞ fun p : ℝ × ℂ => (-p.1, p.2) := hneg.prodMk contDiff_snd
  have hR := contDiff_rotation (c := (c : ℂ)) contDiff_discProfile
  have hR' := contDiff_rotation_symm (c := (c : ℂ)) contDiff_discProfile
  have hS := fun side => contDiff_rotation (c := pairPoint c side) contDiff_spinProfile
  have hS' := fun side => contDiff_rotation_symm (c := pairPoint c side) contDiff_spinProfile
  have h₂ := (hS false).comp (hneg.prodMk ((hS true).comp hneg'))
  have h₃ : ContDiff ℝ ∞ fun p : ℝ × ℂ => K p.1 p.2 := by
    simpa only [comp_def, spins_apply, K, Homeomorph.trans_apply] using
      hR.comp (contDiff_const.prodMk h₂)
  have g₂ := (hS' false).comp (hneg.prodMk (hR'.comp
    ((contDiff_const (c := (1 : ℝ))).prodMk contDiff_snd)))
  have g₃ : ContDiff ℝ ∞ fun p : ℝ × ℂ => (K p.1).symm p.2 := by
    simpa only [comp_def, spins, K, Homeomorph.symm_trans_apply] using
      (hS' true).comp (hneg.prodMk g₂)
  have h := isotopic_of_family (K := K) h₃ g₃ (P := (points : Set ℂ)) fun s _ p hp => by
    show rotation (c : ℂ) discProfile contDiff_discProfile 1 (spins c s p) = p
    rw [spins_apply_point hc hp, rotation_disc_apply_point hc hp]
  have hK1 : K 1 = turnPath c 1 := rfl
  have hK : K 0 = rotation (c : ℂ) discProfile contDiff_discProfile 1 := Homeomorph.ext fun y => by
    show rotation (c : ℂ) discProfile contDiff_discProfile 1 (spins c 0 y) = _
    congr 1
    simp [spins_apply, rotation, phase]
  rwa [hK, hK1] at h

/-- The centre of the turn that squares to the twist with the given letter. -/
def twistCentre (b : Bool) : ℝ := cond b (1 / 2) (-(1 / 2))

/-- The centres of the two twists are centres of half turns. -/
theorem isTurnCentre_twistCentre (b : Bool) : IsTurnCentre (twistCentre b) := by
  cases b
  exacts [.inl rfl, .inr rfl]

/-- **A twist is the square of a half turn.** -/
theorem twistHom_eq_halfTurn_sq (b : Bool) :
    twistHom o (.of b) =
      MappingClassGroup.mk o _ (halfTurn o (isTurnCentre_twistCentre b)) ^ 2 := by
  have hmk : ∃ f : markedDiffeomorphismGroup o (points : Set ℂ),
      (f : ℂ ≃ₜ ℂ) = rotation ((cond b (1 : ℝ) (-1) : ℝ) : ℂ) nearProfile contDiff_nearProfile 1 ∧
      MappingClassGroup.mk o _ f = twistHom o (.of b) := by
    rw [twistHom, FreeGroup.lift_apply_of]
    cases b
    · simpa using exists_mk_eq_leftTwist o
    · simpa using exists_mk_eq_rightTwist o
  obtain ⟨f, hf, hfmk⟩ := hmk
  rw [← hfmk, ← map_pow, MappingClassGroup.mk_eq_mk_iff, sq, Subgroup.coe_mul, coe_halfTurn]
  have hc := isTurnCentre_twistCentre b
  have h0 : slide (cond b 1 (-1)) 0 = (f : ℂ ≃ₜ ℂ) := Homeomorph.ext fun x => by
    rw [hf]
    simp [slide, rotation, phase, slideProfile]
  have hm : slide (cond b 1 (-1)) 1 =
      rotation (twistCentre b : ℂ) discProfile contDiff_discProfile 1 := Homeomorph.ext fun x => by
    cases b <;>
      simp [slide, rotation, phase, slideProfile, discProfile, twistCentre] <;> norm_num
  have h1 := isotopic_of_family (K := slide (cond b 1 (-1))) (contDiff_slide _).1
    (contDiff_slide _).2 (P := (points : Set ℂ)) fun s hs p hp =>
      slide_apply_point (by cases b <;> simp) hs hp
  rw [h0, hm] at h1
  have h := h1.comp (rotation_disc_isotopic_turnPath hc)
  have e : ((f : ℂ ≃ₜ ℂ).symm ∘ rotation (twistCentre b : ℂ) discProfile contDiff_discProfile 1) ∘
      ((rotation (twistCentre b : ℂ) discProfile contDiff_discProfile 1).symm ∘
        turnPath (twistCentre b) 1) =
      (f : ℂ ≃ₜ ℂ).symm ∘ ⇑(turnPath (twistCentre b) (1 / 2) * turnPath (twistCentre b) (1 / 2)) :=
    funext fun x => by
      simp only [comp_apply, Homeomorph.apply_symm_apply]
      exact congrArg _ (turnPath_half_half _ x).symm
  rw [e] at h
  exact h

end Canon.FourPuncturedSphere

end
