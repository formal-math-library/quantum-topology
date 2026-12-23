import Canon.Other.Proofs.Lemmas.Manifold.FourPuncturedSphere.Generation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TwistMonodromy.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Rotations as representatives of the twist classes

A rotation whose angle depends on the distance from its centre, one full turn where a profile is
one, represents each of the two twists of the plane with three points, and a further one their
product after a change of coordinates. So a parabolic word has a representative that fixes a
circle around two of the points pointwise.

## Main results

* `Canon.FourPuncturedSphere.exists_fixed_circle`: the fixed circle of a parabolic word.
-/

noncomputable section

open Set Complex
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.FourPuncturedSphere

/-- The phase of a rotation by `t` turns times the profile `β` of the squared distance. -/
def phase (β : ℝ → ℝ) (t : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (((2 * Real.pi * t * β (Complex.normSq w) : ℝ) : ℂ) * I)

/-- A phase has squared absolute value one. -/
theorem normSq_phase (β : ℝ → ℝ) (t : ℝ) (w : ℂ) : Complex.normSq (phase β t w) = 1 := by
  rw [Complex.normSq_eq_norm_sq, phase, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- The phase of opposite time cancels. -/
theorem phase_neg_mul (β : ℝ → ℝ) (t : ℝ) (w : ℂ) : phase β (-t) w * phase β t w = 1 := by
  rw [phase, phase, ← Complex.exp_add, ← Complex.exp_zero]
  congr 1
  push_cast
  ring

/-- The phase at a point times a phase is unchanged. -/
theorem phase_mul_phase (β : ℝ → ℝ) (s t : ℝ) (w : ℂ) :
    phase β s (w * phase β t w) = phase β s w := by
  rw [phase, Complex.normSq_mul, normSq_phase, mul_one]
  rfl

/-- The phase is smooth in time and space together. -/
theorem contDiff_phase {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => phase β p.1 p.2 := by
  have hn : ContDiff ℝ ∞ fun p : ℝ × ℂ => β (Complex.normSq p.2) := by
    simp only [Complex.normSq_eq_norm_sq]
    exact hβ.comp ((contDiff_norm_sq ℝ).comp contDiff_snd)
  exact Complex.contDiff_exp.comp ((ofRealCLM.contDiff.comp
    ((contDiff_const.mul contDiff_fst).mul hn)).mul contDiff_const)

/-- The rotation about `c` by `t` turns times the profile `β`. -/
def rotation (c : ℂ) (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β) (t : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := c + (z - c) * phase β t (z - c)
  invFun z := c + (z - c) * phase β (-t) (z - c)
  left_inv z := by
    simp only [add_sub_cancel_left, phase_mul_phase, mul_assoc, mul_comm (phase β t (z - c)),
      phase_neg_mul, mul_one, add_sub_cancel]
  right_inv z := by
    simp only [add_sub_cancel_left, phase_mul_phase, mul_assoc, phase_neg_mul, mul_one,
      add_sub_cancel]
  continuous_toFun := continuous_const.add ((continuous_id.sub continuous_const).mul
    ((contDiff_phase hβ).continuous.comp
      (continuous_const.prodMk (continuous_id.sub continuous_const))))
  continuous_invFun := continuous_const.add ((continuous_id.sub continuous_const).mul
    ((contDiff_phase hβ).continuous.comp
      (continuous_const.prodMk (continuous_id.sub continuous_const))))

variable {c : ℂ} {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)

/-- A rotation fixes the points where the profile vanishes. -/
theorem rotation_apply_eq_self {t : ℝ} {z : ℂ} (h : z = c ∨ β (Complex.normSq (z - c)) = 0) :
    rotation c β hβ t z = z := by
  show c + (z - c) * phase β t (z - c) = z
  rcases h with rfl | h <;> simp [phase, *]

/-- A full rotation fixes the points where the profile is one. -/
theorem rotation_one_apply {z : ℂ} (h : β (Complex.normSq (z - c)) = 1) :
    rotation c β hβ 1 z = z := by
  show c + (z - c) * phase β 1 (z - c) = z
  rw [phase, h, mul_one, mul_one]
  push_cast
  rw [Complex.exp_two_pi_mul_I]
  simp

/-- The rotations are smooth in time and space together. -/
theorem contDiff_rotation : ContDiff ℝ ∞ fun p : ℝ × ℂ => rotation c β hβ p.1 p.2 :=
  contDiff_const.add ((contDiff_snd.sub contDiff_const).mul
    ((contDiff_phase hβ).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))))

/-- The inverse rotations are smooth in time and space together. -/
theorem contDiff_rotation_symm :
    ContDiff ℝ ∞ fun p : ℝ × ℂ => (rotation c β hβ p.1).symm p.2 :=
  contDiff_const.add ((contDiff_snd.sub contDiff_const).mul
    ((contDiff_phase hβ).comp (contDiff_fst.neg.prodMk (contDiff_snd.sub contDiff_const))))

/-- A rotation whose profile vanishes at the points at rest is isotopic to the identity with
these fixed. -/
theorem rotation_mem (hrest : ∀ p ∈ restPoints, p = c ∨ β (Complex.normSq (p - c)) = 0) (t : ℝ) :
    IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (rotation c β hβ t) := by
  refine ⟨fun p => rotation c β hβ (p.1 * t) p.2, fun p => (rotation c β hβ (p.1 * t)).symm p.2,
    ?_, ?_, fun s x => Homeomorph.symm_apply_apply _ _, fun s x => Homeomorph.apply_symm_apply _ _,
    fun s p hp => rotation_apply_eq_self hβ (hrest p hp), fun x => ?_, fun x => by simp⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact (contDiff_rotation (c := c) hβ).comp (f := fun p : ℝ × ℂ => (p.1 * t, p.2))
      ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
    exact (contDiff_rotation_symm (c := c) hβ).comp (f := fun p : ℝ × ℂ => (p.1 * t, p.2))
      ((contDiff_fst.mul contDiff_const).prodMk contDiff_snd)
  · show c + (x - c) * phase β (0 * t) (x - c) = x
    simp [phase]

/-- The profile of the two twists: one up to squared radius `2`, zero from `3` on. -/
def nearProfile (u : ℝ) : ℝ := Real.smoothTransition (3 - u)

/-- The profile of the twist about the far point: zero up to squared radius `2`, one from `3`
on. -/
def farProfile (u : ℝ) : ℝ := Real.smoothTransition (u - 2)

/-- The near profile is smooth. -/
theorem contDiff_nearProfile : ContDiff ℝ ∞ nearProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- The far profile is smooth. -/
theorem contDiff_farProfile : ContDiff ℝ ∞ farProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

variable (o : ManifoldOrientation 𝓘(ℝ, ℂ) ℂ)

/-- Transition classes at equal points are equal. -/
theorem transition_congr (σ σ' : Bool) {a b : ℂ} (e : a = b) (ha : a.re ^ 2 ≠ 1)
    (hb : b.re ^ 2 ≠ 1) : transition o σ σ' a ha = transition o σ σ' b hb := by
  subst e; rfl

/-- A family whose track of `0` changes part once, at time one half: its final class is the
transition there times its initial class. -/
theorem correctClass_eq_of_two_steps {F : ℝ → ℂ ≃ₜ ℂ}
    (hF : ∀ t, IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (F t))
    (hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2)
    (hs' : ContDiff ℝ ∞ fun p : ℝ × ℂ => (F p.1).symm p.2) {σ σ' : Bool}
    (h₁ : ∀ t ∈ Icc (0 : ℝ) (1 / 2), F t 0 ∈ domain σ)
    (h₂ : ∀ t ∈ Icc (1 / 2 : ℝ) 1, F t 0 ∈ domain σ') (hre : (F (1 / 2) 0).re ^ 2 ≠ 1) :
    correctClass o σ' (F 1) (hF 1) (h₂ 1 ⟨by norm_num, le_rfl⟩) =
      transition o σ' σ (F (1 / 2) 0) hre *
        correctClass o σ (F 0) (hF 0) (h₁ 0 ⟨le_rfl, by norm_num⟩) := by
  rw [← correctClass_eq_of_track o hF hs hs' (σ := σ') (a := 1 / 2) (b := 1)
      (fun t ht => h₂ t (by rwa [uIcc_of_le (by norm_num)] at ht)),
    correctClass_eq_transition_mul o (hF (1 / 2)) _ (h₁ _ ⟨by norm_num, le_rfl⟩) hre,
    correctClass_eq_of_track o hF hs hs' (σ := σ) (a := 0) (b := 1 / 2)
      (fun t ht => h₁ t (by rwa [uIcc_of_le (by norm_num)] at ht))]

/-- The point at angle `2πt` on a circle about the origin. -/
def circlePoint (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * I)

/-- The value at one half. -/
theorem circlePoint_half : circlePoint (1 / 2) = -1 := by
  rw [circlePoint, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Complex.exp_pi_mul_I]

/-- A circle point off the real axis lies above it in the first half turn. -/
theorem circlePoint_cases_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    0 < (circlePoint t).im ∨ circlePoint t = 1 ∨ circlePoint t = -1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | h0
  · simp [circlePoint]
  rcases eq_or_lt_of_le ht.2 with rfl | h1
  · exact Or.inr (Or.inr circlePoint_half)
  · left
    rw [circlePoint, Complex.exp_ofReal_mul_I_im]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- A circle point off the real axis lies below it in the second half turn. -/
theorem circlePoint_cases_lower {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    (circlePoint t).im < 0 ∨ circlePoint t = 1 ∨ circlePoint t = -1 := by
  have h := circlePoint_cases_upper (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have e : circlePoint (1 - t) = conj (circlePoint t) := by
    rw [circlePoint, circlePoint, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    rw [show 2 * (Real.pi : ℂ) * (1 - t) * I = 2 * Real.pi * I + 2 * Real.pi * t * (-I) by ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  rw [e, Complex.conj_im] at h
  rcases h with h | h | h
  · left; linarith
  · right; left; simpa using congrArg conj h
  · right; right; simpa using congrArg conj h

/-- The rotation fixing the points at rest about one of them by one turn has a transition
class. -/
theorem mk_nearRotation_eq {c : ℂ} (hc : c ∈ restPoints) {σ : Bool}
    (hσ : sign σ * c.re = -1) :
    ∃ f : markedDiffeomorphismGroup o (points : Set ℂ),
      (f : ℂ ≃ₜ ℂ) = rotation c nearProfile contDiff_nearProfile 1 ∧
      MappingClassGroup.mk o _ f = transition o (!σ) σ (2 * c)
        (by rcases hc with rfl | rfl <;> norm_num) := by
  have hrest : ∀ p ∈ restPoints, p = c ∨ nearProfile (Complex.normSq (p - c)) = 0 := by
    rcases hc with rfl | rfl <;> rintro p (rfl | rfl) <;>
      first
      | exact Or.inl rfl
      | exact Or.inr (Real.smoothTransition.zero_of_nonpos
          (by norm_num [Complex.normSq_apply]))
  have hmem := rotation_mem contDiff_nearProfile hrest
  have hc1 : Complex.normSq (0 - c) = 1 := by
    rcases hc with rfl | rfl <;> simp
  have hone : nearProfile 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
  have htrack : ∀ t, rotation c nearProfile contDiff_nearProfile t 0 = c - c * circlePoint t :=
    fun t => by
      show c + (0 - c) * phase nearProfile t (0 - c) = _
      rw [phase, hc1, hone, mul_one, circlePoint]
      ring
  have h0 : rotation c nearProfile contDiff_nearProfile 1 0 = 0 := by
    rw [htrack]; simp [circlePoint]
  have hre : c = -1 ∨ c = 1 := hc
  refine ⟨toMarked o _ (hmem 1) h0, rfl, ?_⟩
  have key := correctClass_eq_of_two_steps o hmem (contDiff_rotation contDiff_nearProfile)
    (contDiff_rotation_symm contDiff_nearProfile) (σ := σ) (σ' := !σ) (fun t ht => ?_)
    (fun t ht => ?_) (by
      rw [htrack, circlePoint_half]
      rcases hre with rfl | rfl <;> norm_num)
  · have e1 : ∀ t, ∀ h : rotation c nearProfile contDiff_nearProfile t 0 ∈ domain σ, t = 0 →
        correctClass o σ _ (hmem t) h = 1 := by
      rintro t h rfl
      rw [correctClass, ← map_one (MappingClassGroup.mk o (points : Set ℂ))]
      refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
      simp [correct, sectionMap_self_zero, rotation, phase]
    rw [e1 0 _ rfl, mul_one, transition_congr o (!σ) σ (b := 2 * c)
      (by rw [htrack, circlePoint_half]; ring) _
      (by rcases hc with rfl | rfl <;> norm_num)] at key
    rw [← key, correctClass]
    refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
    simp [correct, h0, sectionMap_self_zero]
  · rcases circlePoint_cases_upper ht with h | h | h
    · refine Or.inl ?_
      rw [htrack]
      rcases hre with rfl | rfl <;> simp at hσ ⊢ <;> nlinarith
    · rw [htrack, h]; exact Or.inr (by norm_num)
    · rw [htrack, h]
      rcases hre with rfl | rfl <;> exact Or.inr (by norm_num)
  · rcases circlePoint_cases_lower ht with h | h | h
    · refine Or.inl ?_
      rw [htrack]
      rcases hre with rfl | rfl <;> cases σ <;> simp [sign] at hσ ⊢ <;> linarith
    · rw [htrack, h]; exact Or.inr (by norm_num)
    · rw [htrack, h]
      rcases hre with rfl | rfl <;> exact Or.inr (by norm_num)

/-- The left twist is the class of the rotation about `-1`. -/
theorem exists_mk_eq_leftTwist : ∃ f : markedDiffeomorphismGroup o (points : Set ℂ),
    (f : ℂ ≃ₜ ℂ) = rotation (-1) nearProfile contDiff_nearProfile 1 ∧
    MappingClassGroup.mk o _ f = leftTwist o := by
  obtain ⟨f, hf, h⟩ := mk_nearRotation_eq o (c := -1) (Or.inl rfl) (σ := true) (by simp [sign])
  refine ⟨f, hf, h.trans ?_⟩
  rw [leftTwist]
  congr 1
  norm_num

/-- The right twist is the class of the rotation about `1`. -/
theorem exists_mk_eq_rightTwist : ∃ f : markedDiffeomorphismGroup o (points : Set ℂ),
    (f : ℂ ≃ₜ ℂ) = rotation 1 nearProfile contDiff_nearProfile 1 ∧
    MappingClassGroup.mk o _ f = rightTwist o := by
  obtain ⟨f, hf, h⟩ := mk_nearRotation_eq o (c := 1) (Or.inr rfl) (σ := false) (by simp [sign])
  refine ⟨f, hf, h.trans ?_⟩
  rw [rightTwist]
  congr 1
  norm_num

/-- The rotation fixing the middle, seen from the point `3`, represents the product of the
twists, right after left. -/
theorem exists_mk_eq_mul : ∃ f : markedDiffeomorphismGroup o (points : Set ℂ),
    (f : ℂ ≃ₜ ℂ) = (sectionMap true 3)⁻¹ *
        (rotation 0 farProfile contDiff_farProfile 1 * sectionMap true 3) ∧
    MappingClassGroup.mk o _ f = rightTwist o * leftTwist o := by
  have hrest : ∀ p ∈ restPoints, p = 0 ∨ farProfile (Complex.normSq (p - 0)) = 0 := by
    rintro p (rfl | rfl) <;>
      exact Or.inr (Real.smoothTransition.zero_of_nonpos (by norm_num [Complex.normSq_apply]))
  let F : ℝ → ℂ ≃ₜ ℂ := fun t => rotation 0 farProfile contDiff_farProfile t * sectionMap true 3
  have hF : ∀ t, IsSmoothlyIsotopicToId 𝓘(ℝ, ℂ) restPoints (F t) := fun t =>
    (rotation_mem contDiff_farProfile hrest t).comp (sectionMap_mem true 3)
  have h3 : (3 : ℂ) ∈ domain true := Or.inr (by norm_num)
  have hone : farProfile (Complex.normSq 3) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num [Complex.normSq_apply])
  have htrack : ∀ t, F t 0 = 3 * circlePoint t := fun t => by
    show (0 : ℂ) + (sectionMap true 3 0 - 0) * phase farProfile t (sectionMap true 3 0 - 0) = _
    rw [sectionMap_zero_apply h3, sub_zero, phase, hone, mul_one, zero_add, circlePoint]
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℂ => F p.1 p.2 :=
    (contDiff_rotation (c := 0) contDiff_farProfile).comp
      (f := fun p : ℝ × ℂ => (p.1, sectionMap true 3 p.2))
        (contDiff_fst.prodMk ((contDiff_sectionMap true 3).comp contDiff_snd))
  have hs' : ContDiff ℝ ∞ fun p : ℝ × ℂ => (F p.1).symm p.2 :=
    contDiff_iff_contDiffAt.2 fun p => contDiffAt_sectionMap_symm (u := fun _ => (3 : ℂ))
      contDiffAt_const (contDiff_rotation_symm contDiff_farProfile).contDiffAt h3
  have hd : F 1 0 ∈ domain true := by
    rw [htrack]; exact Or.inr (by norm_num [circlePoint])
  refine ⟨toMarked o (correct true (F 1)) (correct_mem true (hF 1)) (correct_zero hd), ?_, ?_⟩
  · have e : F 1 0 = 3 := by rw [htrack]; simp [circlePoint]
    simp [correct, e, F]
  show correctClass o true (F 1) (hF 1) hd = _
  have key := correctClass_eq_of_two_steps o hF hs hs' (σ := true) (σ' := false)
    (fun t ht => ?_) (fun t ht => ?_) (by rw [htrack, circlePoint_half]; norm_num)
  · have hd' : F 1 0 ∈ domain false := by rw [htrack]; exact Or.inr (by norm_num [circlePoint])
    rw [correctClass_eq_transition_mul o (hF 1) hd hd'
      (by rw [htrack]; norm_num [circlePoint]), key]
    have e1 : ∀ h, correctClass o true (F 0) (hF 0) h = 1 := fun h => by
      rw [correctClass, ← map_one (MappingClassGroup.mk o (points : Set ℂ))]
      refine congrArg _ (Subtype.ext (Homeomorph.ext fun x => ?_))
      simp [correct, F, rotation, phase, sectionMap_zero_apply h3]
    rw [e1]
    refine congrArg₂ (· * ·) ?_ ((mul_one _).trans ?_)
    · rw [transition_congr o true false (a := F 1 0) (b := 3)
        (by rw [htrack]; simp [circlePoint]) _ (by norm_num)]
      refine transition_eq_of_segment o _ _ _ _ fun t ht he => ?_
      simp at he
      rcases he with h | h <;> nlinarith [ht.1, ht.2]
    · rw [transition_congr o false true (a := F (1 / 2) 0) (b := -3)
        (by rw [htrack, circlePoint_half]; ring) _ (by norm_num)]
      refine transition_eq_of_segment o _ _ _ _ fun t ht he => ?_
      simp at he
      rcases he with h | h <;> nlinarith [ht.1, ht.2]
  · rw [htrack]
    rcases circlePoint_cases_upper ht with h | h | h
    · exact Or.inl (by simp [sign]; linarith)
    · rw [h]; exact Or.inr (by norm_num)
    · rw [h]; exact Or.inr (by norm_num)
  · rw [htrack]
    rcases circlePoint_cases_lower ht with h | h | h
    · exact Or.inl (by simp [sign]; linarith)
    · rw [h]; exact Or.inr (by norm_num)
    · rw [h]; exact Or.inr (by norm_num)

/-- A circle around two of the points carried by a diffeomorphism, and fixed pointwise. -/
def FixesCircle (f : markedDiffeomorphismGroup o (points : Set ℂ)) : Prop :=
  ∃ (h : ℂ ≃ₜ ℂ) (a : ℂ), h ∈ diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ ∧
    (∀ z, ‖z - a‖ = 6 / 5 → (f : ℂ ≃ₜ ℂ) (h z) = h z ∧ h z ∉ points) ∧
    (points.filter fun p => ‖h.symm p - a‖ < 6 / 5).card = 2

variable {o}

/-- A conjugate of a diffeomorphism fixing a circle fixes the carried circle. -/
theorem FixesCircle.conj {f : markedDiffeomorphismGroup o (points : Set ℂ)} (hf : FixesCircle o f)
    (u : markedDiffeomorphismGroup o (points : Set ℂ)) : FixesCircle o (u * f * u⁻¹) := by
  obtain ⟨h, a, hh, hfix, hcard⟩ := hf
  have hu : ∀ p, (u : ℂ ≃ₜ ℂ) p ∈ points ↔ p ∈ points := fun p => by
    have h' := (u : ℂ ≃ₜ ℂ).injective.mem_set_image (s := (points : Set ℂ)) (a := p)
    rwa [u.2.2.2] at h'
  refine ⟨(u : ℂ ≃ₜ ℂ) * h, a, mul_mem u.2.1 hh, fun z hz => ⟨?_, ?_⟩, ?_⟩
  · simp [(hfix z hz).1]
  · rw [Homeomorph.mul_apply, hu]
    exact (hfix z hz).2
  · refine Eq.trans ?_ hcard
    refine Finset.card_bij (fun p _ => (u : ℂ ≃ₜ ℂ).symm p) (fun p hp => ?_)
      (fun p _ q _ e => (u : ℂ ≃ₜ ℂ).symm.injective e) fun q hq => ⟨(u : ℂ ≃ₜ ℂ) q, ?_, by simp⟩
    · simp only [Finset.mem_filter] at hp ⊢
      exact ⟨by rw [← hu, Homeomorph.apply_symm_apply]; exact hp.1, hp.2⟩
    · simp only [Finset.mem_filter] at hq ⊢
      refine ⟨(hu q).2 hq.1, ?_⟩
      show ‖h.symm ((u : ℂ ≃ₜ ℂ).symm ((u : ℂ ≃ₜ ℂ) q)) - a‖ < _
      rw [Homeomorph.symm_apply_apply]
      exact hq.2

/-- A power of a diffeomorphism fixing a circle fixes it. -/
theorem FixesCircle.zpow {f : markedDiffeomorphismGroup o (points : Set ℂ)} (hf : FixesCircle o f)
    (k : ℤ) : FixesCircle o (f ^ k) := by
  obtain ⟨h, a, hh, hfix, hcard⟩ := hf
  refine ⟨h, a, hh, fun z hz => ⟨?_, (hfix z hz).2⟩, hcard⟩
  have e := (hfix z hz).1
  have e' : (f : ℂ ≃ₜ ℂ).symm (h z) = h z := by rw [Homeomorph.symm_apply_eq, e]
  induction k using Int.induction_on with
  | zero => rfl
  | succ i hi => simp only [_root_.zpow_add, zpow_one, Subgroup.coe_mul, Homeomorph.mul_apply, e,
    hi]
  | pred i hi =>
    simp only [_root_.zpow_sub, zpow_one, Subgroup.coe_mul, Homeomorph.mul_apply]
    show ((f ^ (-(i : ℤ)) : markedDiffeomorphismGroup o (points : Set ℂ)) : ℂ ≃ₜ ℂ)
      ((f : ℂ ≃ₜ ℂ).symm (h z)) = _
    rw [e', hi]

variable (o)

/-- A near rotation fixes a circle around its two points. -/
theorem fixesCircle_near {c : ℂ} (hc : c ∈ restPoints)
    {f : markedDiffeomorphismGroup o (points : Set ℂ)}
    (hf : (f : ℂ ≃ₜ ℂ) = rotation c nearProfile contDiff_nearProfile 1) : FixesCircle o f := by
  refine ⟨1, c, one_mem _, fun z hz => ⟨?_, fun hmem => ?_⟩, ?_⟩
  · rw [hf, Homeomorph.one_apply]
    refine rotation_one_apply _ (Real.smoothTransition.one_of_one_le ?_)
    rw [Complex.normSq_eq_norm_sq, hz]
    norm_num
  · simp only [Homeomorph.one_apply, points, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hc with rfl | rfl <;> rcases hmem with rfl | rfl | rfl <;> norm_num at hz
  · show (points.filter fun p => ‖p - c‖ < 6 / 5).card = 2
    refine Finset.card_eq_two.2 ⟨c, 0, by rcases hc with rfl | rfl <;> norm_num, ?_⟩
    ext p
    simp only [points, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    rcases hc with rfl | rfl
    · constructor
      · rintro ⟨(rfl | rfl | rfl), h⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · norm_num at h
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by norm_num⟩
        · exact ⟨Or.inr (Or.inl rfl), by norm_num⟩
    · constructor
      · rintro ⟨(rfl | rfl | rfl), h⟩
        · norm_num at h
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inr rfl), by norm_num⟩
        · exact ⟨Or.inr (Or.inl rfl), by norm_num⟩

/-- The representative of the product of the twists fixes a circle around two points. -/
theorem fixesCircle_mul {f : markedDiffeomorphismGroup o (points : Set ℂ)}
    (hf : (f : ℂ ≃ₜ ℂ) = (sectionMap true 3)⁻¹ *
      (rotation 0 farProfile contDiff_farProfile 1 * sectionMap true 3)) : FixesCircle o f := by
  have hS : sectionMap true 3 ∈ diffeomorphismGroup 𝓘(ℝ, ℂ) ℂ := by
    refine ⟨contMDiff_iff_contDiff.2 (contDiff_sectionMap _ _), contMDiff_iff_contDiff.2 ?_⟩
    exact contDiff_iff_contDiffAt.2 fun x => contDiffAt_sectionMap_symm (u := fun _ => (3 : ℂ))
      contDiffAt_const contDiffAt_id (Or.inr (by norm_num))
  have h3 : sectionMap true 3 0 = 3 := sectionMap_zero_apply (Or.inr (by norm_num))
  have hm : sectionMap true 3 (-1) = -1 := sectionMap_apply_rest _ _ (Or.inl rfl)
  have hp : sectionMap true 3 1 = 1 := sectionMap_apply_rest _ _ (Or.inr rfl)
  refine ⟨(sectionMap true 3)⁻¹, 0, inv_mem hS, fun z hz => ⟨?_, fun hmem => ?_⟩, ?_⟩
  · rw [hf]
    simp only [Homeomorph.mul_apply, Homeomorph.inv_apply, Homeomorph.apply_symm_apply]
    rw [rotation_apply_eq_self]
    refine Or.inr (Real.smoothTransition.zero_of_nonpos ?_)
    rw [Complex.normSq_eq_norm_sq, hz]
    norm_num
  · simp only [Homeomorph.inv_apply, points, Finset.mem_insert, Finset.mem_singleton,
      Homeomorph.symm_apply_eq, hm, hp, h3] at hmem
    rcases hmem with rfl | rfl | rfl <;> norm_num at hz
  · show (points.filter fun p => ‖sectionMap true 3 p - 0‖ < 6 / 5).card = 2
    refine Finset.card_eq_two.2 ⟨-1, 1, by norm_num, ?_⟩
    ext p
    simp only [points, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · exact Or.inl rfl
      · rw [h3] at h; norm_num at h
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by rw [hm]; norm_num⟩
      · exact ⟨Or.inr (Or.inr rfl), by rw [hp]; norm_num⟩

/-- **A parabolic word has a representative fixing a circle around two points.** -/
theorem exists_fixed_circle {w : FreeGroup Bool} (hw : TwistMonodromy.IsParabolic w) :
    ∃ f : markedDiffeomorphismGroup o (points : Set ℂ),
      MappingClassGroup.mk o _ f = twistHom o w ∧ FixesCircle o f := by
  obtain ⟨u, g, k, rfl, hg⟩ := hw
  obtain ⟨U, hU⟩ := MappingClassGroup.mk_surjective o (points : Set ℂ) (twistHom o u)
  obtain ⟨f, hf, hfix⟩ : ∃ f : markedDiffeomorphismGroup o (points : Set ℂ),
      MappingClassGroup.mk o _ f = twistHom o g ∧ FixesCircle o f := by
    rcases hg with rfl | rfl | rfl
    · obtain ⟨f, hf, hm⟩ := exists_mk_eq_leftTwist o
      exact ⟨f, by simp [hm, twistHom], fixesCircle_near o (Or.inl rfl) hf⟩
    · obtain ⟨f, hf, hm⟩ := exists_mk_eq_rightTwist o
      exact ⟨f, by simp [hm, twistHom], fixesCircle_near o (Or.inr rfl) hf⟩
    · obtain ⟨f, hf, hm⟩ := exists_mk_eq_mul o
      obtain ⟨a, -, ha⟩ := exists_mk_eq_leftTwist o
      refine ⟨a * f * a⁻¹, ?_, (fixesCircle_mul o hf).conj a⟩
      simp [hm, ha, twistHom, mul_assoc]
  exact ⟨U * f ^ k * U⁻¹, by simp [hf, hU, map_zpow], (hfix.zpow k).conj U⟩

end Canon.FourPuncturedSphere

end
