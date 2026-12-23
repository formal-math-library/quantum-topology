import Canon.Other.Proofs.Lemmas.Manifold.SliceMotion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Turns of a region about an axis

Turning space about an axis through a centre, by an angle with compact support in the upper half
space that vanishes on the frontier of a closed region, gives a motion of the region; about an
axis at right angles to the slice it gives a slice motion. A half turn about a vertical axis
mirrors a small part of the slice, and turns by whole multiples of the full angle near the centre
twist the slice about it.

## Main results

* `Canon.exists_sliceMotion_turn`, `Canon.exists_halfTurn`, `Canon.exists_sliceTwist`.
-/

noncomputable section

open Set Function Topology Metric Filter
open scoped Manifold ContDiff

namespace Canon

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The turn of space about its second axis by the angle `θ`, anticlockwise in `x + iz`. -/
def sliceTurn (θ : ℝ) (w : E3) : E3 :=
  slicePoint (Complex.exp (θ * Complex.I) * sliceCoord w) + w 1 • EuclideanSpace.single 1 1

/-- The velocity of the turn about the second axis. -/
def sliceTurnVelocity : E3 →L[ℝ] E3 :=
  slicePoint.comp (Complex.I • sliceCoord)

@[simp] theorem sliceTurnVelocity_apply (w : E3) :
    sliceTurnVelocity w = slicePoint (Complex.I * sliceCoord w) := rfl

@[simp] theorem sliceTurn_zero (w : E3) : sliceTurn 0 w = w := by
  ext i
  fin_cases i <;> simp [sliceTurn]

@[simp] theorem sliceTurn_slicePoint (θ : ℝ) (q : ℂ) :
    sliceTurn θ (slicePoint q) = slicePoint (Complex.exp (θ * Complex.I) * q) := by
  simp [sliceTurn]

/-- Whole multiples of the full angle turn nothing. -/
theorem sliceTurn_int_mul_two_pi (n : ℤ) (w : E3) : sliceTurn (n * (2 * Real.pi)) w = w := by
  have h : Complex.exp (((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [show ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = n * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  rw [sliceTurn, h, one_mul]
  ext i
  fin_cases i <;> simp

theorem norm_sliceTurn (θ : ℝ) (w : E3) : ‖sliceTurn θ w‖ = ‖w‖ := by
  have key : ∀ v : E3, ‖v‖ ^ 2 = ‖sliceCoord v‖ ^ 2 + v 1 ^ 2 := fun v ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp
    ring
  have h : sliceCoord (sliceTurn θ w) = Complex.exp (θ * Complex.I) * sliceCoord w :=
    Complex.ext (by simp [sliceTurn]) (by simp [sliceTurn])
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  simp only [key, h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simp [sliceTurn]

theorem hasDerivAt_sliceTurn (θ : ℝ) (w : E3) :
    HasDerivAt (fun u ↦ sliceTurn u w) (sliceTurnVelocity (sliceTurn θ w)) θ := by
  have h := (((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I).cexp).mul_const
    (sliceCoord w)
  refine ((slicePoint.hasFDerivAt.comp_hasDerivAt θ h).add_const
    (w 1 • EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).congr_deriv ?_
  rw [sliceTurnVelocity_apply]
  congr 1
  refine Complex.ext ?_ ?_ <;> simp [sliceTurn] <;> ring

/-- The field that turns by the angle `g`, and the paths of the points along which `g` is
constant. -/
private lemma turnField {R : ℝ → E3 → E3} {J : E3 →L[ℝ] E3}
    (hR : ∀ θ w, HasDerivAt (fun u ↦ R u w) (J (R θ w)) θ) (hR0 : ∀ w, R 0 w = w) (C : E3)
    {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g) :
    ∃ X : ℝ × E3 → E3, ContDiff ℝ ∞ X ∧
      (∀ p, p ∉ Icc (0 : ℝ) 1 ×ˢ tsupport g → X p = 0) ∧
      (∀ s x, g x = 0 → X (s, x) = 0) ∧ (∀ s x, ∃ a : ℝ, X (s, x) = a • J (x - C)) ∧
      ∀ p, (∀ θ ∈ Icc (0 : ℝ) 1, g (C + R (θ * g p) (p - C)) = g p) →
        ∃ c : ℝ → E3, c 0 = p ∧ c 1 = C + R (g p) (p - C) ∧
          ∀ s, HasDerivAt c (X (s, c s)) s := by
  let σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  refine ⟨fun p ↦ (deriv σ p.1 * g p.2) • J (p.2 - C), ?_, fun p hp ↦ ?_, fun s x hx ↦ ?_,
    fun s x ↦ ⟨_, rfl⟩, fun p hp ↦ ⟨fun s ↦ C + R (σ s * g p) (p - C), ?_, ?_, fun s ↦ ?_⟩⟩
  · exact (((contDiff_infty_iff_deriv.1 hσ).2.comp contDiff_fst).mul
      (hg.comp contDiff_snd)).smul (J.contDiff.comp (contDiff_snd.sub contDiff_const))
  · show (deriv σ p.1 * g p.2) • J (p.2 - C) = 0
    by_cases hs : p.1 ∈ Icc (0 : ℝ) 1
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hp ⟨hs, h⟩, mul_zero, zero_smul]
    · have h0 : deriv σ p.1 = 0 := by
        rcases not_and_or.1 hs with h | h
        · rw [EventuallyEq.deriv_eq (f := fun _ ↦ (0 : ℝ))
            ((eventually_lt_nhds (not_le.1 h)).mono fun u hu ↦
              Real.smoothTransition.zero_of_nonpos hu.le)]
          exact deriv_const _ _
        · rw [EventuallyEq.deriv_eq (f := fun _ ↦ (1 : ℝ))
            ((eventually_gt_nhds (not_le.1 h)).mono fun u hu ↦
              Real.smoothTransition.one_of_one_le hu.le)]
          exact deriv_const _ _
      rw [h0, zero_mul, zero_smul]
  · show (deriv σ s * g x) • J (x - C) = 0
    rw [hx, mul_zero, zero_smul]
  · show C + R (Real.smoothTransition 0 * g p) (p - C) = p
    rw [Real.smoothTransition.zero, zero_mul, hR0, add_sub_cancel]
  · show C + R (Real.smoothTransition 1 * g p) (p - C) = _
    rw [Real.smoothTransition.one, one_mul]
  · have hd := (((hR (σ s * g p) (p - C)).scomp s
      ((hσ.differentiable (by simp) s).hasDerivAt.mul_const (g p)))).const_add C
    refine hd.congr_deriv ?_
    show _ = (deriv σ s * g (C + R (σ s * g p) (p - C))) • J (C + R (σ s * g p) (p - C) - C)
    rw [hp _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, add_sub_cancel_left]

variable {D : Set E3}

/-- Turning about an axis at right angles to the slice, through a point of its plane, by an angle
with compact support in the upper half space that vanishes on the frontier, is a slice motion,
which turns every point along whose path the angle is constant by that angle. -/
theorem exists_sliceMotion_turn (hD : IsClosed D) (z : ℂ) {g : E3 → ℝ} (hg : ContDiff ℝ ∞ g)
    (hcpt : HasCompactSupport g) (hpos : tsupport g ⊆ {p | 0 < p 2})
    (hfr : ∀ x ∈ frontier D, g x = 0) :
    ∃ h : E3 → E3, IsSliceMotion D h ∧ (∀ x, g x = 0 → h x = x) ∧
      ∀ p, (∀ θ ∈ Icc (0 : ℝ) 1,
          g (slicePoint z + sliceTurn (θ * g p) (p - slicePoint z)) = g p) →
        h p = slicePoint z + sliceTurn (g p) (p - slicePoint z) := by
  obtain ⟨X, hX, hsupp, hzero, hdir, htraj⟩ :=
    turnField hasDerivAt_sliceTurn sliceTurn_zero (slicePoint z) hg
  obtain ⟨h, hh, hfix, htr, -⟩ := exists_sliceMotion_of_field hD hX hcpt hpos hsupp
    (fun s x hx ↦ hzero s x (hfr x hx)) fun s q ↦ by
      obtain ⟨a, ha⟩ := hdir s (slicePoint q)
      simp [ha]
  refine ⟨h, hh, fun x hx ↦ hfix x fun s ↦ hzero s x hx, fun p hp ↦ ?_⟩
  obtain ⟨c, hc0, hc1, hc⟩ := htraj p hp
  rw [← hc1, ← htr c hc, hc0]

/-- A ball inside a closed region and above the floor holds an angle function for motions of the
region: one on the half ball, zero outside, constant at equal distances from the centre. -/
private lemma exists_radialAngle {P : E3} {r : ℝ} (hr : 0 < r)
    (hP : closedBall P r ⊆ interior D ∩ {p | 0 < p 2}) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ x ∈ Icc 0 (r / 2), β x = 1) ∧ (∀ x, r ≤ x → β x = 0) ∧
      ContDiff ℝ ∞ (fun p ↦ β ‖p - P‖) ∧ HasCompactSupport (fun p ↦ β ‖p - P‖) ∧
      tsupport (fun p ↦ β ‖p - P‖) ⊆ {p | 0 < p 2} ∧
      ∀ x ∈ frontier D, β ‖x - P‖ = 0 := by
  let η : ContDiffBump (0 : ℝ) := ⟨(r / 2) ^ 2, r ^ 2, by positivity, by nlinarith⟩
  have h0 : ∀ x, r ≤ x → η (x ^ 2) = 0 := fun x hx ↦ η.zero_of_le_dist (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg x)]
    exact pow_le_pow_left₀ hr.le hx 2)
  have hout : ∀ p ∉ ball P r, η (‖p - P‖ ^ 2) = 0 := fun p hp ↦
    h0 _ (by rw [mem_ball, dist_eq_norm] at hp; linarith [not_lt.1 hp])
  have hsupp : tsupport (fun p : E3 ↦ η (‖p - P‖ ^ 2)) ⊆ closedBall P r :=
    closure_minimal (fun p hp ↦ ball_subset_closedBall (not_not.1 fun h ↦ hp (hout p h)))
      isClosed_closedBall
  refine ⟨fun x ↦ η (x ^ 2), η.contDiff.comp (contDiff_id.pow 2), fun x hx ↦ ?_, h0,
    η.contDiff.comp ((contDiff_id.sub contDiff_const).norm_sq ℝ),
    (isCompact_closedBall P r).of_isClosed_subset (isClosed_tsupport _) hsupp,
    hsupp.trans fun p hp ↦ (hP hp).2, fun x hx ↦ ?_⟩
  · refine η.one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg x)]
    exact pow_le_pow_left₀ hx.1 hx.2 2
  · refine hout x fun hb ↦ hx.2 (hP (ball_subset_closedBall hb)).1

/-- The twist of the slice about a point: a slice motion supported in a ball inside the region,
which near the centre is the identity and turns the circles about it by whole multiples of the
full angle, cut off. -/
theorem exists_sliceTwist (hD : IsClosed D) {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hP : closedBall (slicePoint z₀) r ⊆ interior D ∩ {p | 0 < p 2}) (n : ℤ) :
    ∃ (h : E3 → E3) (β : ℝ → ℝ), IsSliceMotion D h ∧ ContDiff ℝ ∞ β ∧
      (∀ x ∈ Icc 0 (r / 2), β x = 1) ∧ (∀ x, r ≤ x → β x = 0) ∧
      (∀ p ∈ closedBall (slicePoint z₀) (r / 2), h p = p) ∧
      (∀ p ∉ ball (slicePoint z₀) r, h p = p) ∧
      ∀ q, sliceMap h q = z₀ +
        Complex.exp ((2 * Real.pi * n * β ‖q - z₀‖ : ℝ) * Complex.I) * (q - z₀) := by
  obtain ⟨β, hβ, hβ1, hβ0, hsm, hcpt, hpos, hfr⟩ := exists_radialAngle hr hP
  obtain ⟨h, hh, hfix, hval⟩ := exists_sliceMotion_turn hD z₀
    (g := fun p ↦ 2 * Real.pi * n * β ‖p - slicePoint z₀‖) (contDiff_const.mul hsm)
    hcpt.mul_left ((closure_mono (support_mul_subset_right _ _)).trans hpos)
    fun x hx ↦ by simp [hfr x hx]
  have hall : ∀ p, h p = slicePoint z₀ +
      sliceTurn (2 * Real.pi * n * β ‖p - slicePoint z₀‖) (p - slicePoint z₀) := fun p ↦
    hval p fun θ _ ↦ by simp [norm_sliceTurn]
  refine ⟨h, β, hh, hβ, hβ1, hβ0, fun p hp ↦ ?_, fun p hp ↦ hfix p ?_, fun q ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm] at hp
    rw [hall, hβ1 _ ⟨norm_nonneg _, hp⟩, mul_one,
      show 2 * Real.pi * n = n * (2 * Real.pi) by ring, sliceTurn_int_mul_two_pi, add_sub_cancel]
  · rw [mem_ball, dist_eq_norm, not_lt] at hp
    rw [hβ0 _ hp, mul_zero]
  · rw [sliceMap, hall, ← map_sub, sliceTurn_slicePoint, norm_slicePoint, map_add,
      sliceCoord_slicePoint, sliceCoord_slicePoint]

/-- A half turn about a vertical axis, cut off in a ball inside the region: near the centre it
mirrors the slice in the axis. -/
theorem exists_halfTurn (hD : IsClosed D) {P : E3} {r : ℝ} (hr : 0 < r)
    (hP : closedBall P r ⊆ interior D ∩ {p | 0 < p 2}) :
    ∃ h : E3 → E3, IsHalfSpaceMotion D h ∧ (∀ p ∉ closedBall P r, h p = p) ∧
      ∀ p ∈ closedBall P (r / 2), h p = !₂[2 * P 0 - p 0, 2 * P 1 - p 1, p 2] := by
  obtain ⟨β, -, hβ1, hβ0, hsm, hcpt, hpos, hfr⟩ := exists_radialAngle hr hP
  let J : E3 →L[ℝ] E3 :=
    (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1) -
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1)
  let R : ℝ → E3 → E3 := fun θ w ↦
    !₂[Real.cos θ * w 0 - Real.sin θ * w 1, Real.sin θ * w 0 + Real.cos θ * w 1, w 2]
  have hR : ∀ θ w, HasDerivAt (fun u ↦ R u w) (J (R θ w)) θ := fun θ w ↦ by
    have e : (fun u ↦ R u w) = fun u ↦
        Real.cos u • (!₂[w 0, w 1, 0] : E3) + Real.sin u • (!₂[-w 1, w 0, 0] : E3) +
          (!₂[0, 0, w 2] : E3) := funext fun u ↦ by
      ext i
      fin_cases i <;> simp [R] <;> ring
    rw [e]
    refine ((((Real.hasDerivAt_cos θ).smul_const _).add
      ((Real.hasDerivAt_sin θ).smul_const _)).add_const _).congr_deriv ?_
    ext i
    fin_cases i <;> simp [R, J] <;> ring
  have hnorm : ∀ θ w, ‖R θ w‖ = ‖w‖ := fun θ w ↦ by
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, R]
    linear_combination (w 0 ^ 2 + w 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  obtain ⟨X, hX, hsupp, hzero, -, htraj⟩ := turnField hR
    (fun w ↦ by ext i; fin_cases i <;> simp [R]) P (g := fun p ↦ Real.pi * β ‖p - P‖)
    (contDiff_const.mul hsm)
  obtain ⟨h, hh, hfix, htr⟩ := exists_halfSpaceMotion_of_field hD hX hcpt.mul_left
    ((closure_mono (support_mul_subset_right _ _)).trans hpos) hsupp
    fun s x hx ↦ hzero s x (by simp [hfr x hx])
  refine ⟨h, hh, fun p hp ↦ hfix p fun s ↦ hzero s p ?_, fun p hp ↦ ?_⟩
  · rw [mem_closedBall, dist_eq_norm, not_le] at hp
    simp [hβ0 _ hp.le]
  · obtain ⟨c, hc0, hc1, hc⟩ := htraj p fun θ _ ↦ by simp [hnorm]
    rw [mem_closedBall, dist_eq_norm] at hp
    rw [← hc0, htr c hc, hc1, hc0, hβ1 _ ⟨norm_nonneg _, hp⟩, mul_one]
    ext i
    fin_cases i <;> simp [R] <;> ring

end Canon

end
