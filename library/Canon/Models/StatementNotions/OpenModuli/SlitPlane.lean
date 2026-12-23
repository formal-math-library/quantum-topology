/-
The half-annulus as the half-plane next to an interval of its boundary.
-/
import Canon.Lemmas.Manifold.BoundaryInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphCodRestrict
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.StatementNotions.OpenModuli.TurnAnnulus

/-!
# The half-plane next to an interval

The map `(z + 1 / z) / 2` sends the half-annulus `1 < |z| < 8` to a neighbourhood of the interval
`[-1, 1]` in the half-plane, without the interval.

## Main definitions

* `StatementNotions.OpenModuli.slit`: this map.
-/

open Set Filter Topology TopologicalSpace Manifold
open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions.OpenModuli

theorem im_half_add_inv (w : ℂ) :
    ((w + w⁻¹) / 2).im = w.im * (1 - (Complex.normSq w)⁻¹) / 2 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im, Complex.add_im,
    Complex.inv_im]
  ring

/-- The sum of the distances from `1` and `-1`. -/
theorem norm_half_add_inv {w : ℂ} (h0 : w ≠ 0) :
    ‖(w + w⁻¹) / 2 - 1‖ + ‖(w + w⁻¹) / 2 + 1‖ = ‖w‖ + ‖w‖⁻¹ := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 h0
  have e1 : (w + w⁻¹) / 2 - 1 = (w - 1) ^ 2 / (2 * w) := by
    field_simp
    ring
  have e2 : (w + w⁻¹) / 2 + 1 = (w + 1) ^ 2 / (2 * w) := by
    field_simp
    ring
  have hp := parallelogram_law_with_norm ℝ w 1
  rw [e1, e2, norm_div, norm_div, norm_pow, norm_pow, norm_mul, Complex.norm_ofNat, ← add_div,
    div_eq_iff (by positivity)]
  rw [norm_one] at hp
  field_simp
  nlinarith

/-- The map `(z + 1 / z) / 2`, which closes the half-circle `|z| = 1` to the interval `[-1, 1]`. -/
def slit (z : EuclideanHalfSpace 2) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm (toComplex.symm ((toComplex z.1 + (toComplex z.1)⁻¹) / 2))

/-- The sum of the distances from the ends of the interval. -/
def fociSum (z : EuclideanHalfSpace 2) : ℝ := ‖toComplex z.1 - 1‖ + ‖toComplex z.1 + 1‖

theorem continuous_fociSum : Continuous fociSum := by
  unfold fociSum
  fun_prop

variable {z w : EuclideanHalfSpace 2}

theorem im_slit_nonneg (hz : 1 ≤ ‖z.1‖) :
    0 ≤ ((toComplex z.1 + (toComplex z.1)⁻¹) / 2).im := by
  have h1 : 1 ≤ Complex.normSq (toComplex z.1) := by
    rw [Complex.normSq_eq_norm_sq, norm_toComplex]
    exact one_le_pow₀ hz
  rw [im_half_add_inv]
  exact div_nonneg (mul_nonneg z.2 (sub_nonneg.2 (inv_le_one_of_one_le₀ h1))) two_pos.le

theorem toComplex_slit (hz : 1 ≤ ‖z.1‖) :
    toComplex (slit z).1 = (toComplex z.1 + (toComplex z.1)⁻¹) / 2 := by
  rw [slit, HalfSpace.val_symm (im_slit_nonneg hz), ContinuousLinearEquiv.apply_symm_apply]

theorem fociSum_slit (hz : 1 ≤ ‖z.1‖) : fociSum (slit z) = ‖z.1‖ + ‖z.1‖⁻¹ := by
  rw [fociSum, toComplex_slit hz, norm_half_add_inv (toComplex_ne_zero hz), norm_toComplex]

/-- The map is injective outside the unit half-disc. -/
theorem eq_of_slit_eq (hz : 1 < ‖z.1‖) (hw : 1 < ‖w.1‖) (h : slit z = slit w) : z = w := by
  have h' := congrArg (fun x : EuclideanHalfSpace 2 => toComplex x.1) h
  simp only [toComplex_slit hz.le, toComplex_slit hw.le] at h'
  have hz0 := toComplex_ne_zero hz.le
  have hw0 := toComplex_ne_zero hw.le
  rw [← norm_toComplex] at hz hw
  have h2 : (toComplex z.1 - toComplex w.1) * (toComplex z.1 * toComplex w.1 - 1) = 0 := by
    field_simp at h'
    linear_combination h'
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact Subtype.ext (toComplex.injective (sub_eq_zero.1 h3))
  · have h4 := congrArg norm (sub_eq_zero.1 h3)
    rw [norm_mul, norm_one] at h4
    nlinarith

/-- Every point of the half-plane off the interval is a value. -/
theorem exists_slit_eq (hz : 2 < fociSum z) :
    ∃ w : EuclideanHalfSpace 2, 1 < ‖w.1‖ ∧ slit w = z := by
  set u := toComplex z.1 with hu
  obtain ⟨s, hs⟩ : ∃ s : ℂ, u ^ 2 - 1 = s * s :=
    ⟨_, (Complex.cpow_nat_inv_pow (u ^ 2 - 1) two_ne_zero).symm.trans (sq _)⟩
  obtain ⟨w, hw, hw0, h⟩ : ∃ w : ℂ, 1 ≤ ‖w‖ ∧ w ≠ 0 ∧ (w + w⁻¹) / 2 = u := by
    have key : ∀ s : ℂ, u ^ 2 - 1 = s * s → 1 ≤ ‖u + s‖ →
        ∃ w : ℂ, 1 ≤ ‖w‖ ∧ w ≠ 0 ∧ (w + w⁻¹) / 2 = u := fun s hs h => by
      have h0 : u + s ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at h
        linarith
      have hi : (u + s)⁻¹ = u - s := inv_eq_of_mul_eq_one_right (by linear_combination hs)
      refine ⟨u + s, h, h0, ?_⟩
      rw [hi]
      ring
    rcases le_or_gt 1 ‖u + s‖ with h | h
    · exact key s hs h
    · refine key (-s) (by rw [hs]; ring) ?_
      have h1 : ‖u + s‖ * ‖u + -s‖ = 1 := by
        rw [← norm_mul, show (u + s) * (u + -s) = 1 by linear_combination hs, norm_one]
      nlinarith [norm_nonneg (u + s), norm_nonneg (u + -s)]
  have hn := norm_half_add_inv hw0
  rw [h] at hn
  have hw1 : 1 < ‖w‖ := lt_of_le_of_ne hw fun h1 => by
    rw [← h1, inv_one] at hn
    have : fociSum z = 1 + 1 := hn
    linarith
  have him : 0 ≤ w.im := by
    have h1 : 0 ≤ w.im * (1 - (Complex.normSq w)⁻¹) / 2 := by
      rw [← im_half_add_inv, h]
      exact z.2
    have h2 : 1 < Complex.normSq w := by
      rw [Complex.normSq_eq_norm_sq]
      exact one_lt_pow₀ hw1 two_ne_zero
    have h3 : 0 < 1 - (Complex.normSq w)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ h2)
    by_contra h4
    nlinarith
  have hv : ((𝓡∂ 2).symm (toComplex.symm w)).1 = toComplex.symm w := HalfSpace.val_symm him
  have hv1 : 1 < ‖((𝓡∂ 2).symm (toComplex.symm w)).1‖ := by
    rw [hv, ← norm_toComplex, ContinuousLinearEquiv.apply_symm_apply]
    exact hw1
  refine ⟨_, hv1, Subtype.ext (toComplex.injective ?_)⟩
  rw [toComplex_slit hv1.le, hv, ContinuousLinearEquiv.apply_symm_apply, h]

/-- The half-disc of radius `5`. -/
def halfDisc : Opens (EuclideanHalfSpace 2) where
  carrier := {x | ‖x.1‖ < 5}
  is_open' := isOpen_lt continuous_subtype_val.norm continuous_const

theorem norm_slit_lt (hz : 1 ≤ ‖z.1‖) (hz' : ‖z.1‖ < 8) : ‖(slit z).1‖ < 9 / 2 := by
  have h := norm_add_le (toComplex z.1) (toComplex z.1)⁻¹
  rw [norm_inv, norm_toComplex] at h
  rw [← norm_toComplex, toComplex_slit hz, norm_div, Complex.norm_ofNat, div_lt_iff₀ two_pos]
  linarith [inv_le_one_of_one_le₀ hz]

/-- The half-annulus as a part of the half-disc. -/
def slitDisc (z : halfAnnulus) : halfDisc :=
  ⟨slit z.1, (norm_slit_lt z.2.1.le z.2.2).trans (by norm_num)⟩

theorem hasMFDerivAt_slit (hz : 1 < ‖z.1‖) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) slit z
      ((toComplex.symm : ℂ →L[ℝ] Plane) ∘L
        (((1 - (toComplex z.1 ^ 2)⁻¹) / 2) • ContinuousLinearMap.id ℝ ℂ) ∘L
          (toComplex : Plane →L[ℝ] ℂ)) := by
  refine hasMFDerivAt_of_hasDerivAt (F := fun w => (w + w⁻¹) / 2) ?_ ?_
  · have h := ((hasDerivAt_id (toComplex z.1)).add
      (hasDerivAt_inv (toComplex_ne_zero hz.le))).div_const 2
    exact h
  · filter_upwards [(isOpen_lt continuous_const continuous_subtype_val.norm).mem_nhds hz] with y hy
    exact toComplex_slit (le_of_lt hy)

theorem hasMFDerivAt_slit_val (z : halfAnnulus) :
    HasMFDerivAt (𝓡∂ 2) (𝓡∂ 2) (fun z : halfAnnulus => slit z.1) z
      ((toComplex.symm : ℂ →L[ℝ] Plane) ∘L
        (((1 - (toComplex z.1.1 ^ 2)⁻¹) / 2) • ContinuousLinearMap.id ℝ ℂ) ∘L
          (toComplex : Plane →L[ℝ] ℂ)) := by
  have h := ((contMDiff_subtype_val (I := 𝓡∂ 2) (U := halfAnnulus) (n := 1)).mdifferentiable
    one_ne_zero z).hasMFDerivAt
  rw [mfderiv_opens_subtype_val] at h
  exact (hasMFDerivAt_slit z.2.1).comp z h

theorem contMDiff_slit_val : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ fun z : halfAnnulus => slit z.1 := by
  refine HalfSpace.contMDiff_symm_comp (p := fun z : halfAnnulus =>
    toComplex.symm ((toComplex z.1.1 + (toComplex z.1.1)⁻¹) / 2)) (fun z => ?_)
      fun z => im_slit_nonneg z.2.1.le
  have h : ContDiffAt ℝ ∞ (fun v => toComplex.symm ((toComplex v + (toComplex v)⁻¹) / 2)) z.1.1 :=
    toComplex.symm.contDiff.contDiffAt.comp z.1.1 ((toComplex.contDiff.contDiffAt.add
      (toComplex.contDiff.contDiffAt.inv (toComplex_ne_zero z.2.1.le))).div_const 2)
  exact ContMDiffAt.comp
    (g := fun v : Plane => toComplex.symm ((toComplex v + (toComplex v)⁻¹) / 2))
    (f := fun z : halfAnnulus => (𝓡∂ 2) z.1) z h.contMDiffAt
    (((𝓡∂ 2).contMDiff.comp contMDiff_subtype_val) z)

/-- The half-annulus is an open part of the half-disc. -/
theorem isLocalDiffeomorph_slitDisc : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ slitDisc := by
  refine isLocalDiffeomorph_codRestrict_opens (f := fun z : halfAnnulus => slit z.1) (fun z => ?_)
    halfDisc fun z => (slitDisc z).2
  refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary contMDiff_slit_val ?_ ?_
  · rw [(hasMFDerivAt_slit_val z).mfderiv]
    have h0 : (1 - (toComplex z.1.1 ^ 2)⁻¹) / 2 ≠ 0 := fun h => by
      have h1 : (toComplex z.1.1 ^ 2)⁻¹ = 1 := by linear_combination -2 * h
      have h2 := congrArg norm (inv_eq_one.1 h1)
      rw [norm_pow, norm_one, norm_toComplex] at h2
      nlinarith [z.2.1]
    exact toComplex.symm.bijective.comp
      ((Equiv.mulLeft₀ _ h0).bijective.comp toComplex.bijective)
  · refine Eventually.of_forall fun y hy => ?_
    rw [ModelWithCorners.boundary_open, mem_preimage, HalfSpace.mem_boundary_iff] at hy
    rw [HalfSpace.mem_boundary_iff]
    have h1 := congrArg Complex.im (toComplex_slit y.2.1.le)
    have h2 : (toComplex y.1.1).im = 0 := hy
    rw [im_half_add_inv, h2, zero_mul, zero_div] at h1
    exact h1

theorem injective_slitDisc : Function.Injective slitDisc := fun z w h =>
  Subtype.ext (eq_of_slit_eq z.2.1 w.2.1 (congrArg Subtype.val h))

theorem mfderiv_slitDisc_timesI (z : halfAnnulus) (v : Plane) :
    mfderiv (𝓡∂ 2) (𝓡∂ 2) slitDisc z (timesI v) =
      timesI (show Plane from mfderiv (𝓡∂ 2) (𝓡∂ 2) slitDisc z v) :=
  mfderiv_timesI_of_hasMFDerivAt (isLocalDiffeomorph_slitDisc.mdifferentiable (by simp) z)
    (fun _ => rfl) (hasMFDerivAt_slit z.2.1) v

end StatementNotions.OpenModuli

end
