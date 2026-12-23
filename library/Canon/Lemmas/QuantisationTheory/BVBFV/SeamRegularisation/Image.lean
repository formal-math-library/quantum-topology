/-
The image form at a seam with the normal coordinate regularised.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.Profile
import Canon.Lemmas.FieldTheoryResults.BVBFV.ImageParametrix

/-!
# The regularised image form at a seam

Near a seam let `es` be the horizontal part of an immersion, `t` the signed normal coordinate and
`ν` the unit normal.  The image of a point is at `es x + |t x| ν`, mirrored at the seam for the
second point; with a profile of width `ε` in place of the absolute value the difference of the
two is never normal, so the pull-back of the angular form is smooth on all pairs near the seam.

## Main definitions

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamFrame`: the hypotheses on `es`, `t`, `ν`.
* `QuantisationTheory.BVBFV.SeamRegularisation.profileMap`: `x ↦ es x + profile ε (t x) ν`.
* `QuantisationTheory.BVBFV.SeamRegularisation.imageForm`: the pull-back of the angular form.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsSeamFrame.isSmoothFormOn_imageForm`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV
open FieldTheoryResults.BVBFV (angularPullback thomPullback mapDifference contMDiff_mapDifference
  contDiffWithinAt_pullback_angular)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

variable {n : ℕ} {P : PolarisedManifold n} {N : ℕ} (A₀ : AngularForm.Data (𝓡∂ (n + 1)) P.M N)
  (es : P.M → EuclideanSpace ℝ (Fin N)) (t : P.M → ℝ) (ν : EuclideanSpace ℝ (Fin N))

/-- The hypotheses on a horizontal part, a normal coordinate and a normal near a seam: on the open
set `W` of interior points the horizontal part is orthogonal to the normal, which is tangent to
the immersion. -/
structure IsSeamFrame (W : Set P.M) : Prop where
  isOpen : IsOpen W
  isInteriorPoint : ∀ x ∈ W, (𝓡∂ (n + 1)).IsInteriorPoint x
  contMDiff_horizontal : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ es
  contMDiff_height : ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ) ∞ t
  norm_normal : ‖ν‖ = 1
  inner_horizontal : ∀ x ∈ W, ⟪ν, es x⟫ = 0
  mem_range : ∀ y ∈ W, ν ∈ range (AngularForm.derivAt (𝓡∂ (n + 1)) A₀.e y)

/-- The point with the regularised height. -/
def profileMap (ε : ℝ) (x : P.M) : EuclideanSpace ℝ (Fin N) :=
  es x + profile ε (t x) • ν

/-- The image form with the regularised height. -/
def imageForm (ε : ℝ) : P.PairForm n :=
  angularPullback A₀ (profileMap es t ν ε) (profileMap es t (-ν) ε)

variable {A₀ es t ν}

/-- Where the width is below the height the point is the one with the absolute height. -/
theorem profileMap_of_le_abs {ε : ℝ} (hε : 0 < ε) {x : P.M} (hx : ε ≤ |t x|) :
    profileMap es t ν ε x = es x + |t x| • ν := by
  rw [profileMap, profile_of_le_abs hε hx]

variable {W : Set P.M} (h : IsSeamFrame A₀ es t ν W)

include h in
/-- The regularised point depends smoothly on the point. -/
theorem IsSeamFrame.contMDiff_profileMap (ν' : EuclideanSpace ℝ (Fin N)) (ε : ℝ) :
    ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ (profileMap es t ν' ε) :=
  h.contMDiff_horizontal.add
    (((contDiff_profile ε).contMDiff.comp h.contMDiff_height).smul contMDiff_const)

include h in
/-- The normal component of a difference of images is the sum of the heights. -/
theorem IsSeamFrame.inner_proj_eq {q : P.M × P.M} (hq : q ∈ W ×ˢ W) (ε : ℝ) :
    ⟪ν, A₀.proj q.2 (profileMap es t ν ε q.1 - profileMap es t (-ν) ε q.2)⟫ =
      profile ε (t q.1) + profile ε (t q.2) := by
  obtain ⟨v, hv⟩ := h.mem_range q.2 hq.2
  rw [← hv, A₀.inner_proj, hv, profileMap, profileMap, inner_sub_right, inner_add_right,
    inner_add_right, h.inner_horizontal _ hq.1, h.inner_horizontal _ hq.2, real_inner_smul_right,
    real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, h.norm_normal]
  ring

include h in
/-- A difference of images is never normal. -/
theorem IsSeamFrame.proj_ne_zero {q : P.M × P.M} (hq : q ∈ W ×ˢ W) {ε : ℝ} (hε : 0 < ε) :
    A₀.proj q.2 (profileMap es t ν ε q.1 - profileMap es t (-ν) ε q.2) ≠ 0 := fun h0 => by
  have h1 := h.inner_proj_eq hq ε
  rw [h0, inner_zero_right] at h1
  linarith [profile_pos hε (t q.1), profile_pos hε (t q.2)]

include h in
/-- **The regularised image form is smooth near the seam.** -/
theorem IsSeamFrame.isSmoothFormOn_imageForm {ε : ℝ} (hε : 0 < ε) :
    Manifold.IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (W ×ˢ W) (imageForm A₀ es t ν ε) :=
  fun _ hq => contDiffWithinAt_pullback_angular A₀ (h.contMDiff_profileMap ν ε)
    (h.contMDiff_profileMap (-ν) ε) (h.proj_ne_zero hq hε)

include h in
/-- Its differential is minus the pull-back of the Thom form. -/
theorem IsSeamFrame.extDeriv_imageForm {q : P.M × P.M} (hq : q ∈ W ×ˢ W) {ε : ℝ} (hε : 0 < ε) :
    Manifold.extDeriv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (imageForm A₀ es t ν ε) q =
      (-1 : ℝ) • thomPullback A₀ (profileMap es t ν ε) (profileMap es t (-ν) ε) q :=
  FieldTheoryResults.BVBFV.extDeriv_angularPullback A₀ (h.contMDiff_profileMap ν ε)
    (h.contMDiff_profileMap (-ν) ε) (h.proj_ne_zero hq hε)

end QuantisationTheory.BVBFV.SeamRegularisation
