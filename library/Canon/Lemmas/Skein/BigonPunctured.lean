/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Skein.PuncturedHalfPlane
import Canon.Skein.Bigon
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The strip is the half-plane without the origin

The bigon is modelled by the strip `[0, 1] × ℝ`, charted over the product of the half-line and
the line.  This file identifies it with a surface charted over the half-plane: polar coordinates
`(x, y) ↦ e ^ y • (sin (π x), cos (π x))` are a diffeomorphism from the strip onto the closed
half-plane `{x₀ ≥ 0}` without the origin.  The boundary line `x = 0` of the strip goes to the
half-line `x₀ = 0`, `x₁ > 0` and the boundary line `x = 1` to the half-line `x₀ = 0`, `x₁ < 0`;
the two ends of the strip go to the origin and to infinity.

In complex terms the map is `(x, y) ↦ exp (y + i π (1 / 2 - x))`, read in the plane with
`x₀` the real part and `x₁` the imaginary part, and its inverse is the complex logarithm.

## Main definitions and statements

* `Skein.Bigon.toPunctured`, `Skein.Bigon.ofPunctured`: the map and its inverse.
* `Skein.Bigon.puncturedDiffeomorph`: the diffeomorphism from the strip onto the half-plane
  without the origin.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

/-- The point `(x₀, x₁)` of the half-plane without the origin, as the complex number
`x₀ + i x₁`. -/
def PuncturedHalfPlane.toComplex (w : puncturedHalfPlane) : ℂ :=
  ⟨w.1.val 0, w.1.val 1⟩

/-- The complex number of a point of the half-plane without the origin is not zero. -/
theorem PuncturedHalfPlane.toComplex_ne_zero (w : puncturedHalfPlane) :
    PuncturedHalfPlane.toComplex w ≠ 0 := by
  intro h
  have h0 : w.1.val 0 = 0 := congrArg Complex.re h
  have h1 : w.1.val 1 = 0 := congrArg Complex.im h
  exact w.2 (PuncturedHalfPlane.ext_val h0 h1)

/-- The complex number of a point of the half-plane has a non-negative real part. -/
theorem PuncturedHalfPlane.toComplex_re_nonneg (w : puncturedHalfPlane) :
    0 ≤ (PuncturedHalfPlane.toComplex w).re :=
  w.1.2

/-- The complex number of a point of the half-plane without the origin lies in the plane slit
along the negative real axis, where the logarithm is smooth. -/
theorem PuncturedHalfPlane.toComplex_mem_slitPlane (w : puncturedHalfPlane) :
    PuncturedHalfPlane.toComplex w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  rw [not_or, not_lt, not_not] at hc
  exact PuncturedHalfPlane.toComplex_ne_zero w
    (Complex.ext (le_antisymm hc.1 (PuncturedHalfPlane.toComplex_re_nonneg w)) hc.2)

/-- A map into the half-plane is smooth if it is so as a map into the plane. -/
theorem contMDiff_halfPlane_of_val {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] {f : N → EuclideanHalfSpace 2}
    (h : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ fun y => (f y).val) :
    ContMDiff J (𝓡∂ 2) ∞ f := by
  intro x
  rw [contMDiffAt_iff_target]
  exact ⟨Topology.IsInducing.subtypeVal.continuousAt_iff.2 (h x).continuousAt, h x⟩

namespace Bigon

/-- The logarithmic coordinate `y + i π (1 / 2 - x)` of the point `(x, y)` of the strip. -/
def polarCoord (p : Icc (0 : ℝ) 1 × ℝ) : ℂ :=
  ⟨p.2, Real.pi * (1 / 2 - (p.1 : ℝ))⟩

/-- The imaginary part of the logarithmic coordinate lies between `-π / 2` and `π / 2`. -/
theorem polarCoord_im_mem (p : Icc (0 : ℝ) 1 × ℝ) :
    (polarCoord p).im ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  have h0 := p.1.2.1
  have h1 := p.1.2.2
  have hpi := Real.pi_pos
  constructor
  · show -(Real.pi / 2) ≤ Real.pi * (1 / 2 - (p.1 : ℝ))
    nlinarith
  · show Real.pi * (1 / 2 - (p.1 : ℝ)) ≤ Real.pi / 2
    nlinarith

/-- The exponential of the logarithmic coordinate has a non-negative real part. -/
theorem exp_polarCoord_re_nonneg (p : Icc (0 : ℝ) 1 × ℝ) :
    0 ≤ (Complex.exp (polarCoord p)).re := by
  rw [Complex.exp_re]
  exact mul_nonneg (Real.exp_pos _).le (Real.cos_nonneg_of_mem_Icc (polarCoord_im_mem p))

/-- Polar coordinates on the half-plane without the origin: the point `(x, y)` of the strip
goes to the point `e ^ y • (sin (π x), cos (π x))`, the exponential of `y + i π (1 / 2 - x)`. -/
def toPunctured (p : Icc (0 : ℝ) 1 × ℝ) : puncturedHalfPlane :=
  ⟨PuncturedHalfPlane.pt (Complex.exp (polarCoord p)).re (Complex.exp (polarCoord p)).im
      (exp_polarCoord_re_nonneg p), by
    refine PuncturedHalfPlane.ne_zero_of_val ?_
    by_contra hc
    rw [not_or, not_not, not_not, PuncturedHalfPlane.pt_val_zero,
      PuncturedHalfPlane.pt_val_one] at hc
    exact Complex.exp_ne_zero (polarCoord p) (Complex.ext hc.1 hc.2)⟩

/-- The first coordinate of the image of a point of the strip. -/
theorem toPunctured_val_zero (p : Icc (0 : ℝ) 1 × ℝ) :
    (toPunctured p).1.val 0 = (Complex.exp (polarCoord p)).re :=
  PuncturedHalfPlane.pt_val_zero _ _ (exp_polarCoord_re_nonneg p)

/-- The second coordinate of the image of a point of the strip. -/
theorem toPunctured_val_one (p : Icc (0 : ℝ) 1 × ℝ) :
    (toPunctured p).1.val 1 = (Complex.exp (polarCoord p)).im :=
  PuncturedHalfPlane.pt_val_one _ _ (exp_polarCoord_re_nonneg p)

/-- The image of the point `(x, y)` of the strip is the point
`(e ^ y * sin (π x), e ^ y * cos (π x))`. -/
theorem toPunctured_val (p : Icc (0 : ℝ) 1 × ℝ) :
    (toPunctured p).1.val 0 = Real.exp p.2 * Real.sin (Real.pi * (p.1 : ℝ)) ∧
      (toPunctured p).1.val 1 = Real.exp p.2 * Real.cos (Real.pi * (p.1 : ℝ)) := by
  have h : (polarCoord p).im = Real.pi / 2 - Real.pi * (p.1 : ℝ) := by
    show Real.pi * (1 / 2 - (p.1 : ℝ)) = _
    ring
  rw [toPunctured_val_zero, toPunctured_val_one, Complex.exp_re, Complex.exp_im, h,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  exact ⟨rfl, rfl⟩

/-- The complex number of the image of a point of the strip is the exponential of its
logarithmic coordinate. -/
theorem toComplex_toPunctured (p : Icc (0 : ℝ) 1 × ℝ) :
    PuncturedHalfPlane.toComplex (toPunctured p) = Complex.exp (polarCoord p) := by
  apply Complex.ext
  · exact toPunctured_val_zero p
  · exact toPunctured_val_one p

/-- The inverse of the polar coordinates: the point `w` of the half-plane without the origin
goes to the point `(1 / 2 - arg w / π, log ‖w‖)` of the strip. -/
def ofPunctured (w : puncturedHalfPlane) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one
      (1 / 2 - (Complex.log (PuncturedHalfPlane.toComplex w)).im / Real.pi),
    (Complex.log (PuncturedHalfPlane.toComplex w)).re)

/-- The first coordinate of the inverse lies in `[0, 1]` before it is projected there. -/
theorem ofPunctured_fst_mem (w : puncturedHalfPlane) :
    1 / 2 - (Complex.log (PuncturedHalfPlane.toComplex w)).im / Real.pi ∈ Icc (0 : ℝ) 1 := by
  have hpi := Real.pi_pos
  have harg : |(PuncturedHalfPlane.toComplex w).arg| ≤ Real.pi / 2 :=
    Complex.abs_arg_le_pi_div_two_iff.2 (PuncturedHalfPlane.toComplex_re_nonneg w)
  rw [Complex.log_im]
  have h1 := (abs_le.1 harg).1
  have h2 := (abs_le.1 harg).2
  constructor
  · rw [sub_nonneg, div_le_iff₀ hpi]
    linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hpi]
    linarith

/-- The inverse of the polar coordinates is a left inverse. -/
theorem ofPunctured_toPunctured (p : Icc (0 : ℝ) 1 × ℝ) : ofPunctured (toPunctured p) = p := by
  have him := polarCoord_im_mem p
  have hpi := Real.pi_pos
  have hlog : Complex.log (PuncturedHalfPlane.toComplex (toPunctured p)) = polarCoord p := by
    rw [toComplex_toPunctured]
    exact Complex.log_exp (by linarith [him.1]) (by linarith [him.2])
  refine Prod.ext ?_ ?_
  · show projIcc 0 1 zero_le_one
      (1 / 2 - (Complex.log (PuncturedHalfPlane.toComplex (toPunctured p))).im / Real.pi) = p.1
    rw [hlog]
    have h : 1 / 2 - (polarCoord p).im / Real.pi = (p.1 : ℝ) := by
      show 1 / 2 - Real.pi * (1 / 2 - (p.1 : ℝ)) / Real.pi = (p.1 : ℝ)
      field_simp
      ring
    rw [h]
    exact projIcc_val zero_le_one p.1
  · show (Complex.log (PuncturedHalfPlane.toComplex (toPunctured p))).re = p.2
    rw [hlog]
    rfl

/-- The inverse of the polar coordinates is a right inverse. -/
theorem toPunctured_ofPunctured (w : puncturedHalfPlane) : toPunctured (ofPunctured w) = w := by
  have hpi := Real.pi_pos
  have hz : polarCoord (ofPunctured w) = Complex.log (PuncturedHalfPlane.toComplex w) := by
    apply Complex.ext
    · rfl
    · show Real.pi * (1 / 2 - ((projIcc 0 1 zero_le_one
          (1 / 2 - (Complex.log (PuncturedHalfPlane.toComplex w)).im / Real.pi) :
            Icc (0 : ℝ) 1) : ℝ)) = _
      rw [projIcc_of_mem zero_le_one (ofPunctured_fst_mem w)]
      show Real.pi * (1 / 2 -
        (1 / 2 - (Complex.log (PuncturedHalfPlane.toComplex w)).im / Real.pi)) = _
      field_simp
      ring
  have hexp : Complex.exp (polarCoord (ofPunctured w)) = PuncturedHalfPlane.toComplex w := by
    rw [hz, Complex.exp_log (PuncturedHalfPlane.toComplex_ne_zero w)]
  refine Subtype.ext (PuncturedHalfPlane.ext_val ?_ ?_)
  · rw [toPunctured_val_zero, hexp]
    rfl
  · rw [toPunctured_val_one, hexp]
    rfl

/-- The two coordinates of the polar coordinates are smooth functions of the two coordinates of
the strip. -/
theorem contDiff_polarFormula :
    ContDiff ℝ ∞ fun q : ℝ × ℝ =>
      (!₂[(Complex.exp ⟨q.2, Real.pi * (1 / 2 - q.1)⟩).re,
        (Complex.exp ⟨q.2, Real.pi * (1 / 2 - q.1)⟩).im] : EuclideanSpace ℝ (Fin 2)) := by
  have hz : ContDiff ℝ ∞ fun q : ℝ × ℝ => (⟨q.2, Real.pi * (1 / 2 - q.1)⟩ : ℂ) := by
    have h : (fun q : ℝ × ℝ => (⟨q.2, Real.pi * (1 / 2 - q.1)⟩ : ℂ)) =
        fun q : ℝ × ℝ => Complex.equivRealProdCLM.symm (q.2, Real.pi * (1 / 2 - q.1)) := by
      funext q
      apply Complex.ext <;> simp
    rw [h]
    exact Complex.equivRealProdCLM.symm.contDiff.comp (by fun_prop)
  have he : ContDiff ℝ ∞ fun q : ℝ × ℝ => Complex.exp ⟨q.2, Real.pi * (1 / 2 - q.1)⟩ :=
    Complex.contDiff_exp.comp hz
  refine contDiff_piLp' 2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.contDiff.comp he
  · exact Complex.imCLM.contDiff.comp he

/-- The polar coordinates are smooth, from the strip charted over the product of the half-line
and the line to the half-plane without the origin. -/
theorem contMDiff_toPunctured : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ toPunctured := by
  have hcoord : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      fun p : Icc (0 : ℝ) 1 × ℝ => ((p.1 : ℝ), p.2) :=
    (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd
  have hval : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : Icc (0 : ℝ) 1 × ℝ => ((toPunctured p : EuclideanHalfSpace 2)).val := by
    refine (contDiff_polarFormula.comp_contMDiff hcoord).congr fun p => ?_
    ext i
    fin_cases i
    · exact toPunctured_val_zero p
    · exact toPunctured_val_one p
  intro p
  exact PuncturedHalfPlane.contMDiffWithinAt_of_coe (contMDiff_halfPlane_of_val hval p)

/-- The inverse of the polar coordinates is smooth: the complex logarithm is smooth on the plane
slit along the negative real axis, which contains the half-plane without the origin. -/
theorem contMDiff_ofPunctured : ContMDiff (𝓡∂ 2) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ ofPunctured := by
  have hval : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun w : puncturedHalfPlane => w.1.val :=
    (ModelWithCorners.contMDiff (𝓡∂ 2)).comp contMDiff_subtype_val
  have hlin : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => (⟨v 0, v 1⟩ : ℂ) := by
    have h : (fun v : EuclideanSpace ℝ (Fin 2) => (⟨v 0, v 1⟩ : ℂ)) =
        fun v : EuclideanSpace ℝ (Fin 2) => Complex.equivRealProdCLM.symm (v 0, v 1) := by
      funext v
      apply Complex.ext <;> simp
    rw [h]
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_piLp_apply 2).prodMk (contDiff_piLp_apply 2))
  have hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ PuncturedHalfPlane.toComplex :=
    hlin.comp_contMDiff hval
  have hlogOn : ContDiffOn ℝ ∞ Complex.log Complex.slitPlane := fun z hz =>
    ((Complex.contDiffAt_log hz).restrict_scalars ℝ).contDiffWithinAt
  have hlog : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞
      fun w : puncturedHalfPlane => Complex.log (PuncturedHalfPlane.toComplex w) :=
    hlogOn.contMDiffOn.comp_contMDiff hz PuncturedHalfPlane.toComplex_mem_slitPlane
  have hre : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      fun w : puncturedHalfPlane => (Complex.log (PuncturedHalfPlane.toComplex w)).re :=
    Complex.reCLM.contDiff.comp_contMDiff hlog
  have haff : ContDiff ℝ ∞ fun t : ℝ => 1 / 2 - t / Real.pi := by fun_prop
  have him : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun w : puncturedHalfPlane =>
      1 / 2 - (Complex.log (PuncturedHalfPlane.toComplex w)).im / Real.pi :=
    haff.comp_contMDiff (Complex.imCLM.contDiff.comp_contMDiff hlog)
  have hproj : ContMDiff (𝓡∂ 2) (𝓡∂ 1) ∞ fun w : puncturedHalfPlane =>
      projIcc (0 : ℝ) 1 zero_le_one
        (1 / 2 - (Complex.log (PuncturedHalfPlane.toComplex w)).im / Real.pi) :=
    contMDiffOn_projIcc.comp_contMDiff him ofPunctured_fst_mem
  exact hproj.prodMk hre

/-- **The strip is the half-plane without the origin**: the polar coordinates
`(x, y) ↦ e ^ y • (sin (π x), cos (π x))` are a diffeomorphism from the strip `[0, 1] × ℝ`,
charted over the product of the half-line and the line, onto the closed half-plane without the
origin, charted over the half-plane. -/
def puncturedDiffeomorph :
    (Icc (0 : ℝ) 1 × ℝ) ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ puncturedHalfPlane where
  toFun := toPunctured
  invFun := ofPunctured
  left_inv := ofPunctured_toPunctured
  right_inv := toPunctured_ofPunctured
  contMDiff_toFun := contMDiff_toPunctured
  contMDiff_invFun := contMDiff_ofPunctured

/-- The diffeomorphism of the strip onto the half-plane without the origin is the polar
coordinates. -/
theorem puncturedDiffeomorph_apply (p : Icc (0 : ℝ) 1 × ℝ) :
    puncturedDiffeomorph p = toPunctured p :=
  rfl

/-- The polar coordinates carry the orientation of the bigon to a given orientation of the
half-plane without the origin or to its opposite: the strip is connected. -/
theorem preserves_puncturedDiffeomorph_or
    (o' : Manifold.Orientation (𝓡∂ 2) puncturedHalfPlane) :
    orientation.Preserves o' puncturedDiffeomorph ∨
      orientation.Preserves (-o') puncturedDiffeomorph :=
  Manifold.Orientation.preserves_or_neg_of_diffeomorph orientation o' puncturedDiffeomorph

end Bigon

end Skein
