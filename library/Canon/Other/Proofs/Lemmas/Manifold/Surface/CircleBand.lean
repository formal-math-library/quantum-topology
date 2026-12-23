import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Skein.Torus.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Bands around circles in the plane

The round circle of radius `c > 1` about the origin, thickened inwards and outwards, is a
positively oriented band of the plane; its core separates the plane.
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.CircleBand

/-- The radius at height `s` of the band around the circle of radius `c`; it decreases in `s`, so
that the band is positively oriented. -/
def radius (c s : ℝ) : ℝ :=
  c - arctan s / 4

/-- The band around the circle of radius `c`. -/
def band (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (radius c q.2 * cos (2 * π * q.1), radius c q.2 * sin (2 * π * q.1))

lemma radius_mem (c s : ℝ) : radius c s ∈ Ioo (c - π / 8) (c + π / 8) := by
  unfold radius
  constructor <;> linarith [arctan_lt_pi_div_two s, neg_pi_div_two_lt_arctan s]

lemma radius_pos {c : ℝ} (hc : 1 < c) (s : ℝ) : 0 < radius c s := by
  linarith [(radius_mem c s).1, pi_le_four]

lemma contDiff_band (c : ℝ) : ContDiff ℝ ∞ (band c) := by
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => radius c q.2 :=
    contDiff_const.sub ((contDiff_arctan.comp contDiff_snd).div_const 4)
  have hx : ContDiff ℝ ∞ fun q : ℝ × ℝ => 2 * π * q.1 := contDiff_const.mul contDiff_fst
  exact (hr.mul (contDiff_cos.comp hx)).prodMk (hr.mul (contDiff_sin.comp hx))

/-- The derivative of the band at `q`. -/
def bandDeriv (c : ℝ) (q : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  ((-(radius c q.2 * sin (2 * π * q.1) * (2 * π))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(1 / (1 + q.2 ^ 2) / 4) * cos (2 * π * q.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((radius c q.2 * cos (2 * π * q.1) * (2 * π)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (-(1 / (1 + q.2 ^ 2) / 4) * sin (2 * π * q.1)) • ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma hasFDerivAt_band (c : ℝ) (q : ℝ × ℝ) : HasFDerivAt (band c) (bandDeriv c q) q := by
  have hr : HasFDerivAt (fun v : ℝ × ℝ => radius c v.2)
      ((-(1 / (1 + q.2 ^ 2) / 4)) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    (((hasDerivAt_arctan q.2).div_const 4).const_sub c).comp_hasFDerivAt q hasFDerivAt_snd
  have hx : HasFDerivAt (fun v : ℝ × ℝ => 2 * π * v.1)
      ((2 * π) • ContinuousLinearMap.fst ℝ ℝ ℝ) q := hasFDerivAt_fst.const_mul _
  refine ((hr.mul hx.cos).prodMk (hr.mul hx.sin)).congr_fderiv ?_
  ext <;> simp [bandDeriv] <;> ring

lemma det_bandDeriv_pos {c : ℝ} (hc : 1 < c) (q : ℝ × ℝ) :
    0 < LinearMap.det (bandDeriv c q).toLinearMap := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [bandDeriv, LinearMap.toMatrix_apply]
  simp
  have h : 0 < radius c q.2 * (2 * π) * ((1 + q.2 ^ 2)⁻¹ / 4) := by
    have := radius_pos hc q.2
    positivity
  have h' := sin_sq_add_cos_sq (2 * π * q.1)
  nlinarith [h, h']

/-- A point of the band of radius `c` has squared distance from the origin near `c ^ 2`. -/
lemma normSq_band (c : ℝ) (q : ℝ × ℝ) :
    (band c q).1 ^ 2 + (band c q).2 ^ 2 = radius c q.2 ^ 2 := by
  have h := sin_sq_add_cos_sq (2 * π * q.1)
  simp only [band]
  linear_combination radius c q.2 ^ 2 * h

/-- The circle bands are bands. -/
theorem isAnnularBand_band {c : ℝ} (hc : 1 < c) : IsAnnularBand 𝓘(ℝ, ℝ × ℝ) (band c) where
  contMDiff := (contDiff_band c).contMDiff
  periodic x s := by simp [band, mul_add]
  injective_mod p q h := by
    simp only [band, Prod.mk.injEq] at h
    have e : radius c p.2 = radius c q.2 := by
      have h1 := radius_pos hc p.2
      have h2 := radius_pos hc q.2
      have e2 := normSq_band c p
      rw [show band c p = band c q from Prod.ext h.1 h.2, normSq_band c q] at e2
      nlinarith
    have hs : p.2 = q.2 := arctan_injective (by simp only [radius] at e; linarith)
    refine ⟨hs, ?_⟩
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (show Circle.exp (2 * π * q.1) =
        Circle.exp (2 * π * p.1) from Subtype.ext (by
      rw [← e] at h
      have h0 := (radius_pos hc p.2).ne'
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im,
        (mul_left_cancel₀ h0 h.1), (mul_left_cancel₀ h0 h.2)]))
    exact ⟨m, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩
  bijective_mfderiv q := by
    rw [mfderiv_eq_fderiv, (hasFDerivAt_band c q).fderiv]
    exact (Module.End.isUnit_iff (bandDeriv c q).toLinearMap).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 (det_bandDeriv_pos hc q).ne'.isUnit)

/-- The circle bands are positively oriented. -/
theorem isOrientationPreserving_band {c : ℝ} (hc : 1 < c) :
    IsOrientationPreserving Skein.Torus.planeManifoldOrientation
      Skein.Torus.planeManifoldOrientation (band c) := fun q => by
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (band c) q).toLinearMap
    Skein.Torus.planeOrientation Skein.Torus.planeOrientation
  rw [show differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (band c) q = bandDeriv c q from
    (mfderiv_eq_fderiv (𝕜 := ℝ)).trans (hasFDerivAt_band c q).fderiv]
  exact (preservesOrientation_self_iff_det_pos _ _).2 (det_bandDeriv_pos hc q)

/-- A circle separates the plane. -/
theorem not_isPreconnected_compl_core {c : ℝ} (hc : 1 < c) :
    ¬ IsPreconnected (range fun x : ℝ => band c (x, 0))ᶜ := by
  intro h
  have hr : radius c 0 = c := by simp [radius]
  have hin : ((0, 0) : ℝ × ℝ) ∈ (range fun x : ℝ => band c (x, 0))ᶜ := by
    rintro ⟨x, hx⟩
    have e := normSq_band c (x, 0)
    simp only at hx
    rw [hx, hr] at e
    nlinarith
  have hout : ((c + 1, 0) : ℝ × ℝ) ∈ (range fun x : ℝ => band c (x, 0))ᶜ := by
    rintro ⟨x, hx⟩
    have e := normSq_band c (x, 0)
    simp only at hx
    rw [hx, hr] at e
    nlinarith
  obtain ⟨v, hv, e⟩ := h.intermediate_value hin hout
    (f := fun v : ℝ × ℝ => v.1 ^ 2 + v.2 ^ 2) (by fun_prop)
    (show c ^ 2 ∈ Icc _ _ from ⟨by simp; positivity, by simp; nlinarith⟩)
  refine hv ⟨Complex.arg ⟨v.1, v.2⟩ / (2 * π), ?_⟩
  have hn : ‖(⟨v.1, v.2⟩ : ℂ)‖ = c := by
    simp only at e
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, e, sqrt_sq (by linarith)]
  show band c _ = v
  simp only [band, hr, mul_div_cancel₀ _ two_pi_pos.ne']
  refine Prod.ext ?_ ?_
  · show c * cos (Complex.arg _) = v.1
    rw [← hn]; exact Complex.norm_mul_cos_arg _
  · show c * sin (Complex.arg _) = v.2
    rw [← hn]; exact Complex.norm_mul_sin_arg _

end Canon.CircleBand

end
