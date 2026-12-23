import Canon.Lemmas.Links3.Proofs.Skein.TorusThreaded
import Canon.Lemmas.Links3.Proofs.Skein.Thickening
import Canon.Lemmas.Skein.TorusLinkClass
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CoreExterior
import Canon.Published3.Skein.TorusSlopeLink

/-!
# The framed links given by the curves of the torus

The proofs place a simple closed curve of the torus at the middle height of the thickened torus,
with the framing that points upwards.  The annulus of the published framed link
`Published3.torusSlopeLink p q` lies in one level instead.  Turning the annulus about the curve
takes the one to the other, so both are the same framed link up to isotopy.

## Main results

* `thickeningClass_flatLift_curve`: the links given by the curve of slope `(p, q)` agree.
* `thickeningClass_meridianFlat`: the meridian of the proofs is the link `L_{0,1}`.
-/

open Set
open scoped Manifold

noncomputable section

namespace Published3.Links.TorusSlopeLink

open _root_.Skein _root_.Skein.OtherBridge

/-- **The curves of the torus as framed links.** The curve of slope `(p, q)` with the vertical
framing, carried to the thickened torus over the line and thickened along its framing, is isotopic
to the published framed link `L_{p,q}`. -/
theorem thickeningClass_flatLift_curve {p q : ℤ} (h : IsCoprime p q) :
    thickeningClass (Canon.Skein.Torus.curve 1 p q h).flatLift =
      Quotient.mk _ (torusSlopeLink p q h) := by
  have hflat : (torusSlopeLink p q h).IsFramingOf ((fun x => (x, (0 : ℝ))) '' torusCurve p q) := by
    refine ⟨inferInstance, inferInstance, 1, _,
      Export.isBandFamily_levelCopy (SlopeBand.isBandFamily_band h) 0,
      (SlopeBand.bandSet_level 0).symm, ?_⟩
    ext ⟨x, y⟩
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩
      refine ⟨0, Complex.arg (z : ℂ) / (2 * Real.pi), Eq.trans ?_ hz⟩
      refine Prod.ext ((SlopeBand.band_apply _ _).trans ?_) rfl
      rw [mul_div_cancel₀ _ (by positivity), Circle.exp_arg]
      simp
    · rintro ⟨-, s, hx⟩
      exact ⟨_, ⟨Circle.exp (2 * Real.pi * s), rfl⟩, Eq.trans (by simp [SlopeBand.band_apply]) hx⟩
  obtain ⟨L, hL, hiso⟩ := Export.exists_bandIsotopic_prod_Icc_of_flat hflat (by
    rintro x ⟨z, θ, -, rfl⟩
    exact ⟨trivial, rfl⟩)
  rw [thickeningClass_flatLift, TorusThreaded.range_curve_one, ← FramedLink.ext
    (hL.trans (coe_ofSet_torusCurve_prod_Icc h (by norm_num : (-1 : ℝ) < 1)).symm)]
  exact (Quotient.sound hiso.isotopic).symm

/-- **The meridian.** The meridian curve of the proofs with its vertical framing is the published
framed link `L_{0,1}`, up to isotopy. -/
theorem thickeningClass_meridianFlat :
    thickeningClass Canon.KnotPolynomial.meridianFlat =
      Quotient.mk _ (torusSlopeLink 0 1 isCoprime_one_right) :=
  thickeningClass_flatLift_curve isCoprime_one_right

/-- The annuli that thicken the meridian curve of the proofs along its framing, in the thickened
torus over the line, are isotopic to the published framed link `L_{0,1}`. -/
theorem isotopicB_torusSlopeLink_of_isThickening
    {K : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) ((Circle × Circle) × ℝ)}
    (hK : IsThickening (Canon.KnotPolynomial.meridianFlat.map contMDiff_fromThickening
      fromThickening_injective injective_mfderiv_fromThickening) K) :
    K.IsotopicB (torusSlopeLink 0 1 isCoprime_one_right) :=
  Quotient.exact (s := FramedLink.isotopySetoid _ _)
    (hK.linkClass_eq.symm.trans thickeningClass_meridianFlat)

end Published3.Links.TorusSlopeLink
