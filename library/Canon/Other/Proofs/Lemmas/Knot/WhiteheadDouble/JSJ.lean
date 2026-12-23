import Canon.Other.Proofs.Knot.Sphere.UntwistedDouble
import Canon.Other.Proofs.Lemmas.Knot.TubularNeighbourhood
import Canon.Other.Proofs.Lemmas.Knot.TwoStrandTorusKnot.Transfer
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadPattern
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Lobachevsky
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SatelliteJSJ

/-!
# The volume of a Whitehead double of `T(2, b)`

When the complement of the Whitehead pattern in the open solid torus is hyperbolic, its volume is
the total hyperbolic volume of the complement of an untwisted Whitehead double of `T(2, b)`.

## Main results

* `Canon.Knot.IsUntwistedWhiteheadDouble.hasJSJVolume_compl`
* `Canon.Knot.IsUntwistedWhiteheadDouble.exists_hasSimplicialVolume_compl`
-/

noncomputable section

open Set Real

namespace Canon

/-- The complement of an untwisted Whitehead double of `T(2, b)` has as total hyperbolic volume
that of the complement of the pattern in the open solid torus. -/
theorem Knot.IsUntwistedWhiteheadDouble.hasJSJVolume_compl {b : ℤ} (hb : Odd b) (hb' : 3 ≤ |b|)
    {h : IsCoprime 2 b} {K : Knot} (hK : Knot.IsUntwistedWhiteheadDouble (torusKnot 2 b h) K)
    {v : ℝ} (hv : HasHyperbolicVolume ↥(SolidTorus.openPart \ whiteheadPattern) v) :
    HasJSJVolume ↥(K.1.sphereImage)ᶜ v := by
  obtain ⟨τ, L, ⟨hτ, -⟩, -, hc, hL, hKL⟩ := hK
  obtain ⟨hinj, x, z, g, k, hz, hzg, hzk, hgk⟩ :=
    TwoStrandTorusKnot.peripheral_torusKnot hb hb' h hτ hc
  obtain ⟨ρ, hρ, hρc⟩ := Link.IsKnot.isTameKnot_sphereImage L.2
  have hS : IsSeifertFibred ↥(tubeCore τ)ᶜ := by
    rw [hc]
    exact Link.IsTorusKnot.isSeifertFibred_compl ⟨2, b, h, Link.isIsotopicUnoriented_refl _⟩
  have hclosed : IsClosed whiteheadPattern := by
    rw [whiteheadPattern_eq_range]
    exact (isCompact_range whiteheadCurve.continuous).isClosed
  have hJ := hτ.hasJSJVolume_satellite hclosed isSatellitePattern_whiteheadPattern.subset_openPart
    hρ (hρc.trans hL) hv hS hinj hz hzg hzk hgk
  rw [hρc] at hJ
  obtain ⟨f, -, hf⟩ := hKL.areAmbientIsotopic_sphereImage
  obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image f hf
  exact hJ.congr e.symm

/-- The simplicial volume of that complement is the volume of the complement of the pattern over
that of the regular ideal tetrahedron. -/
theorem Knot.IsUntwistedWhiteheadDouble.exists_hasSimplicialVolume_compl {b : ℤ} (hb : Odd b)
    (hb' : 3 ≤ |b|) {h : IsCoprime 2 b} {K : Knot}
    (hK : Knot.IsUntwistedWhiteheadDouble (torusKnot 2 b h) K)
    {v : ℝ} (hv : HasHyperbolicVolume ↥(SolidTorus.openPart \ whiteheadPattern) v) :
    ∃ s : ℝ, HasSimplicialVolume ↥(K.1.sphereImage)ᶜ s ∧ regularIdealTetrahedronVolume * s = v := by
  have hpos : regularIdealTetrahedronVolume ≠ 0 :=
    mul_ne_zero three_ne_zero
      (lobachevsky_pos (by positivity) (by linarith [pi_pos] : π / 3 < π / 2)).ne'
  have hs : regularIdealTetrahedronVolume * (v / regularIdealTetrahedronVolume) = v :=
    mul_div_cancel₀ v hpos
  refine ⟨_, ?_, hs⟩
  rw [HasSimplicialVolume, hs]
  exact hK.hasJSJVolume_compl hb hb' hv

end Canon

end
