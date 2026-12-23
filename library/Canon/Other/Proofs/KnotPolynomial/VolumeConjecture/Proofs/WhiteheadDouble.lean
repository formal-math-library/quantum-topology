import Canon.Other.Proofs.Analysis.IrrationalityMeasure
import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.KnotPolynomial.ColoredJones
import Canon.Other.Proofs.KnotPolynomial.KashaevInvariant
import Canon.Other.Proofs.CharacterVariety.GeometricBranch
import Canon.Other.Proofs.Knot.Families.FigureEight
import Canon.Other.Proofs.Knot.ConnectedSum
import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Knot.Families.TwoBridge
import Canon.Other.Proofs.Knot.Sphere.UntwistedDouble
import Canon.Other.Proofs.Manifold.Hyperbolic.DeformedVolume
import Canon.Other.Proofs.Manifold.Hyperbolic.JSJVolume
import Canon.Other.Proofs.Manifold.Hyperbolic.Knot
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.Complement
import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.JSJ
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.WhiteheadDouble.Asymptotics
import Canon.Other.Proofs.Lemmas.KnotPolynomial.WhiteheadDouble.DoubleSum

/-!
# Proof of the volume conjecture for Whitehead doubles of the torus knots `T(2, b)`
-/

noncomputable section

open Filter Topology Real

namespace Canon.KnotPolynomial

/-- The growth rate of the untwisted doubles of `T(2, b)` is their simplicial volume.

Route: cabling writes the coloured Jones polynomials of a double as combinations of those of the
companion in odd colours with coefficients of the clasp
(`Knot.IsUntwistedWhiteheadDouble.exists_coloredJones_eq_sum`), those of the companion are given
by Morton's formula (`TorusKnotJones.coloredJones_eq_mortonSum`), and at `exp (2 π i / N)` the
sums have the growth rate `8 Λ(π/4)`
(`WhiteheadDouble.eventually_ne_zero_and_tendsto_log_of_represents`). A torus about the companion
is the torus decomposition of the complement, into a Seifert fibred piece and the complement of
the Whitehead link (`IsTube.hasJSJVolume_satellite`), which has volume `8 Λ(π/4)`
(`WhiteheadOctagon.hasHyperbolicVolume_openPart_diff_whiteheadPattern`). Departures: the clasp
coefficients are found from quantum traces and their sums bounded directly; the geometry of the
Whitehead link is proved from glued ideal tetrahedra and a checked triangulation instead of
quoted; the simplicial volume is read through the decomposition, as defined. -/
theorem volume_conjecture_whiteheadDouble_torusKnot_proved (b : ℤ) (hb : Odd b) (hb' : 3 ≤ |b|)
    (h : IsCoprime 2 b) (K : Knot)
    (hK : Knot.IsUntwistedWhiteheadDouble (torusKnot 2 b h) K) :
    ∃ s : ℝ, HasSimplicialVolume ↥(K.1.sphereImage)ᶜ s ∧
      ∀ D : LinkDiagram, D.Represents K.1 →
        (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * π * Complex.I / N) ≠ 0) ∧
        Tendsto (fun N : ℕ => 2 * π / N * log ‖D.reducedColoredJonesValue N
            (2 * π * Complex.I / N)‖)
          atTop (𝓝 (regularIdealTetrahedronVolume * s)) := by
  obtain ⟨s, hs, hvs⟩ := hK.exists_hasSimplicialVolume_compl hb hb'
    WhiteheadOctagon.hasHyperbolicVolume_openPart_diff_whiteheadPattern
  obtain ⟨Dc, D', σ, hDc, hD', hsum⟩ := hK.exists_coloredJones_eq_sum
  refine ⟨s, hs, fun D hD => ?_⟩
  rw [hvs]
  exact WhiteheadDouble.eventually_ne_zero_and_tendsto_log_of_represents hb hb' h hDc hD' σ hsum hD

end Canon.KnotPolynomial

end
