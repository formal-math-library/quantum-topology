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
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Asymptotics
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Volume

/-!
# The volume conjecture for the knot `6₁`
-/

noncomputable section

open Filter Topology Real

namespace Canon.KnotPolynomial

/-- The volume conjecture holds for the knot `6₁`.

Route: the source only quotes the result; the proof follows the saddle point method of Ohtsuki and
Yokota. At `exp (2π i / N)` the value is, up to conjugation, a double sum of quantum factorials
(`SixOne.norm_reducedColoredJonesValue`), which the quantum dilogarithm interpolates
(`SixOne.summand_eq`) and which is an integral up to a small error
(`SixOne.exists_norm_rectangleSum_sub_le`); the integral through the saddle grows like the saddle
value (`SixOne.exists_tendsto_rectangleIntegral`,
`SixOne.eventually_ne_zero_and_tendsto_log_reducedColoredJonesValue`). Departures: the sum becomes
an integral by moving contours, not by Poisson summation, and the hyperbolic structure is built by
hand: checked moves on triangulations give four ideal tetrahedra
(`SixOne.nonempty_compl_homeomorph_gluing`) whose volume, through the Bloch–Wigner function, is
`2π` times the real part of the saddle value (`SixOne.IsSaddle.hasHyperbolicVolume_gluing`). -/
theorem volume_conjecture_sixOne_proved (K : Knot) (hK : K.IsSixOne) :
    ∃ v : ℝ, HasHyperbolicVolume ↥(K.1.sphereImage)ᶜ v ∧
      ∀ D : LinkDiagram, D.Represents K.1 →
        Tendsto (fun N : ℕ =>
            2 * π * (log ‖D.reducedColoredJonesValue N (2 * π * Complex.I / N)‖ / N))
          atTop (𝓝 v) := by
  obtain ⟨x₀, y₀, hs⟩ := SixOne.exists_saddle
  obtain ⟨e⟩ := SixOne.nonempty_compl_homeomorph_gluing hK hs.isShape
  exact ⟨_, hs.hasHyperbolicVolume_gluing.congr e.symm, fun _ hD =>
    (SixOne.eventually_ne_zero_and_tendsto_log_reducedColoredJonesValue hs hK hD).2⟩

end Canon.KnotPolynomial

end
