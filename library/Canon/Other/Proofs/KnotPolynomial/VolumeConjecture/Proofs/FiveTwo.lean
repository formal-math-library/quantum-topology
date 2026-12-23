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
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Asymptotics
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FiveTwo.Volume

/-!
# The volume conjecture for the knot `5₂`
-/

noncomputable section

open Filter Topology Real

namespace Canon.KnotPolynomial

/-- The volume conjecture holds for the knot `5₂`.

Route: the source only reports the result, as due to Kashaev and Yokota; the proof follows
their saddle point method as made rigorous by Ohtsuki. Up to conjugation the Kashaev invariant is
Kashaev's double sum of quantum factorials (`FiveTwo.norm_reducedColoredJonesValue`), which the
quantum dilogarithm interpolates and which is an integral up to a small error
(`FiveTwo.eventually_norm_sum_sub_integral_le`); the integral through the saddle grows like the
value of the potential there (`FiveTwo.exists_tendsto_rectangleIntegral`,
`FiveTwo.eventually_ne_zero_and_tendsto_log_kashaevInvariant`). Departures: the sum becomes an
integral by moving contours, not by Poisson summation, and the hyperbolic structure is built by
hand: checked moves on triangulations give three ideal tetrahedra
(`FiveTwo.nonempty_compl_homeomorph_gluing`) whose volume is `2π` times the real part of the
saddle value
(`FiveTwo.IsSaddle.hasHyperbolicVolume_gluing`). -/
theorem volume_conjecture_fiveTwo_proved (K : Knot) (hK : K.IsFiveTwo) :
    ∃ v : ℝ, HasHyperbolicVolume ↥(K.1.sphereImage)ᶜ v ∧
      ∀ (n : ℕ) (w : BraidWord (n + 1)), w.closureDiagram.Represents K.1 →
        Tendsto (fun N : ℕ => 2 * π * log ‖w.kashaevInvariant N‖ / N) atTop (𝓝 v) := by
  obtain ⟨t₀, u₀, hs⟩ := FiveTwo.exists_saddle
  obtain ⟨e⟩ :=
    FiveTwo.nonempty_compl_homeomorph_gluing hK (Complex.exp (-(π * Complex.I * t₀)))
  exact ⟨_, hs.hasHyperbolicVolume_gluing.congr e.symm, fun _ _ hw =>
    (FiveTwo.eventually_ne_zero_and_tendsto_log_kashaevInvariant hs hK hw).2⟩

end Canon.KnotPolynomial

end
