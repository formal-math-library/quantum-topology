import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Growth
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.SixOne.Value

/-!
# The growth of the coloured Jones values of `6₁`

At `exp (2π i / N)` the reduced coloured Jones values of every diagram of `6₁` are eventually
non-zero and grow like the saddle value.

## Main results

* `Canon.SixOne.eventually_ne_zero_and_tendsto_log_reducedColoredJonesValue`
-/

noncomputable section

open Filter Topology

namespace Canon.SixOne

/-- At `exp (2π i / N)` the reduced coloured Jones values of every diagram of `6₁` are eventually
non-zero, and `2π` times their logarithms grow like `N` times `2π` times the real part of the
saddle value. -/
theorem eventually_ne_zero_and_tendsto_log_reducedColoredJonesValue {x₀ y₀ : ℂ}
    (hs : IsSaddle x₀ y₀) {K : Knot} (hK : K.IsSixOne) {D : LinkDiagram} (hD : D.Represents K.1) :
    (∀ᶠ N : ℕ in atTop, D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N) ≠ 0) ∧
      Tendsto (fun N : ℕ => 2 * Real.pi *
          (Real.log ‖D.reducedColoredJonesValue N (2 * Real.pi * Complex.I / N)‖ / N)) atTop
        (𝓝 (2 * Real.pi * (potential x₀ y₀).re)) := by
  obtain ⟨h₀, hlim⟩ := eventually_ne_zero_and_tendsto_log_kashaevSum hs
  refine ⟨?_, ?_⟩
  · filter_upwards [h₀, eventually_gt_atTop 0] with N h hN
    rwa [← norm_ne_zero_iff, norm_reducedColoredJonesValue hK hD hN, norm_ne_zero_iff]
  · refine (hlim.const_mul (2 * Real.pi)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    rw [norm_reducedColoredJonesValue hK hD hN]

end Canon.SixOne

end
