/-
The late end of the surface of a disc is not resonant.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Field
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeHessian

/-!
# The late end of the surface of a disc

Near the short orbit the sheets of a holomorphic disc decay at the rate `2 π / T`. If there are less
than `T` sheets, this rate is no resonance of the orbit.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.isNonresonant`
-/

open SeibergWitten.VortexEnd
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- **The late end of the surface of a disc** is not resonant if it has less than `T` sheets. -/
theorem PlugField.isNonresonant (F : PlugField o ι a b c thin T L) (hT : 0 < T) {m n : ℕ}
    (hm : m < T) {R : ℝ} {q : Fin m → ℂ → ℂ} (hq : HasRate (2 * π / T) R q n) :
    IsNonresonant F.short.period (F.short.rotation 0 * F.short.period) R q := by
  obtain ⟨k, hk⟩ := F.short_rotation
  refine ⟨2 * π / T, n, by positivity, hq, fun j hj x hx N => mul_ne_add_of_mul_lt
    (by rw [F.short_period]; positivity) ⟨-k, ?_⟩ ?_ hj hx N⟩
  · rw [F.short_period, hk]
    push_cast
    ring
  · rw [F.short_period, mul_one, mul_div_assoc', div_lt_iff₀ hT]
    nlinarith [Real.two_pi_pos]

end SeibergWitten.HeegaardPlug
