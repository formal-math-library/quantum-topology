/-
Witten's normalisation of the quantum invariant through the values of Kirby and Melvin.
-/
import Canon.Lemmas.WRT.KirbyMelvinCircle
import Canon.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus
import Canon.WRT.Normalized

/-!
# The quotient by the value of `S¹ × S²`

In the normalisation of Kirby and Melvin the manifold `S¹ × S²` has the value
`1 / (√(2/r) sin(π/r))`, which is not zero.  Hence every value `t` of `τ_r(M)` gives the value
`√(2/r) sin(π/r) * t` of Witten's invariant `Z_r(M) = τ_r(M) / τ_r(S¹ × S²)`.

## Main results

* `WRT.IsKirbyMelvinValue.isWittenValue`: `√(2/r) sin(π/r) * t` is a value of `Z_r(M)` for every
  value `t` of `τ_r(M)`.
-/

open Metric
open scoped Manifold Real

namespace WRT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- Witten's normalisation is `√(2/r) sin(π/r)` times the normalisation of Kirby and Melvin: for
every value `t` of `τ_r(M)` the number `√(2/r) sin(π/r) * t` is a value of
`Z_r(M) = τ_r(M) / τ_r(S¹ × S²)`, as `1 / (√(2/r) sin(π/r))` is a value of `τ_r(S¹ × S²)`. -/
theorem IsKirbyMelvinValue.isWittenValue {r : ℕ} {t : ℂ} (h : IsKirbyMelvinValue r M o t) :
    IsWittenValue r M o (((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) * t) := by
  have hb : ((√(2 / r) * Real.sin (π / r) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sqrt_mul_sin_pos (Nat.le_of_succ_le h.1)).ne'
  refine ⟨t, _, h, ⟨Surface.circleOrientation.prod (Manifold.sphereOrientation 2),
    isKirbyMelvinValue_inv_circle_prod_sphere h.1 _⟩, ?_, ?_⟩
  · rw [Complex.ofReal_inv]
    exact inv_ne_zero hb
  · rw [Complex.ofReal_inv, div_inv_eq_mul, mul_comm]

end WRT
