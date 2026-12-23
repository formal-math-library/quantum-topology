/-
The volume asymptotics of quantum 6j-symbols in powers of the square root of the parameter.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Volume
import Canon.Lemmas.QuantumGroup.SixJ.HyperbolicGrowthTotal

/-!
# The volume asymptotics in powers of `t = q^{1/2}`

The quantum `6j`-symbol is a function of `t`, with `t² = q`, so its lowest Laurent coefficient at the
root of unity can be taken in powers of `q - e^{2πi/n}` or of `t - e^{πi/n}`.  For a hyperbolic tuple
the first value is twice the second for all large `n`, and both grow like the volume.

## Main results

* `QuantumGroup.tendsto_log_sixJHalfRootAbs`.
-/

open Filter Real UpperHalfSpace
open scoped Topology

namespace QuantumGroup

/-- **The volume asymptotics of quantum `6j`-symbols, in powers of `t`.**  Let `θ` be of hyperbolic
type with the truncated tetrahedron `T` and let `bⁿ` be admissible 6-tuples of half-integers with
`bⁿᵢ / n → θᵢ`.  The value `|ev_n(bⁿ)| = |cₙ(S)| ∏ |cₙ(Δ²)|^{1/2}`, with `cₙ` the lowest Laurent
coefficient in powers of `t - e^{πi/n}`, is not zero for large `n`, and `(2π/n) log |ev_n(bⁿ)|` tends
to twice the volume of `T`. -/
theorem tendsto_log_sixJHalfRootAbs {θ : Fin 6 → ℝ} (hθ : IsHyperbolicAngleTuple θ)
    {T : TruncatedTetrahedron} (hT : IsHyperidealAngleTuple θ T) {b : ℕ → Fin 6 → ℚ}
    (hadm : ∀ n, 2 ≤ n → IsAdmissibleSpinTuple (b n))
    (hlim : ∀ i, Tendsto (fun n : ℕ => (b n i : ℝ) / n) atTop (𝓝 (θ i))) :
    (∀ᶠ n : ℕ in atTop, sixJHalfRootAbs n (b n) ≠ 0) ∧
    Tendsto (fun n : ℕ => 2 * π / n * log (sixJHalfRootAbs n (b n))) atTop (𝓝 (2 * T.volume)) := by
  obtain ⟨he, hl⟩ := eventually_sixJLeadingAbs_eq_and_tendsto hθ hadm hlim
  rw [← T.volume_eq_sixjTotal hT] at hl
  refine ⟨he.mono fun n h => h.1.ne', ?_⟩
  have h0 : Tendsto (fun n : ℕ => 2 * π / n * log 2) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (2 * π)).mul_const (log 2)
  rw [← sub_zero (2 * T.volume)]
  refine (hl.sub h0).congr' (he.mono fun n h => ?_)
  rw [h.2, log_mul two_ne_zero h.1.ne']
  ring

end QuantumGroup
