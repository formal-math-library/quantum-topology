/-
The growth of quantum 6j-symbols for hyperbolic tuples, before the comparison with the volume.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.HyperbolicType
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.Uniqueness
import Canon.Lemmas.QuantumGroup.SixJ.HyperbolicGrowth
import Canon.Lemmas.VolumeConjecture.SixjPhase

/-!
# The growth of `|ev_n|` for a hyperbolic tuple

The signed angles of a `θ` of hyperbolic type have sums below `π` at the vertices, so it
lies in the range of `QuantumGroup.tendsto_log_sixJLeadingAbs_of_isGreatest` and the limit is
twice `VolumeConjecture.sixjTotal` of the signed angles `2π(θᵢ - 1/2)`.  There Racah's sum has a
simple zero and the squares of the triangle coefficients have simple poles, so that lowest
coefficients in powers of `t - e^{πi/n}`, `t² = q`, give half the value of those in powers of
`q - e^{2πi/n}`.

## Main definitions and results

* `UpperHalfSpace.IsHyperbolicAngleTuple.isHyperidealAngles`.
* `QuantumGroup.sixJHalfRootAbs`: `|ev_n|` with lowest coefficients in powers of `t - e^{πi/n}`.
* `QuantumGroup.eventually_sixJLeadingAbs_eq_and_tendsto`: the two values and their growth.
* `QuantumGroup.tendsto_log_sixJLeadingAbs_sixjTotal`.
-/

noncomputable section

open Filter Real UpperHalfSpace VolumeConjecture
open UpperHalfSpace.TruncatedTetrahedron (IsHyperidealAngles isHyperidealAngles_iff)
open scoped Topology

/-- The signed angles of a tuple of hyperbolic type have sums of absolute values below `π` at the
four vertices. -/
theorem UpperHalfSpace.IsHyperbolicAngleTuple.isHyperidealAngles {θ : Fin 6 → ℝ}
    (hθ : IsHyperbolicAngleTuple θ) : IsHyperidealAngles fun i => 2 * π * (θ i - 1 / 2) :=
  (isHyperbolicAngleTuple_iff_isHyperidealAngles.1 hθ).2

namespace QuantumGroup

/-- The value `|c(S)| ∏ |c(Δ²)|^{1/2}` of the `6j`-symbol of `b` at `t = e^{πi/n}`, where `S` is the
alternating sum, `Δ` runs over the four triangle coefficients and `c` is the coefficient of the lowest
term of the Laurent series in powers of `t - e^{πi/n}`. -/
def sixJHalfRootAbs (n : ℕ) (b : Fin 6 → ℚ) : ℝ :=
  let c : (ℂ → ℂ) → ℝ := fun f => ‖meromorphicTrailingCoeffAt f (halfRoot n)‖
  c (racahSumFunction b) * (√(c (triangleSqFunction (b 0) (b 1) (b 2))) *
    √(c (triangleSqFunction (b 0) (b 4) (b 5))) * √(c (triangleSqFunction (b 3) (b 1) (b 5))) *
    √(c (triangleSqFunction (b 3) (b 4) (b 2))))

variable {θ : Fin 6 → ℝ} (hθ : IsHyperbolicAngleTuple θ) {b : ℕ → Fin 6 → ℚ}
  (hadm : ∀ n, 2 ≤ n → IsAdmissibleSpinTuple (b n))
  (hlim : ∀ i, Tendsto (fun n : ℕ => (b n i : ℝ) / n) atTop (𝓝 (θ i)))

include hθ hadm hlim

/-- **The growth of `|ev_n|` for a hyperbolic tuple.**  For all large `n` the value in powers of
`q - e^{2πi/n}` is twice the value in powers of `t - e^{πi/n}`, both are positive, and the rate is
twice `VolumeConjecture.sixjTotal`. -/
theorem eventually_sixJLeadingAbs_eq_and_tendsto :
    (∀ᶠ n : ℕ in atTop, 0 < sixJHalfRootAbs n (b n) ∧
      sixJLeadingAbs n (b n) = 2 * sixJHalfRootAbs n (b n)) ∧
    Tendsto (fun n : ℕ => 2 * π / n * log (sixJLeadingAbs n (b n))) atTop
      (𝓝 (2 * sixjTotal fun i => 2 * π * (θ i - 1 / 2))) := by
  have h := hθ.isHyperidealAngles
  obtain ⟨h1, h2, h3, h4⟩ := isHyperidealAngles_iff.1 h
  have e : ∀ i, |θ i - 1 / 2| * (2 * π) = |2 * π * (θ i - 1 / 2)| := fun i => by
    rw [abs_mul (2 * π), abs_of_pos (by positivity : (0 : ℝ) < 2 * π), mul_comm]
  have triad : ∀ i j k, |2 * π * (θ i - 1 / 2)| + |2 * π * (θ j - 1 / 2)| +
      |2 * π * (θ k - 1 / 2)| < π → IsHyperidealTriad (θ i) (θ j) (θ k) := fun i j k hs => by
    rw [← e, ← e, ← e] at hs
    unfold IsHyperidealTriad
    nlinarith [Real.pi_pos]
  obtain ⟨ho, hl⟩ := tendsto_log_sixJLeadingAbs_of_isGreatest (triad 0 1 2 h1) (triad 0 4 5 h2)
    (triad 3 1 5 (by linarith)) (triad 3 4 2 (by linarith)) hadm hlim rfl rfl
    (isGreatest_quantumSixjExponent h rfl rfl)
  refine ⟨?_, by rwa [sixjTotal, sixjVolumeSum_eq, mul_add]⟩
  filter_upwards [ho,
    (tendsto_log_sqrt_triangleSq (fun n hn => (hadm n hn).1) (hlim 0) (hlim 1) (hlim 2)
      (triad 0 1 2 h1)).1,
    (tendsto_log_sqrt_triangleSq (fun n hn => (hadm n hn).2.1) (hlim 0) (hlim 4) (hlim 5)
      (triad 0 4 5 h2)).1,
    (tendsto_log_sqrt_triangleSq (fun n hn => (hadm n hn).2.2.1) (hlim 3) (hlim 1) (hlim 5)
      (triad 3 1 5 (by linarith))).1,
    (tendsto_log_sqrt_triangleSq (fun n hn => (hadm n hn).2.2.2) (hlim 3) (hlim 4) (hlim 2)
      (triad 3 4 2 (by linarith))).1, eventually_ge_atTop 2]
    with n h ⟨o1, p1⟩ ⟨o2, p2⟩ ⟨o3, p3⟩ ⟨o4, p4⟩ hn
  refine ⟨mul_pos (norm_pos_iff.2 (MeromorphicAt.meromorphicTrailingCoeffAt_ne_zero ?_ ?_))
      (mul_pos (mul_pos (mul_pos p1 p2) p3) p4), sixJLeadingAbs_eq_two_mul (hadm n hn) h o1 o2 o3 o4⟩
  · exact meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [halfRoot, h]; decide)
  · rw [halfRoot, h]; decide

/-- The value of a hyperbolic tuple is not zero for large `n`, and its rate is twice
`VolumeConjecture.sixjTotal`. -/
theorem tendsto_log_sixJLeadingAbs_sixjTotal :
    (∀ᶠ n : ℕ in atTop, sixJLeadingAbs n (b n) ≠ 0) ∧
    Tendsto (fun n : ℕ => 2 * π / n * log (sixJLeadingAbs n (b n))) atTop
      (𝓝 (2 * sixjTotal fun i => 2 * π * (θ i - 1 / 2))) :=
  (eventually_sixJLeadingAbs_eq_and_tendsto hθ hadm hlim).imp_left fun h => h.mono fun _ h =>
    h.2 ▸ mul_ne_zero two_ne_zero h.1.ne'

end QuantumGroup
