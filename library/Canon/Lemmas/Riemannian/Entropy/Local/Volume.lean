/-
The volume of a ball from a lower bound of the local entropy.
-/
import Canon.Lemmas.Riemannian.Entropy.Local.UpperBound

/-!
# Volume from a local entropy bound

* `Riemannian.Global.mul_pow_le_volume_ball`: if `|Rm| ≤ r⁻²` on the ball of radius `r` and the
  entropies at the scales up to `r²` of the functions of mass one supported in it are at least
  `-C`, the ball has volume at least `exp (-C - K) rⁿ`, `K` the constant of the upper bound.
-/

open scoped Manifold ContDiff
open Bundle MeasureTheory Set

namespace Riemannian.Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **Volume from a local entropy bound.** -/
theorem mul_pow_le_volume_ball (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) {r C : ℝ} (hr : 0 < r)
    (hRm : ∀ y ∈ Riemannian.ball g x r, curvatureNorm g y ≤ (r ^ 2)⁻¹)
    (hE : ∀ τ ∈ Ioc (0 : ℝ) (r ^ 2), ∀ w : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w →
      tsupport w ⊆ Riemannian.ball g x r →
      ∫ y, w y ^ 2 ∂(Riemannian.volumeMeasure g) = 1 → -C ≤ entropySq g τ w) :
    Real.exp (-C - entropyUpperConst n) * r ^ n ≤
      (Riemannian.volumeMeasure g).real (Riemannian.ball g x r) := by
  obtain ⟨τ, hτ, ψ, hψ, hψB, hψ1, hle⟩ := exists_entropySq_le_log g x r hr hRm
  set μ := Riemannian.volumeMeasure g
  have : IsFiniteMeasure μ := isFiniteMeasure_volumeMeasure g
  have hpos : 0 < μ.real (Riemannian.ball g x r) :=
    ENNReal.toReal_pos (volumeMeasure_pos_of_isOpen g (isOpen_ball g x r)
      ⟨x, mem_ball_self g x hr⟩).ne' (measure_ne_top μ _)
  rw [← le_div_iff₀ (pow_pos hr n)]
  refine (Real.exp_le_exp.2 ?_).trans (Real.exp_log (div_pos hpos (pow_pos hr n))).le
  linarith [(hE τ hτ ψ hψ hψB hψ1).trans hle]

end Riemannian.Global
