import Canon.Bridge.Proofs.Heegaard.SmoothExistence
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelExists
import Canon.Lemmas.Bordism.UnitaryTQFT3.CylinderNorm
import Canon.Lemmas.Manifold3.GenusBound.Bound
import Canon.Lemmas.Manifold3.TunnelFilling.Splitting
import Canon.Lemmas.Manifold3.TunnelFilling.SystemMove
import Canon.Manifold3.HeegaardGenusBound.Statements
import Canon.Manifold3.HeegaardGenusBound.Proofs.ClosedValue

/-!
# The proof of `BordismB.UnitaryTQFT3.exists_one_sub_log_div_log_le_proved`

## Main results

* `BordismB.ClosedGluingTheory.exists_one_sub_log_div_log_le`: four laws are enough.
* `BordismB.UnitaryTQFT3.exists_one_sub_log_div_log_le_proved`
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace BordismB

/-- **The lower bound from four laws.**  In a theory with naturality, disjoint unions, opposite
orientations and gluing of closed manifolds, with a line at the two-sphere and
`0 < Z(S³) = s < 1`, a closed connected oriented three-manifold with `Z(M) ≠ 0` has Heegaard genus
at least `1 - log |Z(M)| / log s`. -/
theorem ClosedGluingTheory.exists_one_sub_log_div_log_le (Z : ClosedGluingTheory)
    (hS2 : Module.finrank ℂ (Z.H
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        orientation := Manifold.sphereOrientation 2 }) = 1) (s : ℝ)
    (hS3 : Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } = (s : ℂ)) (hs₀ : 0 < s) (hs₁ : s < 1)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (hM : Z.closedValue M ≠ 0) :
    ∃ g : ℕ, Manifold3.smoothHeegaardGenus M.carrier = g ∧
      1 - Real.log ‖Z.closedValue M‖ / Real.log s ≤ g := by
  obtain ⟨g, hg, h⟩ := Z.exists_norm_closedValue_le hS2 s hS3 hs₀ M
  refine ⟨g, hg, ?_⟩
  have hle := Real.log_le_log (norm_pos_iff.2 hM) h
  rw [Real.log_zpow] at hle
  have hdiv : ((1 - (g : ℤ) : ℤ) : ℝ) ≤ Real.log ‖Z.closedValue M‖ / Real.log s :=
    (le_div_iff_of_neg (Real.log_neg hs₀ hs₁)).2 hle
  push_cast at hdiv
  linarith

/-- For a closed connected oriented three-manifold with `Z(M) ≠ 0` a unitary theory gives
`1 - log |Z(M)| / log s ≤ g`.

Route: the source's lower bound is the logarithm of `|Z(M)| ≤ s ^ (1 - g)`, which is
`Manifold3.GenusBound.norm_closedValue_le_of_splitting` for a splitting of least genus
(`Bridge.exists_smoothHeegaardGenus_eq`).  Departure: only the moduli are used, so the axioms are
needed up to phases alone, and the norm of a handlebody comes from cutting
its double (`Manifold3.GenusBound.norm_closedValue_spunDomain`) with gluing of closed manifolds
alone. -/
theorem UnitaryTQFT3.exists_one_sub_log_div_log_le_proved (Z : UnitaryTQFT3)
    (hS2 : Module.finrank ℂ (Z.H
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        orientation := Manifold.sphereOrientation 2 }) = 1) (s : ℝ)
    (hS3 : Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } = (s : ℂ)) (hs₀ : 0 < s) (hs₁ : s < 1)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] (hM : Z.closedValue M ≠ 0) :
    ∃ g : ℕ, Manifold3.smoothHeegaardGenus M.carrier = g ∧
      1 - Real.log ‖Z.closedValue M‖ / Real.log s ≤ g :=
  Z.closedGluing.exists_one_sub_log_div_log_le hS2 s hS3 hs₀ hs₁ M hM

end BordismB

end
