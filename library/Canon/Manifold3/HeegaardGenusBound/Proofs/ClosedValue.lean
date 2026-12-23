import Canon.Bridge.Proofs.Heegaard.SmoothExistence
import Canon.Bridge.Proofs.Heegaard.Tunnel.TunnelExists
import Canon.Lemmas.Bordism.UnitaryTQFT3.CylinderNorm
import Canon.Lemmas.Manifold3.GenusBound.Bound
import Canon.Lemmas.Manifold3.TunnelFilling.Splitting
import Canon.Lemmas.Manifold3.TunnelFilling.SystemMove
import Canon.Manifold3.HeegaardGenusBound.Statements

/-!
# The proof of `BordismB.UnitaryTQFT3.exists_norm_closedValue_le_proved`

## Main results

* `BordismB.ClosedGluingTheory.exists_norm_closedValue_le`: four laws are enough.
* `BordismB.UnitaryTQFT3.exists_norm_closedValue_le_proved`
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace BordismB

/-- **The bound from four laws.**  A theory with naturality, disjoint unions, opposite
orientations and gluing of closed manifolds, with a line at the two-sphere and `0 < Z(S³) = s`,
has `|Z(M)| ≤ s ^ (1 - g)` for every closed connected oriented three-manifold of Heegaard genus
`g`. -/
theorem ClosedGluingTheory.exists_norm_closedValue_le (Z : ClosedGluingTheory)
    (hS2 : Module.finrank ℂ (Z.H
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        orientation := Manifold.sphereOrientation 2 }) = 1) (s : ℝ)
    (hS3 : Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } = (s : ℂ)) (hs₀ : 0 < s)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ g : ℕ, Manifold3.smoothHeegaardGenus M.carrier = g ∧
      ‖Z.closedValue M‖ ≤ s ^ (1 - (g : ℤ)) := by
  obtain ⟨g, hg, H₁, H₂, h⟩ := Bridge.exists_smoothHeegaardGenus_eq M.orientation
  have hn : ‖Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 }‖ = s := by
    rw [hS3, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀]
  exact ⟨g, hg,
    Manifold3.GenusBound.norm_closedValue_le_of_splitting Z hS2 hs₀ hn h⟩

/-- For a closed connected oriented three-manifold with Heegaard genus `g` a unitary theory gives
`|Z(M)| ≤ s ^ (1 - g)`.

Route: the page has no proof; the argument is that of Garoufalidis.  The bound by a given
splitting is `Manifold3.GenusBound.norm_closedValue_le_of_splitting`.
In it `|Z(M)| ≤ ‖Z(H₁)‖ ‖Z(H₂)‖` is the Cauchy–Schwarz inequality after cutting along the surface
(`BordismB.ClosedGluingTheory.exists_hasRegionNorm_of_cut`), and all handlebodies of one genus have one
norm (`Manifold3.GenusBound.hasRegionNorm_of_isSmoothHandlebody`).  The value
`s ^ (1 - g)` of the double of a handlebody, in the sources that of a connected sum of copies of
`S² × S¹`, is `Manifold3.GenusBound.norm_closedValue_spunDomain`: the formula for connected sums is
`Manifold3.GenusBound.norm_closedValue_union`, and the factor `|Z(S² × S¹)| = 1`
is `Manifold3.GenusBound.norm_closedValue_oneHole`.  Departure: only the gluing of closed
manifolds is used, so the norm of the cylinder over `S²` comes from three cuts of `S³`
(`Manifold3.GenusBound.hasRegionNorm_cylinder`) and not from the cylinder axiom.  The existence
of a splitting is `Bridge.exists_smoothHeegaardGenus_eq`. -/
theorem UnitaryTQFT3.exists_norm_closedValue_le_proved (Z : UnitaryTQFT3)
    (hS2 : Module.finrank ℂ (Z.H
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
        orientation := Manifold.sphereOrientation 2 }) = 1) (s : ℝ)
    (hS3 : Z.closedValue
      { carrier := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
        orientation := Manifold.sphereOrientation 3 } = (s : ℂ)) (hs₀ : 0 < s) (_hs₁ : s < 1)
    (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ g : ℕ, Manifold3.smoothHeegaardGenus M.carrier = g ∧
      ‖Z.closedValue M‖ ≤ s ^ (1 - (g : ℤ)) :=
  Z.closedGluing.exists_norm_closedValue_le hS2 s hS3 hs₀ M

end BordismB

end
