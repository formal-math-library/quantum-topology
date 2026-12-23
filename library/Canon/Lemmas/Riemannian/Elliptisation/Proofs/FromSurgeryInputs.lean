/-
Elliptisation and the Poincaré conjecture from the inputs of the surgery.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Proofs.Extinct
import Canon.Lemmas.Riemannian.Surgery.Existence.Proofs.Horizon

/-!
# Elliptisation from the inputs of Ricci flow with surgery

Flows with surgery run up to every horizon once blow-up sequences have canonical neighbourhoods
at their points.  Their extinction gives elliptisation and the Poincaré conjecture.

* `Riemannian.Extinct.poincare_and_elliptisation_of_inputs`.
-/

open Bundle Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Riemannian.Extinct

open Coord (Space)
open Surgery
open Global (scal)

/-- **Elliptisation and the Poincaré conjecture from the inputs of the surgery.** -/
theorem poincare_and_elliptisation_of_inputs
    (hcore : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∃ C' > (0 : ℝ), ∀ C > C',
      ∀ Q : BlowUpSequence.{0} ε C κ, ∀ᶠ k in atTop,
        IsCanonicalAt ((Q.S k).metric (Q.S k).finish) (ε / 2) C' (Q.x k))
    (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (hM : Manifold.IsOrientableB (𝓡 3) M) (x : M) (hx : Finite (FundamentalGroup M x)) :
    IsSphericalSpaceForm 3 M ∧ (SimplyConnectedSpace M →
      Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  poincare_and_elliptisation_of_surgery
    (fun _ _ _ hg _ hT => canFlowTo_of_blowUp hcore hg hT)
    M hM x hx

end Riemannian.Extinct

end
