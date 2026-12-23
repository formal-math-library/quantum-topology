import Canon.Lemmas.Riemannian.Surgery.Harnack.FlowAlgebra
import Canon.Published3.Riemannian.InverseMetric

/-!
# The Levi-Civita connection of a Ricci flow in coordinates

The proofs about Ricci flow compute with the connection of all metrics of a flow at once: its
components are smooth functions of the time and the position.  Their values are the official
Christoffel symbols of the metric at that time.

## Main results

* `Published3.Links.FlowConnection.leviCivita_eq`
-/

open Riemannian Riemannian.Coord TensorCalc

namespace Published3.Links.FlowConnection

/-- **The connection of a flow.**  At the time `t` and the position `y` the components are those of
the metric `G t`, of the official inverse metric and of the official Christoffel symbols, and the
derivations are the partial derivatives. -/
theorem leviCivita_eq {n : ℕ} (α : FlowData n) (p : α.dom) (i j : Fin n) :
    evalAt p (α.leviCivita.g i j) = α.G p.1.1 p.1.2 (vec i) (vec j) ∧
    evalAt p (α.leviCivita.G i j) = Published3.Riemannian.inverseMetric (α.G p.1.1) p.1.2 i j ∧
    (∀ k, evalAt p (α.leviCivita.Γ i j k) = christoffel (α.G p.1.1) p.1.2 (vec i) (vec j) k) ∧
    ∀ (f : smoothAlgebra α.dom) (F : ℝ → Space n → ℝ), (∀ q : α.dom, evalAt q f = F q.1.1 q.1.2) →
      evalAt p (α.leviCivita.d i f) = fderiv ℝ (F p.1.1) p.1.2 (vec i) :=
  ⟨rfl, rfl, fun _ => rfl, fun _ _ hF => FlowData.evalAt_d hF i p⟩

end Published3.Links.FlowConnection
