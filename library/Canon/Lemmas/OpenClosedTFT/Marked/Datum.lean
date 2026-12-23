/-
The datum of a marked surface.
-/
import Canon.Lemmas.OpenClosedTFT.Marked.Basic
import Canon.Lemmas.OpenClosedTFT.Boundary.ArcSystem
import Canon.Lemmas.OpenClosedTFT.Data.Euler
import Canon.AlgebraicTopology.EulerCharacteristic

/-!
# The datum of a marked surface

## Main definitions

* `OpenClosedTFT.MarkedSurface.component`: a component, as a subset of the surface.
* `OpenClosedTFT.MarkedSurface.HasDatum M d`: the surface `M` has the datum `d`: the components
  correspond, the free arc from the last point of every interval ends at the first point of its
  successor, the other components of the free boundary are the windows, and every component has
  the Euler characteristic of the datum.
* `OpenClosedTFT.MarkedSurface.HasNamedDatum M d e`: the same, and `e` is the correspondence of the
  components.
-/

open Set

noncomputable section

namespace OpenClosedTFT.MarkedSurface

variable {γ α : Type} (M : MarkedSurface γ α)

/-- A component of a marked surface, as a subset. -/
def component (p : ConnectedComponents M.carrier) : Set M.carrier :=
  ConnectedComponents.mk ⁻¹' {p}

/-- The marked surface has the datum `d`, and `e` says which component is which. -/
abbrev HasNamedDatum (d : SurfaceDatum.{0, 0, 0} γ α) (e : d.Comp ≃ ConnectedComponents M.carrier) :
    Prop :=
  ∃ A : BoundaryArcs M.free α,
    (∀ a, (A.start a : M.carrier) = M.intervalEnd a 0) ∧
    (∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1) ∧
    A.succ = d.succ ∧
    (∀ c z, ConnectedComponents.mk (M.circleEnd c z) = e (d.circ c)) ∧
    (∀ a s, ConnectedComponents.mk (M.intervalEnd a s) = e (d.intv a)) ∧
    ∀ p,
      d.windows p = Nat.card {w : A.Window //
        Continuous.connectedComponentsMap continuous_subtype_val w.1 = e p} ∧
      AlgebraicTopology.eulerCharacteristic (M.component (e p)) = d.eulerChar p

/-- The marked surface has the datum `d`. -/
def HasDatum (d : SurfaceDatum.{0, 0, 0} γ α) : Prop :=
  ∃ e, M.HasNamedDatum d e

end OpenClosedTFT.MarkedSurface
