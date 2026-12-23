import Canon.Lemmas.Port.Topology.SingularHomology.EulerCover
import Canon.Lemmas.Port.Topology.SingularHomology.EulerGluing

/-!
# The Euler characteristic of embedded discs and annuli

An embedded contractible space has Euler characteristic `1` and an embedded open annulus `0`.

## Main results

* `Port.hasEulerChar_range_annulus`.
* `Port.hasEulerChar_range_of_contractible`.
-/

noncomputable section

open Set Function Topology

namespace Port

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- An embedded product of the circle with the line has Euler characteristic `0`. -/
theorem hasEulerChar_range_annulus {e : Circle × ℝ → X} (he : IsEmbedding e) :
    HasEulerChar ↥(range e) 0 :=
  (hasEulerChar_circle.of_homotopyEquiv (seamHomotopyEquiv Circle).symm).of_homeomorph
    he.toHomeomorph

/-- An embedded contractible space has Euler characteristic `1`. -/
theorem hasEulerChar_range_of_contractible [ContractibleSpace Y] {d : Y → X} (hd : IsEmbedding d) :
    HasEulerChar ↥(range d) 1 :=
  hasEulerChar_of_contractible.of_homeomorph hd.toHomeomorph

end Port

end
