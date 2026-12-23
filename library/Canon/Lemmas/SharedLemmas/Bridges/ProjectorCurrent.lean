import Canon.Lemmas.Quantum.CommutingProjector.Setting
import Canon.Quantum.Lattice.KuboHall

/-!
# The current of commuting projections and the boundary current

The lemmas on commuting projections write the current of a term through the line `c = 0` of a
coordinate `c` as `Quantum.CommutingProjector.current`. The official notion is
`Quantum.Lattice.boundaryCurrent`, the current through the boundary of any region, which is
declared for the embeddings of a quasi-local algebra only. There the two agree: the old current at
`c` is the official one at the region `0 ≤ c`, and the official one at a region `S` is the old one
at every coordinate that is nonnegative exactly on `S`.
-/

namespace SharedLemmas

open Quantum.CommutingProjector Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} (hι : IsQuasiLocalAlgebra d ι)
  (Φ : ∀ X : Finset V, VolumeOp d X) (q : ∀ j : V, VolumeOp d {j}) (Z : Finset V)

/-- The current of a term at a coordinate `c` is its current through the boundary of the region
`0 ≤ c`. -/
theorem current_eq_boundaryCurrent (c : V → ℤ) :
    current ι Φ q c Z = boundaryCurrent hι Φ q {x | 0 ≤ c x} Z := by
  simp [boundaryCurrent, current, regionCharge, CommutingProjector.chargeSum]

/-- The current of a term through the boundary of a region `S` is its current at any coordinate
that on the sites of the term is nonnegative exactly in `S`. -/
theorem boundaryCurrent_eq_current {S : Set V} {c : V → ℤ} (hc : ∀ x ∈ Z, x ∈ S ↔ 0 ≤ c x) :
    boundaryCurrent hι Φ q S Z = current ι Φ q c Z := by
  classical
  have hS : ∀ i : DecidablePred (· ∈ S), @Finset.filter V _ i Z = Z.filter fun x => 0 ≤ c x :=
    fun i => by ext x; simp +contextual [hc]
  simp only [boundaryCurrent, current, regionCharge, CommutingProjector.chargeSum, hS]

/-- Every current through the boundary of a region is the current at a coordinate: the one that is
`0` in the region and `-1` outside. -/
theorem boundaryCurrent_eq_current_indicator (S : Set V) :
    boundaryCurrent hι Φ q S Z = current ι Φ q (fun x => -Sᶜ.indicator 1 x) Z :=
  boundaryCurrent_eq_current hι Φ q Z fun x _ => by
    by_cases hx : x ∈ S <;> simp [hx]

end SharedLemmas
