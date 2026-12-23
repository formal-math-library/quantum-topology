/-
Lattice vertices in the table of two codes.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.UngluedEnds
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.LatticeMembers

/-!
# Lattice vertices in a table

An isomorphism of two lattice vertices that keeps the parity carries ends to ends, so it fills the
unglued ones.

## Main results

* `LowDimensionalTopology.LatticeData.IsCertificate.fillsEnds`.
-/

open Hyperbolic LowDimensionalTopology.GraphSystems

noncomputable section

namespace LowDimensionalTopology.LatticeData.IsCertificate

universe u

variable {G G' : Type u} {J J' : Type*} [Group G] [Group G'] [Finite J] {D : LatticeData G J}
  {D' : LatticeData G' J'} {ρ : G →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)}
  {ρ' : G' →* (HalfSpaceModel 2 ≃ᵢ HalfSpaceModel 2)} {X : MarkedVertex G} {X' : MarkedVertex G'}

/-- **Two lattice vertices fill their ends.** -/
theorem fillsEnds [Finite J'] (h : D.IsCertificate ρ X.parity.ker)
    (h' : D'.IsCertificate ρ' X'.parity.ker)
    (htf : ∀ g ∈ X.parity.ker, IsOfFinOrder g → g = 1)
    (htf' : ∀ g ∈ X'.parity.ker, IsOfFinOrder g → g = 1) (hm : D.Marks X.ends X.mark)
    (hm' : D'.Marks X'.ends X'.mark) (glued : List ℕ) : FillsEnds X X' glued :=
  fun _ hψ _ he _ => h.exists_actsBy htf htf' h' hm hm' _ (keepsParity_iff.1 hψ) he

end LowDimensionalTopology.LatticeData.IsCertificate
