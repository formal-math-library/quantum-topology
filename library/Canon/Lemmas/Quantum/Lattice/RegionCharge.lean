/-
The charge of a region as the charge operator of a finite volume.
-/
import Canon.Quantum.Lattice.KuboHall

/-!
# The charge of a region as an operator of a volume

The charge `Q_X` of a finite set `X` of sites is the image of the charge operator
`∑ j ∈ X, 1 ⊗ Q j ⊗ 1` of every finite volume that contains `X`
(`Quantum.Lattice.regionCharge_eq_apply`).
-/

namespace Quantum.Lattice

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}

/-- **The charge of a region is the charge operator of a volume**: in the algebra of every finite
volume `Λ` that contains `X` it is the sum over the sites `j` of `X` of the operators that act as
`Q j` at `j` and as the identity at the other sites. -/
theorem regionCharge_eq_apply (hι : IsQuasiLocalAlgebra d ι) (Q : ∀ j : V, VolumeOp d {j})
    {X Λ : Finset V} (h : X ⊆ Λ) : regionCharge hι Q X =
      ι Λ (∑ j : X, includeOp (Finset.singleton_subset_iff.2 (h j.2)) (Q j)) := by
  rw [map_sum, regionCharge, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun j _ => (hι.apply_includeOp _ _).symm

end Quantum.Lattice
