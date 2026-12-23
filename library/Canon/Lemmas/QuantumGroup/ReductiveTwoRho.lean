/-
The sum of the positive roots of a connected reductive group as a combination of the simple
roots in the weight lattice.
-/
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.QuantumInvariant.WeightForm

/-!
# The sum of the positive roots in the weight lattice

For a connected reductive group `G` with weight lattice `Λ` the sum `2ρ` of the positive roots is
the combination `∑ i, (2ρ)_i • α_i` of the simple roots, whose coefficients are those of the sum
of the positive roots of the Cartan datum (`CartanDatum.twoRho`).

* `QuantumGroup.ReductiveDatum.coroot_sum_twoRho_smul_root`: it pairs to `2` with every simple
  coroot.
* `QuantumGroup.ReductiveDatum.sl2_sum_twoRho_smul_root`: for `SL₂`, with weight lattice `ℤ` and
  simple root `2`, it is the weight `2`.
-/

namespace QuantumGroup

namespace ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- The sum of the positive roots pairs to `2` with every simple coroot:
`⟨2ρ, α_j^∨⟩ = 2`. -/
theorem coroot_sum_twoRho_smul_root (G : ReductiveDatum I Λ) (j : I) :
    G.coroot j (∑ i, G.cartan.twoRho i • G.root i) = 2 := by
  have h := G.isFiniteType.toWeight_twoRho_apply j
  rw [CartanDatum.toWeight, Finset.sum_apply] at h
  rw [map_sum, ← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, G.coroot_root, Pi.smul_apply, CartanDatum.simpleRoot]

/-- For `SL₂` the sum of the positive roots is the simple root, the weight `2`. -/
theorem sl2_sum_twoRho_smul_root : ∑ i, sl2.cartan.twoRho i • sl2.root i = 2 :=
  coroot_sum_twoRho_smul_root sl2 0

end ReductiveDatum

end QuantumGroup
