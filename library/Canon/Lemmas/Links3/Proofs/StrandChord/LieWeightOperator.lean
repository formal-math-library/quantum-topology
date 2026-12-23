import Canon.Lemmas.Links3.Proofs.StrandChord.LieWeightSeries
import Canon.Published3.StrandChord.LieWeightOperator

/-!
# The action of chord diagrams and permutations on a tensor power of a representation

The proofs define the action of formal sums of chord diagrams and permutations of strands on a
tensor power of a representation for an invariant family of elements of the Lie algebra. For an
orthonormal basis with respect to an invariant form this is the official action.

## Main results

* `Published3.Links.LieWeight.weightOperator_eq`
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open StrandChord

namespace Published3.Links.LieWeight

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L] {N : ℕ}
  (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L) (b : Module.Basis (Fin N) K L)
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  {V : Type*} [AddCommGroup V] [Module K V]

/-- **The actions agree.** For the family of an orthonormal basis, the action in the proofs of the
pairs of an invertible formal sum of chord diagrams and a permutation is the official one. -/
theorem weightOperator_eq
    (hx : Raw.IsInvariantFamily K fun a => UniversalEnvelopingAlgebra.ι K (b a))
    (ρ : L →ₗ⁅K⁆ Module.End K V) (n : ℕ) :
    CompletedChordAlgebra.weightOperator (n := n) hx (UniversalEnvelopingAlgebra.lift K ρ) =
      strandLieWeightOperator B hB b hb ρ (Fin n) := by
  ext1 p
  rw [CompletedChordAlgebra.weightOperator_apply, lieWeightSeries_eq B hB b hb hx]
  rfl

end Published3.Links.LieWeight
