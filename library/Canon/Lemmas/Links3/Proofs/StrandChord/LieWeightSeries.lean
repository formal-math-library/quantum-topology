import Canon.Lemmas.Links3.Proofs.StrandChord.LieWeight
import Canon.Lemmas.Links3.StrandChord.LieWeightPull
import Canon.Lemmas.StrandChord.LieWeight.Completed
import Canon.Published3.StrandChord.LieWeightSeries

/-!
# The weight of formal sums of chord diagrams for an invariant family

The weight of formal sums of chord diagrams in the proofs, for a family of elements of an algebra
that represents an orthonormal basis of a Lie algebra, is the image of the official weight with
values in the tensor power of the enveloping algebra, coefficient by coefficient.

## Main results

* `Published3.Links.LieWeight.coeff_lieWeightSeries_eq`
* `Published3.Links.LieWeight.lieWeightSeries_eq`: the two weights are equal for the basis itself.
-/

open StrandChord
open scoped TensorProduct

namespace Published3.Links.LieWeight

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L] {n : ℕ}
  (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L) (b : Module.Basis (Fin n) K L)
  (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
  {A : Type*} [Ring A] [Algebra K A] (φ : UniversalEnvelopingAlgebra K L →ₐ[K] A)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The weight of formal sums** of chord diagrams in the proofs is the image of the official
weight. -/
theorem coeff_lieWeightSeries_eq (X : CompletedChordAlgebra K ι) (d : ℕ) :
    PowerSeries.coeff d
        (CompletedChordAlgebra.lieWeightSeries K (isInvariantFamily B hB b hb φ) X) =
      PiTensorProduct.map (fun _ => φ.toLinearMap)
        (PowerSeries.coeff d (strandLieWeightSeries B hB b hb ι X)) := by
  rw [CompletedChordAlgebra.coeff_lieWeightSeries, lieWeight_eq]
  refine congrArg _ ?_
  rw [strandLieWeightSeries, AlgHom.comp_apply, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]
  rfl

/-- In the enveloping algebra the weight for the family of the basis is the official weight. -/
theorem lieWeightSeries_eq
    (hx : Raw.IsInvariantFamily K fun a => UniversalEnvelopingAlgebra.ι K (b a)) :
    CompletedChordAlgebra.lieWeightSeries K hx = strandLieWeightSeries B hB b hb ι := by
  rw [strandLieWeightSeries, strandLieWeight_eq_lieWeight (Equiv.refl _) hx]
  rfl

end Published3.Links.LieWeight
