import Canon.Lemmas.Links3.Proofs.StrandChord.LieWeightSeries
import Canon.Lemmas.StrandChord.LieWeight.ClosedBraid
import Canon.Published3.StrandChord.NuLieWeight

/-!
# The weight of `ν` in the universal enveloping algebra

The proof of the theorem of Le and Murakami computes the weight of `ν`, the inverse of the zigzag of
an associator, with an orthonormal basis of a Lie algebra as an invariant family. This is the
official weight.

## Main result

* `Published3.Links.LieWeight.zigzagSeries_eq`
-/

open StrandChord
open scoped TensorProduct

namespace Published3.Links.LieWeight

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]

/-- The two ways to read the tensor power with one factor agree. -/
theorem oneLeg_eq (x : ⨂[K] _ : Fin 1, UniversalEnvelopingAlgebra K L) :
    oneLeg K L x = PiTensorProduct.subsingletonEquiv (0 : Fin 1) x := by
  refine LinearMap.congr_fun (f := (oneLeg K L).toLinearMap)
    (g := (PiTensorProduct.subsingletonEquiv (0 : Fin 1)).toLinearMap)
    (PiTensorProduct.ext (MultilinearMap.ext fun m => ?_)) x
  exact (oneLeg_tprod K L m).trans (PiTensorProduct.subsingletonEquiv_apply_tprod 0 m).symm

variable {n : ℕ} (B : LinearMap.BilinForm K L) (hB : B.lieInvariant L)
  (b : Module.Basis (Fin n) K L) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)

/-- **The weight of `ν`** is the official one. -/
theorem zigzagSeries_eq
    (hx : Raw.IsInvariantFamily K fun a => UniversalEnvelopingAlgebra.ι K (b a))
    (Φ : CompletedChordAlgebra K (Fin 3)) : zigzagSeries hx Φ = nuLieWeight B hB b hb Φ := by
  ext d
  rw [zigzagSeries, PowerSeries.coeff_map, lieWeightSeries_eq B hB b hb hx, nuLieWeight,
    PowerSeries.coeff_mk]
  exact oneLeg_eq _

end Published3.Links.LieWeight
