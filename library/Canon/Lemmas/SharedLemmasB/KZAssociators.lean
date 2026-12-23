/-
The Knizhnik–Zamolodchikov associator of a Lie algebra is the weight of the one of chord diagrams.
-/
import Canon.Lemmas.KZAssociator.Eval
import Canon.Lemmas.StrandChord.LieWeight.Braid
import Canon.Lemmas.StrandChord.LieWeight.Closure
import Canon.Lie.KZAssociator

/-!
# The two Knizhnik–Zamolodchikov associators

The library has the associator as a formal sum of chord diagrams on three strands
(`StrandChord.kzAssociator`) and, for a complex Lie algebra with a two-tensor, as a series with
coefficients in the third tensor power of the enveloping algebra (`LieAlgebra.kzAssociator`).  The
second is the weight of the first, for the tensor that the weight puts on a chord.
-/

open scoped TensorProduct

namespace SharedLemmasB

open StrandChord StrandChord.CompletedChordAlgebra UniversalEnvelopingAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {N : ℕ}

/-- The weight of the associator of chord diagrams is the associator of the Lie algebra, for the
tensor `∑ b a ⊗ b a` of the labels of a chord. -/
theorem lieWeightSeries_kzAssociator {b : Fin N → g}
    (hx : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (b a)) :
    lieWeightSeries ℂ hx StrandChord.kzAssociator =
      LieAlgebra.kzAssociator g (∑ a, b a ⊗ₜ[ℂ] b a) := by
  ext d
  have hd := GradedCompletion.component_mem (𝒜 := FreeAlgebra.gradedPart ℂ (Fin 2)) d KZ.phi
  have h := congrArg (PowerSeries.coeff d) (lieWeightSeries_evalChords hx KZ.phi)
  rw [coeff_lieWeightSeries, evalChords, GradedCompletion.component_map, one_smul, one_smul] at h
  rw [LieAlgebra.kzAssociator, KZAssociator.coeff_eval_phi_smul, ← h, StrandChord.kzAssociator,
    coeff_lieWeightSeries, evalChords, GradedCompletion.component_map,
    KZAssociator.lift_smul_of_mem_gradedPart _ _ _ hd, map_smul]

/-- For a basis that is orthonormal for an invariant form the weight exists. -/
theorem exists_lieWeightSeries_kzAssociator (B : LinearMap.BilinForm ℂ g) (hB : B.lieInvariant g)
    (b : Module.Basis (Fin N) ℂ g) (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    ∃ hx : Raw.IsInvariantFamily ℂ fun a => UniversalEnvelopingAlgebra.ι ℂ (b a),
      lieWeightSeries ℂ hx StrandChord.kzAssociator =
        LieAlgebra.kzAssociator g (∑ a, b a ⊗ₜ[ℂ] b a) :=
  ⟨Raw.isInvariantFamily_orthonormal B hB b hb (UniversalEnvelopingAlgebra.ι ℂ),
    lieWeightSeries_kzAssociator _⟩

end SharedLemmasB
