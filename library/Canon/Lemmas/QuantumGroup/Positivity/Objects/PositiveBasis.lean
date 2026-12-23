/-
The positive canonical basis from centred decompositions.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Objects.RestrictionData
import Canon.Lemmas.QuantumGroup.Positivity.Objects.LawsProofs
import Canon.Lemmas.QuantumGroup.Positivity.Centred.Pieces
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Relabel

/-!
# From centred decompositions to positivity

If, for every symmetric datum on `Fin n`, every weight has a centred decomposition, then every
symmetric datum on a finite index set has a canonical basis up to signs that contains `1` and the
divided powers and has structure constants in `ℕ[q, q⁻¹]`
(`QuantumGroup.PositivityRoute.exists_positive_basis_of_hasCentredDecomposition`).
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

/-- Centred decompositions of all weights give a positive canonical basis. -/
theorem exists_positive_basis_of_hasCentredDecomposition {I : Type*} [Finite I]
    (C : CartanDatum I) (hC : ∀ i, C.pairing i i = 2)
    (h : ∀ (n : ℕ) (C' : CartanDatum (Fin n)), (∀ i, C'.pairing i i = 2) →
      ∀ ν, HasCentredDecomposition C' ν) :
    ∃ B : Set (LusztigAlgebraB C), LusztigAlgebraB.IsCanonicalBasisUpToSign C B ∧
      ((1 : LusztigAlgebraB C) ∈ B ∧ ∀ (i : I) (n : ℕ),
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) n ∈ B) ∧
      (∀ b ∈ B, ∀ b' ∈ B, ∃ c : B →₀ RatFunc ℚ,
        (b * b' = c.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) ∧
          ∀ c' : B →₀ RatFunc ℚ,
            b * b' = c'.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) → c' = c) ∧
        ∀ b'', c b'' ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) ∧
      (∀ b ∈ B, ∃ d : B × B →₀ RatFunc ℚ,
        (LusztigAlgebraB.comul C b = d.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
              (p.2 : LusztigAlgebraB C)) ∧
          ∀ d' : B × B →₀ RatFunc ℚ, LusztigAlgebraB.comul C b = d'.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
              (p.2 : LusztigAlgebraB C)) →
            d' = d) ∧
        ∀ p, d p ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  have hC' : ∀ i, (comapDatum C e.symm).pairing i i = 2 := fun i => hC _
  obtain ⟨X⟩ := nonempty_indecomposables (operatorLaws (comapDatum C e.symm) hC') (h n _ hC')
  exact (DecompositionData.relabel X.decompositionData).exists_positive_basis

end PositivityRoute

end QuantumGroup
