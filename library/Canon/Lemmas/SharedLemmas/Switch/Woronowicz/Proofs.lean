import Canon.Lemmas.SharedLemmas.Switch.Woronowicz.Basis
import Canon.Lemmas.SharedLemmas.Switch.Woronowicz.Haar

/-!
# Woronowicz's theorems on the Haar state and the matrix coefficients

Both theorems for a compact matrix quantum group in Woronowicz's general form. Its fundamental
matrix is conjugate to a unitary one that generates the same `*`-algebra.
-/

noncomputable section

open CStarAlgebra SharedLemmas.Woronowicz

universe u

namespace CompactMatrixQuantumGroup

/-- A nonzero compact matrix quantum group has exactly one Haar state.

Route: the existence is Van Daele's argument rather than Woronowicz's: a limit of means absorbs a
given state (`exists_conv_eq`), a state that absorbs a mean of states absorbs each of them
(`conv_eq_of_average`), and the states are weak-* compact (`exists_forall_conv_eq`). Departure:
invertibility of the transposed corepresentation matrices (`mem_of_mem_adjoin`) takes the place of
the cancellation property. Uniqueness is `eq_of_isHaarState`. -/
theorem existsUnique_isHaarState_switched {A : Type u} [CStarAlgebra A] [Nontrivial A] {n : ℕ}
    {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (hu : IsCompactMatrixQuantumGroup Δ u) :
    ∃! h : A →ₗ[ℂ] ℂ, IsHaarState Δ h := by
  obtain ⟨h, hh⟩ := exists_isHaarState hu
  refine ⟨h.toLinearMap, hh, fun k hk => ?_⟩
  exact congrArg ContinuousLinearMap.toLinearMap (eq_of_isHaarState
    (h := k.mkContinuous 1 fun a => (one_mul ‖a‖).symm ▸ hk.1.norm_apply_le a) hk hh)

/-- The matrix coefficients of the irreducible finite-dimensional unitary corepresentations of a
nonzero compact matrix quantum group form a dense Hopf `*`-subalgebra.

Route: Woronowicz's unitarisation of an invertible corepresentation is `exists_conj_mem_unitary`;
every irreducible one is a compression of one with coefficients in the `*`-algebra of the
fundamental matrix (`mem_generated_of_isIrreducible`); every finite-dimensional one is a sum of
irreducible ones (`mem_matrixCoefficients`); by the orthogonality relations the coefficients of
inequivalent irreducible ones are linearly independent (`linearIndependent_mat`), and counit and
antipode are defined on this basis (`isHopfStarSubalgebra_of_basis`). Departure: the injectivity of
the algebraic tensor square is that of the minimal tensor product (`squareHom_injective`), not the
faithfulness of the Haar state. -/
theorem exists_hopfStarSubalgebra_matrixCoefficients_switched {A : Type u} [CStarAlgebra A]
    [Nontrivial A] {n : ℕ} {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {u : Matrix (Fin n) (Fin n) A}
    (hu : IsCompactMatrixQuantumGroup Δ u) :
    ∃ S : StarSubalgebra ℂ A, (S : Set A) = matrixCoefficients Δ ∧ Dense (S : Set A) ∧
      IsHopfStarSubalgebra Δ S := by
  obtain ⟨h, hh⟩ := exists_isHaarState hu
  obtain ⟨B, C, hBC, hCB, hw⟩ := exists_conj_mem_unitary hh hu.comul_apply hu.isUnit
  let S := StarAlgebra.adjoin ℂ (Set.range fun p : Fin n × Fin n =>
    (B.map (algebraMap ℂ A) * u * C.map (algebraMap ℂ A)) p.1 p.2)
  have hS (i j) : u i j ∈ S := by
    have := conj_mem (M := S.toSubalgebra.toSubmodule) (fun i j => StarAlgebra.subset_adjoin ℂ _
      (Set.mem_range_self (i, j))) C B i j
    rwa [conj_conj hCB] at this
  have hle : StarAlgebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => u p.1 p.2) ≤ S :=
    StarAlgebra.adjoin_le (Set.range_subset_iff.2 fun p => hS p.1 p.2)
  let G : CompactMatrixQuantumGroup n :=
    { carrier := A
      fund := _
      fund_mem_unitary := hw
      isUnit_transpose := isUnit_transpose_conj hBC hCB hu.isUnit_transpose
      dense_adjoin := hu.dense_adjoin.mono hle
      comul := Δ
      comul_fund := comul_conj hu.comul_apply hCB }
  exact ⟨generated G, coe_generated (G := G) hh, G.dense_adjoin,
    isHopfStarSubalgebra_generated (G := G) hh⟩

end CompactMatrixQuantumGroup
