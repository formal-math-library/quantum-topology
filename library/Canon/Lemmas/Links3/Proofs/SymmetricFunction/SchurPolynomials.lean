import Canon.Lemmas.SymmetricFunction.HomogeneousPolynomials
import Canon.Lemmas.TopologicalVertex.LittlewoodRichardson

/-!
# Schur polynomials and Schur functions

The Schur polynomial of a sequence of natural numbers (`TopologicalVertex.schurPoly`) is, for the
sequence of the rows of a Young diagram, the official Schur function of the diagram in finitely many
variables. For any other sequence it is zero or one of these up to a sign.
-/

noncomputable section

open Finset MvPolynomial JacobiTrudi

namespace Published3.Links.SchurPolynomials

variable (C : Type*) [CommRing C] {n : ℕ}

/-- The value of a symmetric function in `n` variables: the function `h_k` becomes the complete
homogeneous symmetric polynomial of degree `k`. -/
def inVariables (n : ℕ) : MvPolynomial ℕ C →ₐ[C] MvPolynomial (Fin n) C :=
  aeval fun m => hsymm (Fin n) C (m + 1)

/-- **Schur polynomials.** The Schur polynomial of the rows of a Young diagram with at most `n` rows
is the official Schur function of the diagram in `n` variables. This gives the Schur polynomials of
all sequences: a permutation of the numbers `α i - i` changes the Schur polynomial by its sign, and
the Schur polynomial is zero when two of these numbers are equal. -/
theorem schurPoly_agreement (n : ℕ) :
    (∀ μ : YoungDiagram, μ.colLen 0 ≤ n →
      TopologicalVertex.schurPoly C (fun i : Fin n => μ.rowLen i) =
        inVariables C n (SymmetricFunction.schur C μ)) ∧
    (∀ (α β : Fin n → ℕ) (σ : Equiv.Perm (Fin n)),
      (∀ i, (β i : ℤ) - (i : ℕ) = α (σ i) - (σ i : ℕ)) →
      TopologicalVertex.schurPoly C β =
        (Equiv.Perm.sign σ : ℤ) • TopologicalVertex.schurPoly C α) ∧
    ∀ α : Fin n → ℕ, ¬ Function.Injective (fun i => (α i : ℤ) - (i : ℕ)) →
      TopologicalVertex.schurPoly C α = 0 := by
  refine ⟨fun μ hμ => ?_, fun α β σ h => ?_, fun α h => ?_⟩
  · rw [← TopologicalVertex.toVariables_schur μ hμ]
    refine DFunLike.congr_fun (MvPolynomial.ringHom_ext (fun r => ?_) fun m => ?_)
      (SymmetricFunction.schur C μ)
      (f := TopologicalVertex.toVariables C n) (g := (inVariables C n : _ →+* _))
    · simp [TopologicalVertex.toVariables, inVariables]
    · simp [TopologicalVertex.toVariables, inVariables, completeHom_X_eq_hsymm]
  · have e : (Matrix.of fun i j : Fin n => extend (completeHom (X : Fin n → MvPolynomial (Fin n) C))
        ((β i : ℤ) - (i : ℕ) + (j : ℕ))) = (Matrix.of fun i j : Fin n =>
          extend (completeHom X) ((α i : ℤ) - (i : ℕ) + (j : ℕ))).submatrix σ id := by
      ext1 i j
      simp [h i]
    rw [TopologicalVertex.schurPoly, TopologicalVertex.schurPoly, jtDet, e, Matrix.det_permute,
      zsmul_eq_mul]
    rfl
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.1 h
    exact jtDet_eq_zero_of_eq _ α hne hij

end Published3.Links.SchurPolynomials
