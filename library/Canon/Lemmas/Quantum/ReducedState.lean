import Canon.Quantum.Entropy

/-!
# The reduced state of a vector as a Gram matrix of amplitudes

The reduced state of a vector on a set `A` of sites is the Gram matrix of the rows of its table of
amplitudes, the rows indexed by the configurations on `A` and the columns by those outside. It is
therefore Hermitian, and its entropy is a sum over its eigenvalues.

## Main results

* `Quantum.reducedState_eq_sum`: the entries of the reduced state.
* `Quantum.reducedState_isHermitian`: it is Hermitian.
* `Quantum.vonNeumannEntropy_reducedState_eq_sum`: its entropy as a sum over its eigenvalues.
-/

open scoped ComplexConjugate

namespace Quantum

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] (A : Finset X) (ψ : EuclideanSpace ℂ (∀ x, L x))

/-- The entry of the reduced state at `(a, b)` is the sum over the configurations `z` outside `A`
of the amplitude at `(a, z)` times the conjugate of the amplitude at `(b, z)`. -/
theorem reducedState_eq_sum (a b : ∀ i : A, L i) :
    reducedState A ψ a b = ∑ z : ∀ i : {x // x ∉ A}, L i,
      ψ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (a, z)) *
        conj (ψ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (b, z))) := by
  have h : (Matrix.toEuclideanCLM (𝕜 := ℂ)).symm (InnerProductSpace.rankOne ℂ ψ ψ) =
      Matrix.vecMulVec ψ.ofLp (star ψ.ofLp) := by
    rw [StarAlgEquiv.symm_apply_eq]
    ext v i
    simp only [InnerProductSpace.rankOne_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Matrix.vecMulVec_apply, Pi.star_apply, RCLike.star_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp [reducedState, partialTraceOut, h, Matrix.vecMulVec_apply]

/-- The reduced state of a vector is Hermitian. -/
theorem reducedState_isHermitian : (reducedState A ψ).IsHermitian := by
  ext a b
  simp [Matrix.conjTranspose_apply, reducedState_eq_sum, mul_comm]

/-- The entropy of the reduced state is the sum of `-p log p` over its eigenvalues. -/
theorem vonNeumannEntropy_reducedState_eq_sum :
    vonNeumannEntropy (reducedState A ψ) =
      ∑ i, Real.negMulLog ((reducedState_isHermitian A ψ).eigenvalues i) :=
  dif_pos _

end Quantum
