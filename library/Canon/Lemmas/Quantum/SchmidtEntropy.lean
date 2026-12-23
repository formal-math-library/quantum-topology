import Canon.Lemmas.Quantum.ReducedState
import Canon.Lemmas.Quantum.SchmidtSum

/-!
# Entropy of a reduced state from its table of amplitudes

The entropy of the reduced state of a unit vector is a sum over the normalised Schmidt spectrum of
its table of amplitudes, and that spectrum does not change when rows and columns of zeros are
added to the table.

## Main results

* `Quantum.schmidtSum_of_embedding`: added rows and columns of zeros do not change the spectrum.
* `Quantum.vonNeumannEntropy_reducedState_eq_schmidtSum`: the entropy as a Schmidt sum.
-/

open Matrix
open scoped ComplexConjugate

namespace Quantum

section Embedding

variable {a b c d : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- A matrix that extends another by zeros, along injections of the rows and of the columns, has
the same normalised spectrum. -/
theorem schmidtSum_of_embedding (K : Matrix a b ℂ) (L : Matrix c d ℂ) {i : a → c} {j : b → d}
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hij : ∀ x y, L (i x) (j y) = K x y)
    (hzero : ∀ u w, L u w ≠ 0 → u ∈ Set.range i ∧ w ∈ Set.range j)
    {f : ℝ → ℝ} (hf : f 0 = 0) : schmidtSum f L = schmidtSum f K := by
  classical
  let P : Matrix c a ℂ := Matrix.of fun u x => if u = i x then 1 else 0
  let Q : Matrix d b ℂ := Matrix.of fun w y => if w = j y then 1 else 0
  have hP : Pᴴ * P = 1 := by
    ext x x'
    simp [P, Matrix.mul_apply, Matrix.one_apply, hi.eq_iff, eq_comm]
  have hQ : Qᴴ * Q = 1 := by
    ext y y'
    simp [Q, Matrix.mul_apply, Matrix.one_apply, hj.eq_iff, eq_comm]
  have hL : L = P * (K * Qᵀ) := by
    ext u w
    simp only [P, Q, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero]
    by_cases hu : u ∈ Set.range i
    · obtain ⟨x, rfl⟩ := hu
      simp only [hi.eq_iff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      by_cases hw : w ∈ Set.range j
      · obtain ⟨y, rfl⟩ := hw
        simp [hj.eq_iff, hij]
      · rw [Finset.sum_eq_zero fun y _ => if_neg fun h => hw ⟨y, h.symm⟩]
        exact by_contra fun h => hw (hzero _ _ h).2
    · rw [Finset.sum_eq_zero fun x _ => if_neg fun h => hu ⟨x, h.symm⟩]
      exact by_contra fun h => hu (hzero _ _ h).1
  rw [hL, schmidtSum_mul_of_fixed P _ (by rw [← Matrix.mul_assoc, hP, Matrix.one_mul]) hf,
    ← schmidtSum_transpose _ hf, Matrix.transpose_mul, Matrix.transpose_transpose,
    schmidtSum_mul_of_fixed Q _ (by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul]) hf,
    schmidtSum_transpose _ hf]

end Embedding

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] (A : Finset X)

/-- The entropy of the reduced state of a unit vector is the sum of `-p log p` over the
normalised Schmidt spectrum of its table of amplitudes. -/
theorem vonNeumannEntropy_reducedState_eq_schmidtSum (ψ : EuclideanSpace ℂ (∀ x, L x))
    (hψ : ‖ψ‖ = 1) :
    vonNeumannEntropy (reducedState A ψ) =
      schmidtSum Real.negMulLog (Matrix.of fun (a : ∀ i : A, L i)
        (z : ∀ i : {x // x ∉ A}, L i) =>
          ψ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (a, z))) := by
  set K : Matrix (∀ i : A, L i) (∀ i : {x // x ∉ A}, L i) ℂ :=
    Matrix.of fun a z => ψ.ofLp ((Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm (a, z))
  have hK : reducedState A ψ = K * Kᴴ := Matrix.ext fun a b => by
    simp [reducedState_eq_sum, K, Matrix.mul_apply]
  have h := isHermitian_mul_conjTranspose_self K
  have htr : (K * Kᴴ).trace = 1 := by
    have h1 : (1 : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by simp [hψ]
    rw [h1, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K,
      Matrix.of_apply, ← Complex.normSq_eq_norm_sq, Complex.ofReal_sum, ← Complex.mul_conj,
      Complex.star_def]
    rw [← Fintype.sum_prod_type']
    exact (Equiv.piEquivPiSubtypeProd (· ∈ A) L).symm.sum_comp fun x => ψ x * conj (ψ x)
  have hsum : ∑ i, h.eigenvalues i = 1 := by
    have := congrArg Complex.re (h.trace_eq_sum_eigenvalues.symm.trans htr)
    simpa using this
  rw [hK, vonNeumannEntropy, dif_pos h, schmidtSum]
  simp only [hsum, div_one]

end Quantum
