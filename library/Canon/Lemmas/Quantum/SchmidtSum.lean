import Canon.Lemmas.Quantum.FlatSpectrum

/-!
# Sums over the normalised Schmidt spectrum of an amplitude matrix

The amplitudes of a vector of a system of two parts form a matrix `K`, and the squares of its
singular values, divided by their sum, are the eigenvalues of the reduced state of the normalised
vector. The sum of a function vanishing at zero over these numbers does not change when `K` is
multiplied by a nonzero scalar, composed with a partial isometry that fixes it, transposed or
reindexed.

## Main definitions

* `Quantum.schmidtSum f K`: the sum of `f` over the normalised eigenvalues of `K * Kᴴ`.

## Main results

* `Quantum.schmidtSum_smul`, `Quantum.schmidtSum_mul_of_fixed`, `Quantum.schmidtSum_transpose`,
  `Quantum.schmidtSum_reindex`: the invariances.
-/

open Matrix Polynomial
open scoped ComplexConjugate

namespace Quantum

variable {a b c d : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- The sum of `f` over the eigenvalues of `K * Kᴴ`, divided by their sum. -/
noncomputable def schmidtSum (f : ℝ → ℝ) (K : Matrix a b ℂ) : ℝ :=
  ∑ i, f ((isHermitian_mul_conjTranspose_self K).eigenvalues i /
    ∑ j, (isHermitian_mul_conjTranspose_self K).eigenvalues j)

omit [DecidableEq a] in
/-- Two Hermitian matrices whose characteristic polynomials differ by a power of the variable
have the same sums of functions that vanish at zero over their eigenvalues. -/
theorem sum_eigenvalues_eq_of_charpoly {A : Matrix a a ℂ} [DecidableEq a] {B : Matrix b b ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : (X : ℂ[X]) ^ Fintype.card b * A.charpoly = X ^ Fintype.card a * B.charpoly)
    {f : ℝ → ℝ} (hf : f 0 = 0) : ∑ i, f (hA.eigenvalues i) = ∑ j, f (hB.eigenvalues j) := by
  have hr := congrArg Polynomial.roots h
  rw [roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic A).ne_zero),
    roots_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic B).ne_zero), roots_X_pow,
    roots_X_pow, hA.roots_charpoly_eq_eigenvalues, hB.roots_charpoly_eq_eigenvalues] at hr
  have hr' := congrArg (fun s => ((s.map Complex.re).map f).sum) hr
  simpa [Multiset.nsmul_singleton, Multiset.map_add, Multiset.map_replicate, Multiset.map_map,
    Function.comp_def, hf] using hr'

omit [DecidableEq b] [DecidableEq d] in
/-- Amplitude matrices with the same sums over the spectra of their Gram matrices have the same
sums over their normalised spectra. -/
theorem schmidtSum_congr {K : Matrix a b ℂ} {L : Matrix c d ℂ}
    (h : ∀ g : ℝ → ℝ, g 0 = 0 →
      ∑ i, g ((isHermitian_mul_conjTranspose_self K).eigenvalues i) =
        ∑ j, g ((isHermitian_mul_conjTranspose_self L).eigenvalues j))
    {f : ℝ → ℝ} (hf : f 0 = 0) : schmidtSum f K = schmidtSum f L := by
  rw [schmidtSum, schmidtSum, show ∑ j, (isHermitian_mul_conjTranspose_self K).eigenvalues j = _ from h id rfl]
  exact h (fun x => f (x / _)) (by simp [hf])

omit [DecidableEq b] in
/-- A nonzero scalar does not change the normalised spectrum. -/
theorem schmidtSum_smul {z : ℂ} (hz : z ≠ 0) (K : Matrix a b ℂ) {f : ℝ → ℝ} (hf : f 0 = 0) :
    schmidtSum f (z • K) = schmidtSum f K := by
  have hA := isHermitian_mul_conjTranspose_self K
  have hB := isHermitian_mul_conjTranspose_self (z • K)
  have hspec : (z • K) * (z • K)ᴴ = (hA.eigenvectorUnitary : Matrix a a ℂ) *
      diagonal (fun i => ((Complex.normSq z * hA.eigenvalues i : ℝ) : ℂ)) *
        (hA.eigenvectorUnitary : Matrix a a ℂ)ᴴ := by
    conv_lhs => rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rw [show (fun i => ((Complex.normSq z * hA.eigenvalues i : ℝ) : ℂ)) =
        (z * star z) • fun i => (hA.eigenvalues i : ℂ) from funext fun i => by
          simp [Complex.normSq_eq_conj_mul_self, mul_comm],
      diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]
    rfl
  have h : ∀ g : ℝ → ℝ, g 0 = 0 → ∑ i, g (hB.eigenvalues i) =
      ∑ i, g (Complex.normSq z * hA.eigenvalues i) := fun g hg =>
    hB.sum_eigenvalues_eq_of_eq_mul_diagonal_mul _ _
      (by rw [← star_eq_conjTranspose, Unitary.coe_star_mul_self]) hspec hg
  rw [schmidtSum, schmidtSum, show ∑ i, hB.eigenvalues i = _ from h id rfl,
    h (fun x => f (x / _)) (by simp [hf])]
  have hn : Complex.normSq z ≠ 0 := Complex.normSq_eq_zero.not.2 hz
  simp only [id_eq, ← Finset.mul_sum, mul_div_mul_left _ _ hn]

omit [DecidableEq b] in
/-- A matrix `h` with `hᴴ * h * K = K` does not change the normalised spectrum of `K`. -/
theorem schmidtSum_mul_of_fixed (h : Matrix c a ℂ) (K : Matrix a b ℂ) (hK : hᴴ * (h * K) = K)
    {f : ℝ → ℝ} (hf : f 0 = 0) : schmidtSum f (h * K) = schmidtSum f K := by
  refine schmidtSum_congr (fun g hg => ?_) hf
  have h1 : (K * Kᴴ * hᴴ) * h = K * Kᴴ := by
    have := congrArg conjTranspose hK
    simp only [conjTranspose_mul, conjTranspose_conjTranspose] at this
    rw [Matrix.mul_assoc K, Matrix.mul_assoc K, this]
  have h2 : h * (K * Kᴴ * hᴴ) = (h * K) * (h * K)ᴴ := by
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  refine (sum_eigenvalues_eq_of_charpoly _ _ ?_ hg)
  rw [← h2, charpoly_mul_comm', h1]

/-- Transposition does not change the normalised spectrum. -/
theorem schmidtSum_transpose (K : Matrix a b ℂ) {f : ℝ → ℝ} (hf : f 0 = 0) :
    schmidtSum f Kᵀ = schmidtSum f K := by
  refine schmidtSum_congr (fun g hg => sum_eigenvalues_eq_of_charpoly _ _ ?_ hg) hf
  rw [show Kᵀ * Kᵀᴴ = (Kᴴ * K)ᵀ by rw [transpose_mul]; rfl, charpoly_transpose,
    charpoly_mul_comm']

omit [DecidableEq b] [DecidableEq d] in
/-- Reindexing does not change the normalised spectrum. -/
theorem schmidtSum_reindex (K : Matrix a b ℂ) (e : a ≃ c) (e' : b ≃ d) {f : ℝ → ℝ}
    (hf : f 0 = 0) : schmidtSum f (K.reindex e e') = schmidtSum f K := by
  refine schmidtSum_congr (fun g hg => sum_eigenvalues_eq_of_charpoly _ _ ?_ hg) hf
  rw [show K.reindex e e' * (K.reindex e e')ᴴ = (K * Kᴴ).reindex e e by
    simp only [reindex_apply, conjTranspose_submatrix, submatrix_mul_equiv],
    charpoly_reindex, Fintype.card_congr e]

end Quantum
