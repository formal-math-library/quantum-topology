import Canon.Quantum.GroundSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Computing ground spaces

The ground space of a Hermitian operator is the eigenspace of its ground energy; when the real
eigenvalues have a least element, it is the eigenspace of that element. For a Hamiltonian
`H = -∑ i, J i • A i` with positive couplings and Hermitian norm-preserving terms `A i` that have
a common non-zero fixed vector, the ground energy is `-∑ i, J i` and the ground space is the space
of common fixed vectors of the `A i`. The same is stated for a Hamiltonian with two families of
terms, each with its own coupling.
-/

namespace Quantum

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- If the set of real eigenvalues of `H` has a least element `E₀`, then `E₀` is the ground
energy of `H`. -/
theorem groundEnergy_eq_of_isLeast (H : E →L[ℂ] E) (E₀ : ℝ)
    (h : IsLeast {μ : ℝ | Module.End.HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)} E₀) :
    groundEnergy H = E₀ :=
  h.csInf_eq

end Normed

section Euclidean

variable {ι : Type*} [Fintype ι]

/-- The ground space of a Hermitian operator `H` on `ℂ^ι` is the eigenspace of `H` for its ground
energy. -/
theorem groundSpace_eq_eigenspace {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH : IsSelfAdjoint H) :
    groundSpace H = Module.End.eigenspace
      (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (groundEnergy H : ℂ) :=
  if_pos hH

/-- An operator on `ℂ^ι` that is not Hermitian has no ground state but `0`: its ground space is
the zero subspace, by convention. -/
theorem groundSpace_of_not_isSelfAdjoint {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH : ¬IsSelfAdjoint H) : groundSpace H = ⊥ :=
  if_neg hH

/-- A vector is a ground state of a Hermitian operator `H` on `ℂ^ι` exactly when it is an
eigenvector of `H` for the ground energy, or zero. -/
theorem mem_groundSpace_iff {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    (hH : IsSelfAdjoint H) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ groundSpace H ↔ H ψ = (groundEnergy H : ℂ) • ψ := by
  rw [groundSpace_eq_eigenspace hH, Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe]

/-- The ground states of an operator on `ℂ^ι`, Hermitian or not, are eigenvectors for its ground
energy. -/
theorem apply_eq_smul_of_mem_groundSpace {H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι}
    {ψ : EuclideanSpace ℂ ι} (hψ : ψ ∈ groundSpace H) : H ψ = (groundEnergy H : ℂ) • ψ := by
  by_cases hH : IsSelfAdjoint H
  · exact (mem_groundSpace_iff hH ψ).mp hψ
  · rw [groundSpace_of_not_isSelfAdjoint hH, Submodule.mem_bot] at hψ
    rw [hψ, map_zero, smul_zero]

/-- If the set of real eigenvalues of a Hermitian operator `H` on `ℂ^ι` has a least element `E₀`,
then the ground space of `H` is the eigenspace of `E₀`. -/
theorem groundSpace_eq_of_isLeast (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hH : IsSelfAdjoint H) (E₀ : ℝ)
    (h : IsLeast {μ : ℝ | Module.End.HasEigenvalue
      (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ)} E₀) :
    groundSpace H = Module.End.eigenspace
      (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (E₀ : ℂ) := by
  rw [groundSpace_eq_eigenspace hH, groundEnergy_eq_of_isLeast H E₀ h]

/-- Operators on `ℂ^ι` and `ℂ^κ` that correspond under an isometric isomorphism are Hermitian
together. -/
theorem isSelfAdjoint_iff_of_intertwine {κ : Type*} [Fintype κ]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ κ)
    (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (H' : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (h : ∀ ψ, U (H ψ) = H' (U ψ)) :
    IsSelfAdjoint H' ↔ IsSelfAdjoint H := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  constructor
  · intro h2 a b
    have h3 := h2 (U a) (U b)
    simp only [ContinuousLinearMap.coe_coe] at h3 ⊢
    rwa [← h, ← h, U.inner_map_map, U.inner_map_map] at h3
  · intro h1 x y
    obtain ⟨a, rfl⟩ := U.surjective x
    obtain ⟨b, rfl⟩ := U.surjective y
    simp only [ContinuousLinearMap.coe_coe]
    rw [← h, ← h, U.inner_map_map, U.inner_map_map]
    exact h1 a b

end Euclidean

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For a norm-preserving operator `A`, the real part of `⟪ψ, A ψ⟫` is `‖ψ‖²` minus half of
`‖ψ - A ψ‖²`. -/
theorem re_inner_apply_of_norm_eq (A : E →L[ℂ] E) (hA : ∀ ψ, ‖A ψ‖ = ‖ψ‖) (ψ : E) :
    (inner ℂ ψ (A ψ)).re = ‖ψ‖ ^ 2 - ‖ψ - A ψ‖ ^ 2 / 2 := by
  have h := norm_sub_sq (𝕜 := ℂ) ψ (A ψ)
  rw [hA ψ] at h
  have h' : RCLike.re (inner ℂ ψ (A ψ)) = (inner ℂ ψ (A ψ)).re := rfl
  rw [h'] at h
  linarith

/-- For `H = -∑ i, J i • A i` with norm-preserving `A i`, an eigenvector `ψ` of `H` with real
eigenvalue `μ` satisfies `(μ + ∑ i, J i) ‖ψ‖² = ∑ i, J i ‖ψ - A i ψ‖² / 2`. -/
theorem eigenvalue_add_sum_mul_norm_sq {κ : Type*} [Fintype κ] (J : κ → ℝ) (A : κ → E →L[ℂ] E)
    (hA : ∀ i ψ, ‖A i ψ‖ = ‖ψ‖) (μ : ℝ) (ψ : E)
    (hψ : (-∑ i, (J i : ℂ) • A i) ψ = (μ : ℂ) • ψ) :
    (μ + ∑ i, J i) * ‖ψ‖ ^ 2 = ∑ i, J i * (‖ψ - A i ψ‖ ^ 2 / 2) := by
  have h1 : inner ℂ ψ ((-∑ i, (J i : ℂ) • A i) ψ) = (μ : ℂ) * ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hψ, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp
  have h2 : inner ℂ ψ ((-∑ i, (J i : ℂ) • A i) ψ) = -∑ i, (J i : ℂ) * inner ℂ ψ (A i ψ) := by
    simp only [neg_apply, sum_apply, smul_apply,
      inner_neg_right, inner_sum, inner_smul_right]
  have h3 := congrArg Complex.re (h1.symm.trans h2)
  rw [Complex.re_mul_ofReal, Complex.ofReal_re, Complex.neg_re, Complex.re_sum] at h3
  simp only [Complex.re_ofReal_mul, re_inner_apply_of_norm_eq (A _) (hA _)] at h3
  rw [add_mul, h3, Finset.sum_mul, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- For `H = -∑ i, J i • A i` with positive couplings `J i` and norm-preserving operators `A i`
that have a common non-zero fixed vector, the least real eigenvalue of `H` is `-∑ i, J i`. -/
theorem isLeast_eigenvalue_neg_sum_smul {κ : Type*} [Fintype κ] (J : κ → ℝ) (hJ : ∀ i, 0 < J i)
    (A : κ → E →L[ℂ] E) (hA : ∀ i ψ, ‖A i ψ‖ = ‖ψ‖) (h0 : ∃ ψ, ψ ≠ 0 ∧ ∀ i, A i ψ = ψ) :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue
      ((-∑ i, (J i : ℂ) • A i : E →L[ℂ] E) : E →ₗ[ℂ] E) (μ : ℂ)} (-∑ i, J i) := by
  constructor
  · obtain ⟨ψ, hψ0, hψ⟩ := h0
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ψ) ⟨?_, hψ0⟩
    rw [Module.End.mem_eigenspace_iff]
    simp only [ContinuousLinearMap.coe_coe, neg_apply,
      sum_apply, smul_apply, hψ, ← Finset.sum_smul]
    push_cast
    rw [neg_smul]
  · intro μ hμ
    obtain ⟨ψ, hψ⟩ := hμ.exists_hasEigenvector
    have h := eigenvalue_add_sum_mul_norm_sq J A hA μ ψ hψ.apply_eq_smul
    have hpos : 0 < ‖ψ‖ ^ 2 := pow_pos (norm_pos_iff.mpr hψ.2) 2
    have hnn : 0 ≤ ∑ i, J i * (‖ψ - A i ψ‖ ^ 2 / 2) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hJ i).le (by positivity)
    rw [← h] at hnn
    have := nonneg_of_mul_nonneg_left hnn hpos
    linarith

/-- For `H = -∑ i, J i • A i` with positive couplings `J i` and norm-preserving operators `A i`,
the eigenspace of `H` for the eigenvalue `-∑ i, J i` is the space of common fixed vectors of the
`A i`. -/
theorem coe_eigenspace_neg_sum_smul {κ : Type*} [Fintype κ] (J : κ → ℝ) (hJ : ∀ i, 0 < J i)
    (A : κ → E →L[ℂ] E) (hA : ∀ i ψ, ‖A i ψ‖ = ‖ψ‖) :
    (Module.End.eigenspace ((-∑ i, (J i : ℂ) • A i : E →L[ℂ] E) : E →ₗ[ℂ] E)
      ((-∑ i, J i : ℝ) : ℂ) : Set E) = {ψ | ∀ i, A i ψ = ψ} := by
  ext ψ
  simp only [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Set.mem_ofPred_eq,
    ContinuousLinearMap.coe_coe]
  constructor
  · intro hψ i
    have h := eigenvalue_add_sum_mul_norm_sq J A hA (-∑ i, J i) ψ hψ
    rw [neg_add_cancel, zero_mul] at h
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (hJ i).le (by positivity : (0 : ℝ) ≤ ‖ψ - A i ψ‖ ^ 2 / 2)).mp h.symm i
      (Finset.mem_univ i)
    have hz : ‖ψ - A i ψ‖ = 0 := by
      rcases mul_eq_zero.mp hi with h' | h'
      · exact absurd h' (hJ i).ne'
      · have : ‖ψ - A i ψ‖ ^ 2 = 0 := by linarith
        exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm
  · intro hψ
    simp only [neg_apply, sum_apply, smul_apply, hψ,
      ← Finset.sum_smul]
    push_cast
    rw [neg_smul]

/-- A Hamiltonian with two families of terms, with couplings `J₁` and `J₂`, as minus a single sum
over the disjoint union of the two index types. -/
theorem neg_smul_sum_sub_smul_sum {σ π : Type*} [Fintype σ] [Fintype π] (J₁ J₂ : ℝ)
    (A : σ → E →L[ℂ] E) (B : π → E →L[ℂ] E) :
    -(J₁ • ∑ s, A s) - J₂ • ∑ p, B p =
      -∑ i : σ ⊕ π, ((Sum.elim (fun _ => J₁) (fun _ => J₂) i : ℝ) : ℂ) • Sum.elim A B i := by
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, ← Finset.smul_sum, neg_add,
    sub_eq_add_neg, Complex.coe_smul]

/-- A Hamiltonian `-J₁ ∑ s, A s - J₂ ∑ p, B p` with real couplings and Hermitian terms is
Hermitian. -/
theorem isSelfAdjoint_neg_smul_sum_sub_smul_sum [CompleteSpace E] {σ π : Type*} [Fintype σ]
    [Fintype π] (J₁ J₂ : ℝ) (A : σ → E →L[ℂ] E) (B : π → E →L[ℂ] E)
    (hA : ∀ s, IsSelfAdjoint (A s)) (hB : ∀ p, IsSelfAdjoint (B p)) :
    IsSelfAdjoint (-(J₁ • ∑ s, A s) - J₂ • ∑ p, B p) := by
  have hr : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => Complex.conj_ofReal r
  rw [← Complex.coe_smul J₁, ← Complex.coe_smul J₂]
  exact ((hr J₁).smul (isSelfAdjoint_sum _ fun s _ => hA s)).neg.sub
    ((hr J₂).smul (isSelfAdjoint_sum _ fun p _ => hB p))

/-- A common fixed vector of the operators `A s` and `B p` is an eigenvector of
`H = -J₁ ∑ s, A s - J₂ ∑ p, B p` with eigenvalue `-(J₁ |σ| + J₂ |π|)`, where `|σ|` and `|π|` are
the numbers of terms of the two kinds. -/
theorem neg_smul_sum_sub_smul_sum_apply_of_fixed {σ π : Type*} [Fintype σ] [Fintype π]
    (J₁ J₂ : ℝ) (A : σ → E →L[ℂ] E) (B : π → E →L[ℂ] E) (ψ : E) (hA : ∀ s, A s ψ = ψ)
    (hB : ∀ p, B p ψ = ψ) :
    (-(J₁ • ∑ s, A s) - J₂ • ∑ p, B p) ψ =
      ((-(J₁ * Fintype.card σ + J₂ * Fintype.card π) : ℝ) : ℂ) • ψ := by
  simp only [sub_apply, neg_apply, smul_apply, sum_apply, hA, hB, Finset.sum_const,
    Finset.card_univ, Complex.coe_smul]
  module

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
/-- The sum of the signs that are `-1` on a finite set `S` and `1` elsewhere is `|α| - 2 |S|`. -/
theorem sum_ite_mem_neg_one {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) :
    ∑ s : α, (if s ∈ S then (-1 : ℂ) else 1) = Fintype.card α - 2 * S.card := by
  have h1 : ∀ s : α, (if s ∈ S then (-1 : ℂ) else 1) = 1 - 2 * (if s ∈ S then 1 else 0) :=
    fun s => by split_ifs <;> norm_num
  simp only [h1, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one]

/-- A vector on which the operators `A s` have eigenvalue `-1` for `s` in a set `S` and `1`
otherwise, and the operators `B p` have eigenvalue `-1` for `p` in a set `T` and `1` otherwise, is
an eigenvector of `H = -J₁ ∑ s, A s - J₂ ∑ p, B p`: each term of the first kind with eigenvalue
`-1` raises the energy `-(J₁ |σ| + J₂ |π|)` of a common fixed vector by `2 J₁`, and each term of
the second kind by `2 J₂`. -/
theorem neg_smul_sum_sub_smul_sum_apply_of_sign {σ π : Type*} [Fintype σ] [Fintype π]
    [DecidableEq σ] [DecidableEq π] (J₁ J₂ : ℝ) (A : σ → E →L[ℂ] E) (B : π → E →L[ℂ] E) (ψ : E)
    (S : Finset σ) (T : Finset π) (hA : ∀ s, A s ψ = (if s ∈ S then -1 else 1 : ℂ) • ψ)
    (hB : ∀ p, B p ψ = (if p ∈ T then -1 else 1 : ℂ) • ψ) :
    (-(J₁ • ∑ s, A s) - J₂ • ∑ p, B p) ψ =
      ((-(J₁ * Fintype.card σ + J₂ * Fintype.card π) + 2 * J₁ * S.card + 2 * J₂ * T.card : ℝ) :
        ℂ) • ψ := by
  simp only [sub_apply, neg_apply, smul_apply, sum_apply, hA, hB, ← Finset.sum_smul,
    Complex.coe_smul]
  rw [sum_ite_mem_neg_one S, sum_ite_mem_neg_one T]
  module

/-- For `H = -J₁ ∑ s, A s - J₂ ∑ p, B p` with positive couplings and norm-preserving operators
that have a common non-zero fixed vector, the ground energy is `-(J₁ |σ| + J₂ |π|)`, where `|σ|`
and `|π|` are the numbers of terms of the two kinds. -/
theorem groundEnergy_neg_smul_sum_sub_smul_sum {σ π : Type*} [Fintype σ] [Fintype π] (J₁ J₂ : ℝ)
    (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂) (A : σ → E →L[ℂ] E) (B : π → E →L[ℂ] E)
    (hA : ∀ s ψ, ‖A s ψ‖ = ‖ψ‖) (hB : ∀ p ψ, ‖B p ψ‖ = ‖ψ‖)
    (h0 : ∃ ψ, ψ ≠ 0 ∧ (∀ s, A s ψ = ψ) ∧ ∀ p, B p ψ = ψ) :
    groundEnergy (-(J₁ • ∑ s, A s) - J₂ • ∑ p, B p) =
      -(J₁ * Fintype.card σ + J₂ * Fintype.card π) := by
  obtain ⟨ψ, hψ0, hψA, hψB⟩ := h0
  rw [neg_smul_sum_sub_smul_sum]
  rw [groundEnergy_eq_of_isLeast _ _ (isLeast_eigenvalue_neg_sum_smul _ (by
    rintro (s | p)
    · exact hJ₁
    · exact hJ₂) _ (by
    rintro (s | p) φ
    · exact hA s φ
    · exact hB p φ) ⟨ψ, hψ0, by
    rintro (s | p)
    · exact hψA s
    · exact hψB p⟩)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_comm]

end Inner

section EuclideanSums

variable {ι : Type*} [Fintype ι]

/-- A Hamiltonian `-∑ i, J i • A i` with real couplings and Hermitian terms is Hermitian. -/
theorem isSelfAdjoint_neg_sum_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {κ : Type*} [Fintype κ] (J : κ → ℝ) (A : κ → E →L[ℂ] E)
    (hA : ∀ i, IsSelfAdjoint (A i)) : IsSelfAdjoint (-∑ i, (J i : ℂ) • A i) :=
  (isSelfAdjoint_sum _ fun i _ =>
    (show IsSelfAdjoint (J i : ℂ) from Complex.conj_ofReal (J i)).smul (hA i)).neg

/-- For `H = -∑ i, J i • A i` on `ℂ^ι` with positive couplings `J i` and Hermitian
norm-preserving operators `A i` that have a common non-zero fixed vector, the ground space of `H`
is the space of common fixed vectors of the `A i`. -/
theorem groundSpace_neg_sum_smul {κ : Type*} [Fintype κ] (J : κ → ℝ) (hJ : ∀ i, 0 < J i)
    (A : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hA : ∀ i ψ, ‖A i ψ‖ = ‖ψ‖)
    (hs : ∀ i, IsSelfAdjoint (A i)) (h0 : ∃ ψ, ψ ≠ 0 ∧ ∀ i, A i ψ = ψ) :
    (groundSpace (-∑ i, (J i : ℂ) • A i) : Set (EuclideanSpace ℂ ι)) =
      {ψ | ∀ i, A i ψ = ψ} := by
  rw [groundSpace_eq_of_isLeast _ (isSelfAdjoint_neg_sum_smul J A hs) _
    (isLeast_eigenvalue_neg_sum_smul J hJ A hA h0)]
  exact coe_eigenspace_neg_sum_smul J hJ A hA

/-- For `H = -J₁ ∑ s, A s - J₂ ∑ p, B p` on `ℂ^ι` with positive couplings and Hermitian
norm-preserving operators that have a common non-zero fixed vector, the ground space is the space
of common fixed vectors of all the `A s` and `B p`. -/
theorem coe_groundSpace_neg_smul_sum_sub_smul_sum {σ π : Type*} [Fintype σ] [Fintype π]
    (J₁ J₂ : ℝ) (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (A : σ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (B : π → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hA : ∀ s ψ, ‖A s ψ‖ = ‖ψ‖) (hB : ∀ p ψ, ‖B p ψ‖ = ‖ψ‖)
    (hsA : ∀ s, IsSelfAdjoint (A s)) (hsB : ∀ p, IsSelfAdjoint (B p))
    (h0 : ∃ ψ, ψ ≠ 0 ∧ (∀ s, A s ψ = ψ) ∧ ∀ p, B p ψ = ψ) :
    (groundSpace (-(J₁ • ∑ s, A s) - J₂ • ∑ p, B p) : Set (EuclideanSpace ℂ ι)) =
      {ψ | (∀ s, A s ψ = ψ) ∧ ∀ p, B p ψ = ψ} := by
  obtain ⟨ψ, hψ0, hψA, hψB⟩ := h0
  rw [neg_smul_sum_sub_smul_sum, groundSpace_neg_sum_smul]
  · ext φ
    simp only [Set.mem_ofPred_eq, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  · rintro (s | p)
    · exact hJ₁
    · exact hJ₂
  · rintro (s | p) φ
    · exact hA s φ
    · exact hB p φ
  · rintro (s | p)
    · exact hsA s
    · exact hsB p
  · refine ⟨ψ, hψ0, ?_⟩
    rintro (s | p)
    · exact hψA s
    · exact hψB p

end EuclideanSums

end Quantum
