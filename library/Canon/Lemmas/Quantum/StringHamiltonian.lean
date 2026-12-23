import Canon.Lemmas.Quantum.GroundSpace
import Canon.Lemmas.Quantum.PauliString

/-!
# Hamiltonians of commuting Pauli strings

A family of `x`-strings `X(a s)` and a family of `z`-strings `Z(b p)` on a register of qubits
commute with each other when every `a s` meets every `b p` in an even number of qubits. They
then have a common non-zero fixed vector, the sum of the basis vectors of the bit strings that
meet every `b p` evenly, and for positive couplings the ground space of
`-J₁ ∑ s, X(a s) - J₂ ∑ p, Z(b p)` is the space of their common fixed vectors.

The same operators give the projector Hamiltonian `-∑ s, (1 + X(a s)) / 2 - ∑ p, (1 + Z(b p)) / 2`.
It is an affine function of the string Hamiltonian with equal couplings, with positive slope, so
that the two have the same ground space.

## Main results

* `Quantum.exists_ne_zero_fixed_strings`: the common fixed vector.
* `Quantum.groundSpace_smul_add_smul_one`: the ground space of `c • H + d • 1` for `c > 0`.
* `Quantum.neg_smul_sum_sub_smul_sum_eq_smul_projectorHamiltonian`: the affine relation.
* `Quantum.groundSpace_stringHamiltonian_eq_projector`: the two ground spaces agree.
-/

namespace Quantum

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For `c ≠ 0`, the eigenspace of `c • H + d • 1` for the eigenvalue `c * μ + d` is the
eigenspace of `H` for the eigenvalue `μ`. -/
theorem eigenspace_smul_add_smul_one (H : E →L[ℂ] E) {c : ℝ} (hc : c ≠ 0) (d μ : ℝ) :
    Module.End.eigenspace ((c • H + d • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E)
        ((c * μ + d : ℝ) : ℂ) =
      Module.End.eigenspace (H : E →ₗ[ℂ] E) (μ : ℂ) := by
  ext ψ
  simp only [Module.End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe, add_apply, smul_apply,
    one_apply_eq_self, Complex.coe_smul]
  constructor
  · intro h
    have h' : c • H ψ = c • (μ • ψ) := by
      have h2 : c • H ψ + d • ψ = c • (μ • ψ) + d • ψ := by
        rw [h]
        module
      exact add_right_cancel h2
    exact smul_right_injective E hc h'
  · intro h
    rw [h]
    module

/-- For `c > 0`, if `E₀` is the least real eigenvalue of `H` then `c * E₀ + d` is the least real
eigenvalue of `c • H + d • 1`. -/
theorem isLeast_eigenvalue_smul_add_smul_one (H : E →L[ℂ] E) {c : ℝ} (hc : 0 < c) (d E₀ : ℝ)
    (h : IsLeast {μ : ℝ | Module.End.HasEigenvalue (H : E →ₗ[ℂ] E) (μ : ℂ)} E₀) :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue
      ((c • H + d • (1 : E →L[ℂ] E) : E →L[ℂ] E) : E →ₗ[ℂ] E) (μ : ℂ)} (c * E₀ + d) := by
  constructor
  · have h1 : Module.End.HasEigenvalue (H : E →ₗ[ℂ] E) (E₀ : ℂ) := h.1
    change Module.End.HasEigenvalue _ _
    rw [Module.End.hasEigenvalue_iff, eigenspace_smul_add_smul_one H hc.ne' d E₀]
    exact Module.End.hasEigenvalue_iff.mp h1
  · intro ν hν
    have h2 : Module.End.HasEigenvalue (H : E →ₗ[ℂ] E) (((ν - d) / c : ℝ) : ℂ) := by
      rw [Module.End.hasEigenvalue_iff, ← eigenspace_smul_add_smul_one H hc.ne' d ((ν - d) / c)]
      have : c * ((ν - d) / c) + d = ν := by field_simp; ring
      rw [this]
      exact Module.End.hasEigenvalue_iff.mp hν
    have h3 : E₀ ≤ (ν - d) / c := h.2 h2
    have h4 : c * E₀ ≤ ν - d := by
      have := mul_le_mul_of_nonneg_left h3 hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    linarith

end Affine

section AffineGround

variable {ι : Type*} [Fintype ι]

/-- An affine function `c • H + d • 1` of a Hermitian operator `H`, with real `c` and `d`, is
Hermitian. -/
theorem isSelfAdjoint_smul_add_smul_one {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {H : F →L[ℂ] F} (hH : IsSelfAdjoint H) (c d : ℝ) :
    IsSelfAdjoint (c • H + d • (1 : F →L[ℂ] F)) := by
  have hr : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => Complex.conj_ofReal r
  rw [← Complex.coe_smul c, ← Complex.coe_smul d]
  exact IsSelfAdjoint.add (R := F →L[ℂ] F) ((hr c).smul hH) ((hr d).smul (.one _))

/-- For `c > 0`, if the real eigenvalues of a Hermitian operator `H` on `ℂ^ι` have a least element
then `c • H + d • 1` has the same ground space as `H`: an affine change of the energy scale with
positive slope does not move the ground states. -/
theorem groundSpace_smul_add_smul_one (H : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (hH : IsSelfAdjoint H) {c : ℝ} (hc : 0 < c) (d E₀ : ℝ)
    (h : IsLeast {μ : ℝ | Module.End.HasEigenvalue
      (H : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) (μ : ℂ)} E₀) :
    groundSpace (c • H + d • (1 : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)) =
      groundSpace H := by
  rw [groundSpace_eq_of_isLeast _ (isSelfAdjoint_smul_add_smul_one hH c d) _
      (isLeast_eigenvalue_smul_add_smul_one H hc d E₀ h),
    groundSpace_eq_of_isLeast _ hH _ h, eigenspace_smul_add_smul_one H hc.ne' d E₀]

end AffineGround

section Projector

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {σ π : Type*} [Fintype σ]
  [Fintype π]

/-- The string Hamiltonian with equal couplings `J` is an affine function of the projector
Hamiltonian `H' = -∑ s, (1 + A s) / 2 - ∑ p, (1 + B p) / 2`: it is `2 J • H' + J (|σ| + |π|)`,
where `|σ|` and `|π|` are the numbers of terms of the two kinds. -/
theorem neg_smul_sum_sub_smul_sum_eq_smul_projectorHamiltonian (J : ℝ) (A : σ → E →L[ℂ] E)
    (B : π → E →L[ℂ] E) :
    -(J • ∑ s, A s) - J • ∑ p, B p =
      (2 * J) • (-(∑ s, (1 / 2 : ℝ) • (1 + A s)) - ∑ p, (1 / 2 : ℝ) • (1 + B p)) +
        (J * (Fintype.card σ + Fintype.card π)) • (1 : E →L[ℂ] E) := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum,
    ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- The projector Hamiltonian `-∑ s, (1 + A s) / 2 - ∑ p, (1 + B p) / 2` is an affine function
of the string Hamiltonian with both couplings `1`. -/
theorem projectorHamiltonian_eq_smul_add_smul_one (A : σ → E →L[ℂ] E) (B : π → E →L[ℂ] E) :
    -(∑ s, (1 / 2 : ℝ) • (1 + A s)) - ∑ p, (1 / 2 : ℝ) • (1 + B p) =
      (1 / 2 : ℝ) • (-((1 : ℝ) • ∑ s, A s) - (1 : ℝ) • ∑ p, B p) +
        (-((Fintype.card σ + Fintype.card π : ℝ) / 2)) • (1 : E →L[ℂ] E) := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum,
    ← Nat.cast_smul_eq_nsmul ℝ]
  module

/-- The sum of the terms `0 - J₁ A s` and `0 - J₂ B p`, each a real combination of the identity
and one operator, is the string Hamiltonian `-J₁ ∑ s, A s - J₂ ∑ p, B p`. -/
theorem sum_smul_one_add_smul_eq_stringHamiltonian (J₁ J₂ : ℝ) (A : σ → E →L[ℂ] E)
    (B : π → E →L[ℂ] E) :
    ∑ s, ((0 : ℝ) • (1 : E →L[ℂ] E) + -J₁ • A s) + ∑ p, ((0 : ℝ) • (1 : E →L[ℂ] E) + -J₂ • B p) =
      -(J₁ • ∑ s, A s) - J₂ • ∑ p, B p := by
  simp only [zero_smul, zero_add, neg_smul, Finset.sum_neg_distrib, Finset.smul_sum]
  abel

/-- The sum of the terms `-r - r A s` and `-r - r B p`, each a real combination of the identity
and one operator, is `-∑ s, r (1 + A s) - ∑ p, r (1 + B p)`; for `r = 1 / 2` this is the
projector Hamiltonian. -/
theorem sum_smul_one_add_smul_eq_projectorHamiltonian (r : ℝ) (A : σ → E →L[ℂ] E)
    (B : π → E →L[ℂ] E) :
    ∑ s, (-r • (1 : E →L[ℂ] E) + -r • A s) + ∑ p, (-r • (1 : E →L[ℂ] E) + -r • B p) =
      -(∑ s, r • (1 + A s)) - ∑ p, r • (1 + B p) := by
  simp only [neg_smul, Finset.sum_neg_distrib, smul_add, ← neg_add]
  abel

/-- For norm-preserving operators `A s` and `B p` with a common non-zero fixed vector, the least
real eigenvalue of `-∑ s, A s - ∑ p, B p` is `-(|σ| + |π|)`. -/
theorem isLeast_eigenvalue_neg_smul_sum_sub_smul_sum (J₁ J₂ : ℝ) (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (A : σ → E →L[ℂ] E) (B : π → E →L[ℂ] E) (hA : ∀ s ψ, ‖A s ψ‖ = ‖ψ‖)
    (hB : ∀ p ψ, ‖B p ψ‖ = ‖ψ‖) (h0 : ∃ ψ, ψ ≠ 0 ∧ (∀ s, A s ψ = ψ) ∧ ∀ p, B p ψ = ψ) :
    IsLeast {μ : ℝ | Module.End.HasEigenvalue
      ((-(J₁ • ∑ s, A s) - J₂ • ∑ p, B p : E →L[ℂ] E) : E →ₗ[ℂ] E) (μ : ℂ)}
      (-(J₁ * Fintype.card σ + J₂ * Fintype.card π)) := by
  obtain ⟨ψ, hψ0, hψA, hψB⟩ := h0
  rw [neg_smul_sum_sub_smul_sum]
  have key := isLeast_eigenvalue_neg_sum_smul
    (fun i : σ ⊕ π => Sum.elim (fun _ => J₁) (fun _ => J₂) i) (by
      rintro (s | p)
      · exact hJ₁
      · exact hJ₂) (Sum.elim A B) (by
      rintro (s | p) φ
      · exact hA s φ
      · exact hB p φ) ⟨ψ, hψ0, by
      rintro (s | p)
      · exact hψA s
      · exact hψB p⟩
  have hsum : -∑ i : σ ⊕ π, Sum.elim (fun _ => J₁) (fun _ => J₂) i =
      -(J₁ * Fintype.card σ + J₂ * Fintype.card π) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_comm]
  rw [← hsum]
  exact key

end Projector

section ProjectorGround

variable {ι : Type*} [Fintype ι] {σ π : Type*} [Fintype σ] [Fintype π]

/-- For positive couplings and Hermitian norm-preserving operators `A s`, `B p` on `ℂ^ι` with a
common non-zero fixed vector, the string Hamiltonian `-J₁ ∑ s, A s - J₂ ∑ p, B p` and the
projector Hamiltonian `-∑ s, (1 + A s) / 2 - ∑ p, (1 + B p) / 2` have the same ground space. -/
theorem groundSpace_neg_smul_sum_sub_smul_sum_eq_projector (J₁ J₂ : ℝ) (hJ₁ : 0 < J₁)
    (hJ₂ : 0 < J₂) (A : σ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)
    (B : π → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (hA : ∀ s ψ, ‖A s ψ‖ = ‖ψ‖)
    (hB : ∀ p ψ, ‖B p ψ‖ = ‖ψ‖) (hsA : ∀ s, IsSelfAdjoint (A s)) (hsB : ∀ p, IsSelfAdjoint (B p))
    (h0 : ∃ ψ, ψ ≠ 0 ∧ (∀ s, A s ψ = ψ) ∧ ∀ p, B p ψ = ψ) :
    groundSpace (-(J₁ • ∑ s, A s) - J₂ • ∑ p, B p) =
      groundSpace (-(∑ s, (1 / 2 : ℝ) • (1 + A s)) - ∑ p, (1 / 2 : ℝ) • (1 + B p)) := by
  rw [projectorHamiltonian_eq_smul_add_smul_one,
    groundSpace_smul_add_smul_one _ (isSelfAdjoint_neg_smul_sum_sub_smul_sum 1 1 A B hsA hsB)
      (by norm_num : (0 : ℝ) < 1 / 2) _ _
      (isLeast_eigenvalue_neg_smul_sum_sub_smul_sum 1 1 one_pos one_pos A B hA hB h0)]
  refine SetLike.coe_injective ?_
  rw [coe_groundSpace_neg_smul_sum_sub_smul_sum J₁ J₂ hJ₁ hJ₂ A B hA hB hsA hsB h0,
    coe_groundSpace_neg_smul_sum_sub_smul_sum 1 1 one_pos one_pos A B hA hB hsA hsB h0]

end ProjectorGround

section Strings

variable {ι σ π : Type*} [Fintype ι] [DecidableEq ι]

/-- A family of `x`-strings and a family of `z`-strings whose bit patterns are pairwise
orthogonal modulo 2 have a common non-zero fixed vector: the sum of the basis vectors of the bit
strings that are orthogonal to all the patterns of the `z`-strings. -/
theorem exists_ne_zero_fixed_strings (a : σ → ι → ZMod 2) (b : π → ι → ZMod 2)
    (h : ∀ s p, b p ⬝ᵥ a s = 0) :
    ∃ ψ : EuclideanSpace ℂ (ι → ZMod 2), ψ ≠ 0 ∧ (∀ s, pauliXString (a s) ψ = ψ) ∧
      ∀ p, pauliZString (b p) ψ = ψ := by
  classical
  refine ⟨WithLp.toLp 2 fun x => if ∀ p, b p ⬝ᵥ x = 0 then (1 : ℂ) else 0, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (fun ψ : EuclideanSpace ℂ (ι → ZMod 2) => ψ.ofLp 0) h0
    simp at this
  · intro s
    rw [pauliXString_apply_eq_self_iff]
    intro x
    change (if ∀ p, b p ⬝ᵥ (x + a s) = 0 then (1 : ℂ) else 0) =
      if ∀ p, b p ⬝ᵥ x = 0 then (1 : ℂ) else 0
    simp only [dotProduct_add, h, add_zero]
  · intro p
    rw [pauliZString_apply_eq_self_iff]
    intro x hx
    change (if ∀ p, b p ⬝ᵥ x = 0 then (1 : ℂ) else 0) = 0
    rw [if_neg]
    exact fun hall => hx (hall p)

variable [Fintype σ] [Fintype π]

/-- For positive couplings, the ground space of the Hamiltonian `-J₁ ∑ s, X(a s) - J₂ ∑ p, Z(b p)`
of `x`-strings and `z`-strings with pairwise orthogonal bit patterns is the set of the vectors
fixed by all the strings. -/
theorem coe_groundSpace_stringHamiltonian (J₁ J₂ : ℝ) (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (a : σ → ι → ZMod 2) (b : π → ι → ZMod 2) (h : ∀ s p, b p ⬝ᵥ a s = 0) :
    (groundSpace (-(J₁ • ∑ s, pauliXString (a s)) - J₂ • ∑ p, pauliZString (b p)) :
        Set (EuclideanSpace ℂ (ι → ZMod 2))) =
      {ψ | (∀ s, pauliXString (a s) ψ = ψ) ∧ ∀ p, pauliZString (b p) ψ = ψ} :=
  coe_groundSpace_neg_smul_sum_sub_smul_sum J₁ J₂ hJ₁ hJ₂ _ _
    (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
    (fun _ => star_pauliXString _) (fun _ => star_pauliZString _)
    (exists_ne_zero_fixed_strings a b h)

/-- For positive couplings, the Hamiltonian `-J₁ ∑ s, X(a s) - J₂ ∑ p, Z(b p)` of `x`-strings and
`z`-strings with pairwise orthogonal bit patterns has the same ground space as the projector
Hamiltonian `-∑ s, (1 + X(a s)) / 2 - ∑ p, (1 + Z(b p)) / 2`. -/
theorem groundSpace_stringHamiltonian_eq_projector (J₁ J₂ : ℝ) (hJ₁ : 0 < J₁) (hJ₂ : 0 < J₂)
    (a : σ → ι → ZMod 2) (b : π → ι → ZMod 2) (h : ∀ s p, b p ⬝ᵥ a s = 0) :
    groundSpace (-(J₁ • ∑ s, pauliXString (a s)) - J₂ • ∑ p, pauliZString (b p)) =
      groundSpace (-(∑ s, (1 / 2 : ℝ) • (1 + pauliXString (a s))) -
        ∑ p, (1 / 2 : ℝ) • (1 + pauliZString (b p))) :=
  groundSpace_neg_smul_sum_sub_smul_sum_eq_projector J₁ J₂ hJ₁ hJ₂ _ _
    (fun _ => norm_pauliXString_apply _) (fun _ => norm_pauliZString_apply _)
    (fun _ => star_pauliXString _) (fun _ => star_pauliZString _)
    (exists_ne_zero_fixed_strings a b h)

end Strings

end Quantum
