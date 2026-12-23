import Canon.Quantum.SiteOperator
import Canon.Quantum.PauliString
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Pauli strings as operators on the sites of their pattern

On a system of sites `X` with basis states `L x` at the site `x`, the operator
`Quantum.localOpOn S A` acts by the matrix `A` on the tensor factors of the sites in `S` and as
the identity on the others. It is linear in `A` and sends the identity matrix to the identity.

On a register of qubits, the `x`-string and the `z`-string of a bit pattern that vanishes
outside `S` are of this form: the matrix on the sites of `S` is the `x`-string, or the
`z`-string, of the restriction of the pattern to `S`.

## Main results

* `Quantum.SiteString.localOpOn_one`, `Quantum.SiteString.localOpOn_add`,
  `Quantum.SiteString.localOpOn_smul`, `Quantum.SiteString.localOpOn_symm_smul_one_add_smul`:
  linearity and the identity.
* `Quantum.SiteString.localOpOn_xMatrix`, `Quantum.SiteString.localOpOn_zMatrix`,
  `Quantum.SiteString.localOpOn_symm_pauliXString`,
  `Quantum.SiteString.localOpOn_symm_pauliZString`: the strings.
-/

namespace Quantum

namespace SiteString

section Hermitian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A real combination `r₀ + r₁ T` of the identity and a Hermitian operator is Hermitian. -/
theorem isSelfAdjoint_smul_one_add_smul (r₀ r₁ : ℝ) {T : E →L[ℂ] E} (hT : IsSelfAdjoint T) :
    IsSelfAdjoint (r₀ • (1 : E →L[ℂ] E) + r₁ • T) := by
  have hr : ∀ r : ℝ, IsSelfAdjoint (r : ℂ) := fun r => Complex.conj_ofReal r
  rw [← Complex.coe_smul r₀, ← Complex.coe_smul r₁]
  exact ((hr r₀).smul (IsSelfAdjoint.one _)).add ((hr r₁).smul hT)

end Hermitian

section General

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)]

/-- The identity matrix on the configurations of the sites of `S`, tensored with the identity on
the other sites, is the identity operator. -/
theorem localOpOn_one (S : Finset X) :
    localOpOn S (1 : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) = 1 := by
  rw [localOpOn, ← map_one (Matrix.toEuclideanCLM (n := ∀ x, L x) (𝕜 := ℂ))]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    simp
  · rw [if_neg hxy]
    split_ifs with h1 h2
    · exact absurd (funext fun i => by
        by_cases hi : i ∈ S
        · exact congrFun h2 ⟨i, hi⟩
        · exact h1 i hi) hxy
    · rfl
    · rfl

/-- `A ↦ A ⊗ Id` is additive. -/
theorem localOpOn_add (S : Finset X) (A B : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpOn S (A + B) = localOpOn S A + localOpOn S B := by
  rw [localOpOn, localOpOn, localOpOn, ← map_add]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `A ↦ A ⊗ Id` commutes with multiplication by a complex number. -/
theorem localOpOn_smul (S : Finset X) (c : ℂ) (A : Matrix (∀ i : S, L i) (∀ i : S, L i) ℂ) :
    localOpOn S (c • A) = c • localOpOn S A := by
  rw [localOpOn, localOpOn, ← map_smul]
  congr 1
  ext x y
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The map from the operators on the tensor factors in `S` to the operators on the whole system
that sends the operator with matrix `A` to `A ⊗ Id` is linear over the real numbers and sends
the identity to the identity. -/
theorem localOpOn_symm_smul_one_add_smul (S : Finset X) (r₀ r₁ : ℝ)
    (T : EuclideanSpace ℂ (∀ i : S, L i) →L[ℂ] EuclideanSpace ℂ (∀ i : S, L i)) :
    localOpOn S ((Matrix.toEuclideanCLM (n := ∀ i : S, L i) (𝕜 := ℂ)).symm (r₀ • 1 + r₁ • T)) =
      r₀ • 1 + r₁ • localOpOn S ((Matrix.toEuclideanCLM (n := ∀ i : S, L i) (𝕜 := ℂ)).symm T) := by
  have h : ∀ (r : ℝ)
      (A : EuclideanSpace ℂ (∀ i : S, L i) →L[ℂ] EuclideanSpace ℂ (∀ i : S, L i)),
      r • A = (r : ℂ) • A := fun r A => RCLike.real_smul_eq_coe_smul (K := ℂ) r A
  have h' : ∀ (r : ℝ) (A : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)),
      r • A = (r : ℂ) • A := fun r A => RCLike.real_smul_eq_coe_smul (K := ℂ) r A
  rw [h, h, h', h', map_add, map_smul, map_smul, map_one, localOpOn_add, localOpOn_smul,
    localOpOn_smul, localOpOn_one]

end General

section Qubits

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The `x`-string of a bit pattern `a` that vanishes outside the set `S` of qubits acts only on
the qubits of `S`: it is `A ⊗ Id` for the matrix `A` of the `x`-string of the restriction of `a`
to `S`, whose entry at `(c, c')` is `1` when `c = c' + a` on `S` and `0` otherwise. -/
theorem localOpOn_xMatrix (S : Finset ι) (a : ι → ZMod 2) (ha : ∀ i, i ∉ S → a i = 0) :
    localOpOn (L := fun _ : ι => ZMod 2) S
        (Matrix.of fun c c' : S → ZMod 2 =>
          if c = c' + (fun i : S => a i) then (1 : ℂ) else 0) =
      pauliXString a := by
  rw [localOpOn, pauliXString]
  congr 1
  ext x y
  simp only [Matrix.of_apply]
  by_cases hxy : x = y + a
  · rw [if_pos hxy, if_pos, if_pos]
    · funext i
      simp only [hxy, Pi.add_apply]
    · intro i hi
      rw [hxy, Pi.add_apply, ha i hi, add_zero]
  · rw [if_neg hxy]
    by_cases h1 : ∀ i, i ∉ S → x i = y i
    · rw [if_pos h1, if_neg]
      intro h2
      refine hxy (funext fun i => ?_)
      by_cases hi : i ∈ S
      · exact congrFun h2 ⟨i, hi⟩
      · rw [Pi.add_apply, ha i hi, add_zero]
        exact h1 i hi
    · rw [if_neg h1]

/-- The `z`-string of a bit pattern `b` that vanishes outside the set `S` of qubits acts only on
the qubits of `S`: it is `A ⊗ Id` for the diagonal matrix `A` of the `z`-string of the
restriction of `b` to `S`, with the entry `1` at the configurations of `S` that meet `b` evenly
and `-1` at the others. -/
theorem localOpOn_zMatrix (S : Finset ι) (b : ι → ZMod 2) (hb : ∀ i, i ∉ S → b i = 0) :
    localOpOn (L := fun _ : ι => ZMod 2) S
        (Matrix.diagonal fun c : S → ZMod 2 =>
          if (fun i : S => b i) ⬝ᵥ c = 0 then (1 : ℂ) else -1) =
      pauliZString b := by
  rw [localOpOn, pauliZString]
  congr 1
  ext x y
  have hdot : ∀ z : ι → ZMod 2, (fun i : S => b i) ⬝ᵥ (fun i : S => z i) = b ⬝ᵥ z := by
    intro z
    simp only [dotProduct]
    rw [Finset.sum_coe_sort S fun i => b i * z i]
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_
    rw [hb i hi, zero_mul]
  simp only [Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [hdot, implies_true, if_true]
  · rw [if_neg hxy]
    by_cases h1 : ∀ i, i ∉ S → x i = y i
    · rw [if_pos h1, if_neg]
      intro h2
      refine hxy (funext fun i => ?_)
      by_cases hi : i ∈ S
      · exact congrFun h2 ⟨i, hi⟩
      · exact h1 i hi
    · rw [if_neg h1]

/-- The `x`-string of a bit pattern `a` that vanishes outside the set `S` of qubits is `T ⊗ Id`
for the `x`-string `T` of the restriction of `a` to `S`, an operator on the qubits of `S`. -/
theorem localOpOn_symm_pauliXString (S : Finset ι) (a : ι → ZMod 2) (ha : ∀ i, i ∉ S → a i = 0) :
    localOpOn (L := fun _ : ι => ZMod 2) S
        ((Matrix.toEuclideanCLM (n := S → ZMod 2) (𝕜 := ℂ)).symm (pauliXString fun i : S => a i)) =
      pauliXString a := by
  rw [pauliXString, StarAlgEquiv.symm_apply_apply]
  exact localOpOn_xMatrix S a ha

/-- The `z`-string of a bit pattern `b` that vanishes outside the set `S` of qubits is `T ⊗ Id`
for the `z`-string `T` of the restriction of `b` to `S`, an operator on the qubits of `S`. -/
theorem localOpOn_symm_pauliZString (S : Finset ι) (b : ι → ZMod 2) (hb : ∀ i, i ∉ S → b i = 0) :
    localOpOn (L := fun _ : ι => ZMod 2) S
        ((Matrix.toEuclideanCLM (n := S → ZMod 2) (𝕜 := ℂ)).symm (pauliZString fun i : S => b i)) =
      pauliZString b := by
  rw [pauliZString, StarAlgEquiv.symm_apply_apply]
  exact localOpOn_zMatrix S b hb

/-- The matrix of a Hermitian operator on a register is Hermitian. -/
theorem isHermitian_toEuclideanCLM_symm
    {T : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)}
    (hT : IsSelfAdjoint T) :
    ((Matrix.toEuclideanCLM (n := ι → ZMod 2) (𝕜 := ℂ)).symm T).IsHermitian := by
  rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose, ← map_star, hT.star_eq]

/-- The entries of the matrix of `r₀ + r₁ X(p)`, for the `x`-string of a bit pattern `p`: `r₀` at
`(x, x)` and `r₁` at `(x, y)` with `x = y + p`. -/
theorem toEuclideanCLM_symm_smul_one_add_smul_pauliXString_apply (r₀ r₁ : ℝ)
    (p x y : ι → ZMod 2) :
    (Matrix.toEuclideanCLM (n := ι → ZMod 2) (𝕜 := ℂ)).symm (r₀ • 1 + r₁ • pauliXString p) x y =
      (if x = y then (r₀ : ℂ) else 0) + if x = y + p then (r₁ : ℂ) else 0 := by
  have h : ∀ (r : ℝ) (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)),
      r • A = (r : ℂ) • A := fun r A => RCLike.real_smul_eq_coe_smul (K := ℂ) r A
  rw [h, h, map_add, map_smul, map_smul, map_one, pauliXString, StarAlgEquiv.symm_apply_apply]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]

/-- The entries of the matrix of `r₀ + r₁ Z(p)`, for the `z`-string of a bit pattern `p`: it is
diagonal, with the entry `r₀ + r₁` at the bit strings that meet `p` evenly and `r₀ - r₁` at the
others. -/
theorem toEuclideanCLM_symm_smul_one_add_smul_pauliZString_apply (r₀ r₁ : ℝ)
    (p x y : ι → ZMod 2) :
    (Matrix.toEuclideanCLM (n := ι → ZMod 2) (𝕜 := ℂ)).symm (r₀ • 1 + r₁ • pauliZString p) x y =
      if x = y then (r₀ : ℂ) + (if p ⬝ᵥ x = 0 then (r₁ : ℂ) else -r₁) else 0 := by
  have h : ∀ (r : ℝ) (A : EuclideanSpace ℂ (ι → ZMod 2) →L[ℂ] EuclideanSpace ℂ (ι → ZMod 2)),
      r • A = (r : ℂ) • A := fun r A => RCLike.real_smul_eq_coe_smul (K := ℂ) r A
  rw [h, h, map_add, map_smul, map_smul, map_one, pauliZString, StarAlgEquiv.symm_apply_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq,
      smul_eq_mul, mul_ite, mul_one, mul_neg, if_true]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
      Matrix.diagonal_apply_ne _ hxy, smul_eq_mul, mul_zero, add_zero, if_neg hxy]

end Qubits

end SiteString

end Quantum
