/-
The braiding of the module of dimension `2` of quantum `sl₂` with the sum `V₁ ⊕ V₀`, in both
orders.
-/
import Canon.Lemmas.QuantumInvariant.TwoColour

/-!
# The braiding of a module with a direct sum

The module `V₁` of dimension `2` of quantum `sl₂` and the sum `V₁ ⊕ V₀` with the trivial module
(`QuantumInvariant.twoColourRep`) are two different modules, of dimensions `2` and `3`.

* `QuantumGroup.finsum_weightProj_tmul_of_isWeightVector_single`: the diagonal factor of the
  R-matrix for two modules with bases of weight vectors of pairwise different weights.
* `QuantumGroup.finsum_dividedPower_tmul_of_sq_eq_zero`: the second factor of the R-matrix of
  two modules of quantum `sl₂` when the square of `E` is zero in the first.
* `QuantumGroup.braiding_typeA_one_twoColourRep_singleton`: the braiding
  `V₁ ⊗ (V₁ ⊕ V₀) → (V₁ ⊕ V₀) ⊗ V₁` along the longest word `[0]`.
* `QuantumGroup.braiding_twoColourRep_typeA_one_singleton`: the braiding
  `(V₁ ⊕ V₀) ⊗ V₁ → V₁ ⊗ (V₁ ⊕ V₀)`.
-/

namespace QuantumGroup

open TensorProduct CartanDatum QuantumInvariant

section General

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
variable {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']
variable {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}
  {ρ' : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι' ι' K}

/-- The diagonal factor of the R-matrix of two modules with bases of weight vectors `e_a` and
`f_b` of pairwise different weights: the sum over the pairs `e_a ⊗ f_b` of the value of the
diagonal part on their weights times the projection onto `e_a ⊗ f_b`. -/
theorem finsum_weightProj_tmul_of_isWeightVector_single
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {wt : ι → I → ℤ} {wt' : ι' → I → ℤ}
    (hwt : ∀ a, IsWeightVector C s ρ (wt a) (Pi.single a 1))
    (hwt' : ∀ a, IsWeightVector C s ρ' (wt' a) (Pi.single a 1))
    (hinj : Function.Injective wt) (hinj' : Function.Injective wt')
    (χ : (I → ℤ) → (I → ℤ) → K) :
    (∑ᶠ x : (I → ℤ) × (I → ℤ), χ x.1 x.2 •
      (weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ' x.2)) =
    ∑ p : ι × ι', χ (wt p.1) (wt' p.2) •
      ((Matrix.diagonal fun a => if a = p.1 then (1 : K) else 0) ⊗ₜ[K]
        (Matrix.diagonal fun a => if a = p.2 then (1 : K) else 0)) := by
  classical
  have hP := weightProj_eq_diagonal hq hwt
  have hP' := weightProj_eq_diagonal hq hwt'
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image
    fun p : ι × ι' => (wt p.1, wt' p.2))]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hP, hP']
      congr 3
      · funext a
        simp [hinj.eq_iff]
      · funext a
        simp [hinj'.eq_iff]
    · intro p _ q _ h
      exact Prod.ext (hinj (congrArg Prod.fst h)) (hinj' (congrArg Prod.snd h))
  · intro x hx
    rw [Function.mem_support] at hx
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    by_contra hmem
    apply hx
    have hzero : ∀ μ : I → ℤ, (∀ a, wt a ≠ μ) → weightProj C s ρ μ = 0 := by
      intro μ hμ
      rw [hP]
      ext a b
      simp [Matrix.diagonal_apply, hμ a]
    have hzero' : ∀ μ : I → ℤ, (∀ a, wt' a ≠ μ) → weightProj C s ρ' μ = 0 := by
      intro μ hμ
      rw [hP']
      ext a b
      simp [Matrix.diagonal_apply, hμ a]
    have : weightProj C s ρ x.1 = 0 ∨ weightProj C s ρ' x.2 = 0 := by
      by_contra hne
      rw [not_or] at hne
      apply hmem
      have h1 : ∃ a, wt a = x.1 := by
        by_contra h
        exact hne.1 (hzero _ fun a ha => h ⟨a, ha⟩)
      have h2 : ∃ a, wt' a = x.2 := by
        by_contra h
        exact hne.2 (hzero' _ fun a ha => h ⟨a, ha⟩)
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      exact ⟨(a, b), Prod.ext ha hb⟩
    rcases this with h | h
    · rw [h, TensorProduct.zero_tmul, smul_zero]
    · rw [h, TensorProduct.tmul_zero, smul_zero]

/-- A sum of multiples of the projections onto the basis vectors `e_a ⊗ f_b` of a tensor product
is a diagonal matrix. -/
theorem sum_smul_kronecker_diagonal_prod (χ : ι × ι' → K) :
    (∑ p : ι × ι', χ p • Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
        (Matrix.diagonal fun a => if a = p.1 then (1 : K) else 0)
        (Matrix.diagonal fun a => if a = p.2 then (1 : K) else 0)) = Matrix.diagonal χ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.sum_apply, Finset.sum_eq_single (a, b)]
  · by_cases h : (a, b) = (a', b')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp
    · rw [Matrix.diagonal_apply_ne _ h]
      rw [Prod.mk.injEq, not_and_or] at h
      rcases h with h | h
      · simp [Matrix.diagonal_apply_ne _ h]
      · simp [Matrix.diagonal_apply_ne _ h]
  · rintro ⟨c, d⟩ _ hne
    rw [Ne, Prod.mk.injEq, not_and_or] at hne
    rcases hne with h | h
    · by_cases h' : a = a'
      · subst h'
        simp [Ne.symm h]
      · simp [Matrix.diagonal_apply_ne _ h']
    · by_cases h' : b = b'
      · subst h'
        simp [Ne.symm h]
      · simp [Matrix.diagonal_apply_ne _ h']
  · intro h
    exact absurd (Finset.mem_univ _) h

end General

section Sl2

variable {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ι' : Type*} [Fintype ι'] [DecidableEq ι']

/-- The second factor of the R-matrix of two modules of quantum `sl₂` along the word of one
letter, when the square of `E` is zero in the first module: `1 + (v - v⁻¹) E ⊗ F`, the divided
powers of order at least `2` being zero. -/
theorem finsum_dividedPower_tmul_of_sq_eq_zero
    (ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K] Matrix ι ι K)
    (ρ' : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K] Matrix ι' ι' K)
    (h2 : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ^ 2 = 0) :
    (∑ᶠ t : ℕ, (((((s ^ (typeA 1).index) ^ (typeA 1).d 0) ^ (t * (t + 1) / 2) : Kˣ) : K) *
          (1 - ((((s ^ (typeA 1).index) ^ (typeA 1).d 0) ^ (-2 : ℤ) : Kˣ) : K)) ^ t *
            qFactorial ((s ^ (typeA 1).index) ^ (typeA 1).d 0) t) •
        (ρ (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d 0)
            (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) t) ⊗ₜ[K]
          ρ' (dividedPowerB ((s ^ (typeA 1).index) ^ (typeA 1).d 0)
            (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) t))) =
      1 + (((s ^ (2 : ℤ) : Kˣ) : K) - ((s ^ (-2 : ℤ) : Kˣ) : K)) •
        (ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ⊗ₜ[K]
          ρ' (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0)) := by
  have hzero : ∀ (t : ℕ) (v : Kˣ), 2 ≤ t → ρ (dividedPowerB v
      (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) t) = 0 := by
    intro t v ht
    unfold dividedPowerB
    rw [map_smul, map_pow, pow_eq_zero_of_le ht h2, smul_zero]
  rw [finsum_eq_sum_of_support_subset (s := Finset.range 2)]
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    have hv : (s ^ (typeA 1).index) ^ (typeA 1).d 0 = s ^ 2 := typeA_one_param s
    rw [hv]
    simp only [dividedPower_zero, dividedPower_one, map_one]
    have h0 : (0 * (0 + 1) / 2 : ℕ) = 0 := by norm_num
    have h1 : (1 * (1 + 1) / 2 : ℕ) = 1 := by norm_num
    have hf1 : qFactorial (s ^ 2 : Kˣ) 1 = (1 : K) := by simp [qFactorial, qInt_one]
    rw [h0, h1, qFactorial_zero, hf1, pow_zero, pow_zero, pow_one, pow_one, mul_one, mul_one,
      mul_one, Units.val_one, one_smul, Algebra.TensorProduct.one_def]
    congr 2
    have hs0 : (s : K) ≠ 0 := s.ne_zero
    have e1 : (((s ^ 2) ^ (-2 : ℤ) : Kˣ) : K) = ((s : K) ^ 4)⁻¹ := by
      rw [← zpow_natCast s 2, ← zpow_mul]
      norm_num [zpow_neg]
    have e2 : ((s ^ (-2 : ℤ) : Kˣ) : K) = ((s : K) ^ 2)⁻¹ := by
      norm_num [zpow_neg]
    have e3 : ((s ^ (2 : ℤ) : Kˣ) : K) = (s : K) ^ 2 := by norm_num
    rw [e1, e2, e3]
    push_cast
    field_simp
  · intro t ht
    rw [Function.mem_support] at ht
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra h
    apply ht
    rw [hzero t _ (by omega), TensorProduct.zero_tmul, smul_zero]

end Sl2

section Mixed

variable {K : Type*} [Field K] (s : Kˣ) (hs : (s : K) ^ 4 ≠ 1)
  {ρ : Uq K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) →ₐ[K]
    Matrix (Fin 2) (Fin 2) K}

/-- **The braiding `V₁ ⊗ (V₁ ⊕ V₀) → (V₁ ⊕ V₀) ⊗ V₁` of quantum `sl₂`**, along the longest word
`[0]`, for the module `V₁` of dimension `2` with the basis `e_0`, `e_1` and the sum `V₁ ⊕ V₀`
with the basis `f_0`, `f_1`, `f_2`, when `v = s ^ 2` is not a root of unity: it sends `e_a ⊗ f_b`
to `s ^ (a, b) f_b ⊗ e_a`, where `(a, b)` is the product of the weights (`1`, `-1` for `e_0`,
`e_1` and `1`, `-1`, `0` for `f_0`, `f_1`, `f_2`), except that
`e_0 ⊗ f_1 ↦ s⁻¹ f_1 ⊗ e_0 + (s - s⁻³) f_0 ⊗ e_1`.  The entry at `p`, `q` is the coefficient of
`f_{p.1} ⊗ e_{p.2}` in the image of `e_{q.1} ⊗ f_{q.2}`. -/
theorem braiding_typeA_one_twoColourRep_singleton
    (hF : ρ (Uq.F K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 0; 1, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s ρ (twoColourRep s hs) [0] =
      Matrix.of fun (p : Fin 3 × Fin 2) (q : Fin 2 × Fin 3) =>
      (if p.1 = q.2 ∧ p.2 = q.1 then
        ((s ^ (twoColourBasisWeight p.1 0 * sl2BasisWeight p.2 0) : Kˣ) : K) else 0) +
      if p = (0, 1) ∧ q = (0, 1) then (s : K) - ((s ^ (-3 : ℤ) : Kˣ) : K) else 0 := by
  have hform : ∀ x y : Fin 1 → ℤ, (typeA 1).scaledWeightForm x y = x 0 * y 0 := by
    intro x y
    have hc : (typeA 1).cartan = !![2] := by decide
    have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
    simp [scaledWeightForm, hc, hd, Matrix.adjugate_fin_one, dotProduct, Matrix.mulVec]
  have h2 : twoColourRep s hs
      (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ^ 2 = 0 := by
    rw [twoColourRep_E]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_three]
  rw [braiding_of_isLongestWord isLongestWord_typeA_one, rMatrix_one_letter,
    finsum_weightProj_tmul_of_isWeightVector_single hq
      (isWeightVector_single_twoColourRep s hs) (isWeightVector_single_typeA_one hK)
      twoColourBasisWeight_injective sl2BasisWeight_injective
      (fun μ ν => ((s ^ (typeA 1).scaledWeightForm μ ν : Kˣ) : K)),
    finsum_dividedPower_tmul_of_sq_eq_zero _ _ h2, twoColourRep_E, hF]
  rw [map_mul, map_sum, map_add, map_one, map_smul]
  simp only [map_smul, Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]
  rw [sum_smul_kronecker_diagonal_prod
    (fun x : Fin 3 × Fin 2 =>
      ((s ^ (typeA 1).scaledWeightForm (twoColourBasisWeight x.1) (sl2BasisWeight x.2) : Kˣ) :
        K))]
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.submatrix_apply, Matrix.diagonal_mul, hform]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [twoColourBasisWeight, sl2BasisWeight, zpow_neg]
  all_goals field_simp

/-- **The braiding `(V₁ ⊕ V₀) ⊗ V₁ → V₁ ⊗ (V₁ ⊕ V₀)` of quantum `sl₂`**, along the longest word
`[0]`, with the bases `f_0`, `f_1`, `f_2` of `V₁ ⊕ V₀` and `e_0`, `e_1` of `V₁`, when `v = s ^ 2`
is not a root of unity: it sends `f_a ⊗ e_b` to `s ^ (a, b) e_b ⊗ f_a`, where `(a, b)` is the
product of the weights, except that `f_0 ⊗ e_1 ↦ s⁻¹ e_1 ⊗ f_0 + (s - s⁻³) e_0 ⊗ f_1`.  The
entry at `p`, `q` is the coefficient of `e_{p.1} ⊗ f_{p.2}` in the image of
`f_{q.1} ⊗ e_{q.2}`. -/
theorem braiding_twoColourRep_typeA_one_singleton
    (hE : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) = !![0, 1; 0, 0])
    (hK : ∀ μ : Fin 1 →₀ ℤ,
      ρ (Uq.K K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) μ) =
        !![((s ^ (2 * μ 0) : Kˣ) : K), 0; 0, ((s ^ (-(2 * μ 0)) : Kˣ) : K)])
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ (typeA 1).index) ^ n ≠ 1) :
    braiding (typeA 1) s (twoColourRep s hs) ρ [0] =
      Matrix.of fun (p : Fin 2 × Fin 3) (q : Fin 3 × Fin 2) =>
      (if p.1 = q.2 ∧ p.2 = q.1 then
        ((s ^ (sl2BasisWeight p.1 0 * twoColourBasisWeight p.2 0) : Kˣ) : K) else 0) +
      if p = (0, 1) ∧ q = (0, 1) then (s : K) - ((s ^ (-3 : ℤ) : Kˣ) : K) else 0 := by
  have hform : ∀ x y : Fin 1 → ℤ, (typeA 1).scaledWeightForm x y = x 0 * y 0 := by
    intro x y
    have hc : (typeA 1).cartan = !![2] := by decide
    have hd : ∀ i, (typeA 1).d i = 1 := fun _ => rfl
    simp [scaledWeightForm, hc, hd, Matrix.adjugate_fin_one, dotProduct, Matrix.mulVec]
  have h2 : ρ (Uq.E K (s ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1)) 0) ^ 2 = 0 := by
    rw [hE]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two]
  rw [braiding_of_isLongestWord isLongestWord_typeA_one, rMatrix_one_letter,
    finsum_weightProj_tmul_of_isWeightVector_single hq
      (isWeightVector_single_typeA_one hK) (isWeightVector_single_twoColourRep s hs)
      sl2BasisWeight_injective twoColourBasisWeight_injective
      (fun μ ν => ((s ^ (typeA 1).scaledWeightForm μ ν : Kˣ) : K)),
    finsum_dividedPower_tmul_of_sq_eq_zero _ _ h2, twoColourRep_F, hE]
  rw [map_mul, map_sum, map_add, map_one, map_smul]
  simp only [map_smul, Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul]
  rw [sum_smul_kronecker_diagonal_prod
    (fun x : Fin 2 × Fin 3 =>
      ((s ^ (typeA 1).scaledWeightForm (sl2BasisWeight x.1) (twoColourBasisWeight x.2) : Kˣ) :
        K))]
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.submatrix_apply, Matrix.diagonal_mul, hform]
  fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
    simp [twoColourBasisWeight, sl2BasisWeight, zpow_neg]
  all_goals field_simp

end Mixed

end QuantumGroup
