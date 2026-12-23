/-
The diagonal factor of the product formula of a module turns the twisted coproduct into the
opposite coproduct.
-/
import Canon.Lemmas.QuantumInvariant.ProductFactors
import Canon.Lemmas.QuantumInvariant.WeightProj
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.TensorLatticeOps
import Canon.Lemmas.QuantumGroup.RMatrix.Graded

/-!
# The diagonal factor of the product formula of a module

Let `ρ` be a matrix module of the quantum group of a Cartan datum, at a parameter `v = s ^ D`
that is not a root of unity, which is the sum of its weight spaces, and let
`D = diagFactor C s ρ = ∑ s ^ (D (λ, μ)) • P_λ ⊗ P_μ` be the diagonal factor of its product
formula.

* `diagFactor_mulVec`: `D` multiplies the tensor of two vectors of weights `ν`, `κ` by
  `s ^ (D (ν, κ))`.
* `diagFactor_mul_map_comulBar`: `D (ρ ⊗ ρ)(Δ̄ u) = ((ρ ⊗ ρ)(Δ u))^op D` for every `u`, where
  `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` is the coproduct `Uq.comul`,
  `Δ̄ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ̄ F_i = F_i ⊗ 1 + K_i ⊗ F_i` is the twisted coproduct
  `Uq.comulBar`, and `op` exchanges the two tensor factors.

The second statement follows from the rules for the generators: `D (E_i ⊗ 1) = (E_i ⊗ K_i) D`,
`D (1 ⊗ E_i) = (K_i ⊗ E_i) D`, `D (F_i ⊗ 1) = (F_i ⊗ K_i⁻¹) D`, `D (1 ⊗ F_i) = (K_i⁻¹ ⊗ F_i) D`
and `D` commutes with `K_γ ⊗ K_γ'`; these come from `D (P_λ ⊗ P_μ) = s ^ (D (λ, μ)) • P_λ ⊗ P_μ`
(`diagFactor_mul_weightProj_tmul_weightProj`) and the way the generators move the weight
projections (`E_mul_weightProj`, `F_mul_weightProj`, `K_mul_weightProj`).
-/

namespace QuantumGroup

open QuantumInvariant TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- The product of two weight projections. -/
theorem weightProj_mul (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (μ ν : I → ℤ) :
    weightProj C s ρ μ * weightProj C s ρ ν = if μ = ν then weightProj C s ρ ν else 0 := by
  split_ifs with h
  · rw [h, weightProj_mul_self hq hW]
  · exact weightProj_mul_of_ne hq hW h

/-- The diagonal part as a finite sum over the weights of the module. -/
theorem diagFactor_eq_sum (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    diagFactor C s ρ =
      ∑ x ∈ (finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW).toFinset ×ˢ
          (finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW).toFinset,
        ((s ^ C.scaledWeightForm x.1 x.2 : Kˣ) : K) •
          (weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ x.2) := by
  refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
  rw [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_coe,
    Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
  refine ⟨fun h0 => hx ?_, fun h0 => hx ?_⟩
  · simp only [h0, zero_tmul, smul_zero]
  · simp only [h0, tmul_zero, smul_zero]

/-- The tensor products of the weight projections add up to the identity. -/
theorem sum_weightProj_tmul_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    ∑ x ∈ (finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW).toFinset ×ˢ
        (finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW).toFinset,
      weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ x.2 = 1 := by
  have h1 : ∑ μ ∈ (finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW).toFinset,
      weightProj C s ρ μ = 1 := by
    rw [← finsum_weightProj hq hW]
    refine (finsum_eq_sum_of_support_subset _ fun μ hμ => ?_).symm
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]
    exact hμ
  rw [Finset.sum_product, Algebra.TensorProduct.one_def]
  conv_rhs => rw [← h1]
  rw [sum_tmul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [tmul_sum]

/-- The diagonal part multiplies the tensor product of two weight projections by the scalar
`v ^ (λ, μ)`, from the left. -/
theorem diagFactor_mul_weightProj_tmul_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (lam μ : I → ℤ) :
    diagFactor C s ρ * (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ μ) =
      ((s ^ C.scaledWeightForm lam μ : Kˣ) : K) •
        (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ μ) := by
  classical
  rw [diagFactor_eq_sum hq hW, Finset.sum_mul]
  have hterm : ∀ x : (I → ℤ) × (I → ℤ),
      ((s ^ C.scaledWeightForm x.1 x.2 : Kˣ) : K) •
          (weightProj C s ρ x.1 ⊗ₜ[K] weightProj C s ρ x.2) *
        (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ μ) =
      if x = (lam, μ) then ((s ^ C.scaledWeightForm lam μ : Kˣ) : K) •
        (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ μ) else 0 := by
    intro x
    rw [smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, weightProj_mul hq hW,
      weightProj_mul hq hW]
    by_cases h1 : x.1 = lam
    · by_cases h2 : x.2 = μ
      · rw [if_pos h1, if_pos h2, if_pos (Prod.ext h1 h2), h1, h2]
      · rw [if_neg h2, tmul_zero, smul_zero, if_neg fun h => h2 (congrArg Prod.snd h)]
    · rw [if_neg h1, zero_tmul, smul_zero, if_neg fun h => h1 (congrArg Prod.fst h)]
  rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · rw [Finset.mem_product, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset, not_and_or] at hmem
    rcases hmem with h0 | h0
    · have h0' : weightProj C s ρ lam = 0 := by
        by_contra hne
        exact h0 hne
      rw [h0', zero_tmul, smul_zero]
    · have h0' : weightProj C s ρ μ = 0 := by
        by_contra hne
        exact h0 hne
      rw [h0', tmul_zero, smul_zero]

/-- Two elements of the tensor square of the matrix algebra are equal if they agree after
multiplication from the right by the tensor products of the weight projections. -/
theorem tmul_ext_of_mul_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {X Y : Matrix ι ι K ⊗[K] Matrix ι ι K}
    (h : ∀ lam μ : I → ℤ, X * (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ μ) =
      Y * (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ μ)) : X = Y := by
  rw [← mul_one X, ← mul_one Y, ← sum_weightProj_tmul_weightProj hq hW, Finset.mul_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => h x.1 x.2

/-- **The twist by the diagonal part, first leg.**  If `A` shifts the weights by `δ`, if `B` acts
on the weight space of `μ` by the scalar `b μ`, and if `v ^ (λ + δ, μ) = v ^ (λ, μ) b μ`, then
`D (A ⊗ 1) = (A ⊗ B) D` for the diagonal part `D`. -/
theorem diagFactor_mul_tmul_one (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {A B : Matrix ι ι K} {δ : I → ℤ} {b : (I → ℤ) → K}
    (hA : ∀ lam, A * weightProj C s ρ lam = weightProj C s ρ (lam + δ) * A)
    (hB : ∀ μ, B * weightProj C s ρ μ = b μ • weightProj C s ρ μ)
    (hb : ∀ lam μ, ((s ^ C.scaledWeightForm (lam + δ) μ : Kˣ) : K) =
      ((s ^ C.scaledWeightForm lam μ : Kˣ) : K) * b μ) :
    diagFactor C s ρ * (A ⊗ₜ[K] (1 : Matrix ι ι K)) = (A ⊗ₜ[K] B) * diagFactor C s ρ := by
  refine tmul_ext_of_mul_weightProj hq hW fun lam μ => ?_
  have h1 : (A ⊗ₜ[K] (1 : Matrix ι ι K)) * (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ μ) =
      (weightProj C s ρ (lam + δ) ⊗ₜ[K] weightProj C s ρ μ) * (A ⊗ₜ[K] (1 : Matrix ι ι K)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hA, one_mul,
      mul_one]
  rw [mul_assoc, h1, ← mul_assoc, diagFactor_mul_weightProj_tmul_weightProj hq hW, mul_assoc,
    diagFactor_mul_weightProj_tmul_weightProj hq hW, smul_mul_assoc, ← h1, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hB, tmul_smul,
    smul_smul, hb, one_mul]

/-- **The twist by the diagonal part, second leg.**  If `A` shifts the weights by `δ`, if `B`
acts on the weight space of `λ` by the scalar `b λ`, and if `v ^ (λ, μ + δ) = v ^ (λ, μ) b λ`,
then `D (1 ⊗ A) = (B ⊗ A) D` for the diagonal part `D`. -/
theorem diagFactor_mul_one_tmul (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {A B : Matrix ι ι K} {δ : I → ℤ} {b : (I → ℤ) → K}
    (hA : ∀ μ, A * weightProj C s ρ μ = weightProj C s ρ (μ + δ) * A)
    (hB : ∀ lam, B * weightProj C s ρ lam = b lam • weightProj C s ρ lam)
    (hb : ∀ lam μ, ((s ^ C.scaledWeightForm lam (μ + δ) : Kˣ) : K) =
      ((s ^ C.scaledWeightForm lam μ : Kˣ) : K) * b lam) :
    diagFactor C s ρ * ((1 : Matrix ι ι K) ⊗ₜ[K] A) = (B ⊗ₜ[K] A) * diagFactor C s ρ := by
  refine tmul_ext_of_mul_weightProj hq hW fun lam μ => ?_
  have h1 : ((1 : Matrix ι ι K) ⊗ₜ[K] A) * (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ μ) =
      (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ (μ + δ)) * ((1 : Matrix ι ι K) ⊗ₜ[K] A) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hA, one_mul,
      mul_one]
  rw [mul_assoc, h1, ← mul_assoc, diagFactor_mul_weightProj_tmul_weightProj hq hW, mul_assoc,
    diagFactor_mul_weightProj_tmul_weightProj hq hW, smul_mul_assoc, ← h1, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hB, ← smul_tmul',
    smul_smul, hb, one_mul]

/-- The diagonal part commutes with `A ⊗ B` when `A` and `B` act by scalars on the weight
spaces. -/
theorem diagFactor_mul_tmul_comm (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {A B : Matrix ι ι K} {a b : (I → ℤ) → K}
    (hA : ∀ lam, A * weightProj C s ρ lam = a lam • weightProj C s ρ lam)
    (hB : ∀ μ, B * weightProj C s ρ μ = b μ • weightProj C s ρ μ) :
    diagFactor C s ρ * (A ⊗ₜ[K] B) = (A ⊗ₜ[K] B) * diagFactor C s ρ := by
  refine tmul_ext_of_mul_weightProj hq hW fun lam μ => ?_
  have h1 : (A ⊗ₜ[K] B) * (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ μ) =
      (a lam * b μ) • (weightProj C s ρ lam ⊗ₜ[K] weightProj C s ρ μ) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, hA, hB, ← smul_tmul', tmul_smul, smul_smul]
  rw [mul_assoc, mul_assoc, h1, mul_smul_comm, diagFactor_mul_weightProj_tmul_weightProj hq hW,
    mul_smul_comm, h1]
  exact smul_comm _ _ _

/-! ### The generators and the weight projections -/

/-- `E_i` carries the weight projection of `λ` to that of `λ + α_i`. -/
theorem E_mul_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) (lam : I → ℤ) :
    ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) * weightProj C s ρ lam =
      weightProj C s ρ (lam + C.simpleRoot i) *
        ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) := by
  refine matrix_ext_of_weightVectors hW fun ν x hx => ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases h : ν = lam
  · rw [← h, weightProj_mulVec_of_mem hq hW hx,
      weightProj_mulVec_of_mem hq hW (E_mulVec_mem_weightVectors hx i)]
  · rw [weightProj_mulVec_of_mem_of_ne hq hW hx h, Matrix.mulVec_zero,
      weightProj_mulVec_of_mem_of_ne hq hW (E_mulVec_mem_weightVectors hx i)
        fun h' => h (add_right_cancel h')]

/-- `F_i` carries the weight projection of `λ` to that of `λ - α_i`. -/
theorem F_mul_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) (lam : I → ℤ) :
    ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) * weightProj C s ρ lam =
      weightProj C s ρ (lam + -C.simpleRoot i) *
        ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) := by
  refine matrix_ext_of_weightVectors hW fun ν x hx => ?_
  have hFx : (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec x ∈
      weightVectors C s ρ (ν + -C.simpleRoot i) := by
    rw [← sub_eq_add_neg]
    exact F_mulVec_mem_weightVectors hx i
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases h : ν = lam
  · rw [← h, weightProj_mulVec_of_mem hq hW hx, weightProj_mulVec_of_mem hq hW hFx]
  · rw [weightProj_mulVec_of_mem_of_ne hq hW hx h, Matrix.mulVec_zero,
      weightProj_mulVec_of_mem_of_ne hq hW hFx fun h' => h (add_right_cancel h')]

/-- `K_γ` acts on the image of the weight projection of `μ` by the scalar `v ^ (γ, μ)`, where
`(γ, μ) = ∑ i, γ i * (d i * μ i)`. -/
theorem K_mul_weightProj (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (γ : I →₀ ℤ) (μ : I → ℤ) :
    ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) * weightProj C s ρ μ =
      (((s ^ C.index) ^ (∑ i, γ i * ((C.d i : ℤ) * μ i)) : Kˣ) : K) • weightProj C s ρ μ := by
  refine matrix_ext_of_weightVectors hW fun ν x hx => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
  by_cases h : ν = μ
  · rw [← h, weightProj_mulVec_of_mem hq hW hx, K_mulVec_of_mem_weightVectors hx]
  · rw [weightProj_mulVec_of_mem_of_ne hq hW hx h, Matrix.mulVec_zero, smul_zero]

omit [DecidableEq I] in
/-- The pairing `∑ j, γ j * f j` at a multiple of a basis vector of the root lattice. -/
theorem sum_single_mul (i : I) (n : ℤ) (f : I → ℤ) :
    ∑ j, (Finsupp.single i n : I →₀ ℤ) j * f j = n * f i := by
  classical
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, zero_mul])
    (fun h => absurd (Finset.mem_univ i) h), Finsupp.single_eq_same]

/-! ### The twist of the generators by the diagonal part -/

/-- `D (E_i ⊗ 1) = (E_i ⊗ K_i) D` for the diagonal part `D` of the R-matrix. -/
theorem diagFactor_mul_E_tmul_one (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    diagFactor C s ρ * (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₜ[K]
        (1 : Matrix ι ι K)) =
      (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₜ[K]
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1))) *
        diagFactor C s ρ := by
  refine diagFactor_mul_tmul_one hq hW (E_mul_weightProj hq hW i)
    (K_mul_weightProj hq hW (Finsupp.single i 1)) fun lam μ => ?_
  rw [C.scaledWeightForm_add_left, C.scaledWeightForm_simpleRoot_left, zpow_add, zpow_mul,
    Units.val_mul, sum_single_mul, one_mul]

/-- `D (1 ⊗ E_i) = (K_i ⊗ E_i) D` for the diagonal part `D` of the R-matrix. -/
theorem diagFactor_mul_one_tmul_E (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    diagFactor C s ρ * ((1 : Matrix ι ι K) ⊗ₜ[K]
        ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)) =
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) ⊗ₜ[K]
        ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)) * diagFactor C s ρ := by
  refine diagFactor_mul_one_tmul hq hW (E_mul_weightProj hq hW i)
    (K_mul_weightProj hq hW (Finsupp.single i 1)) fun lam μ => ?_
  rw [C.scaledWeightForm_add_right, C.scaledWeightForm_simpleRoot_right, zpow_add, zpow_mul,
    Units.val_mul, sum_single_mul, one_mul]

/-- `D (F_i ⊗ 1) = (F_i ⊗ K_i⁻¹) D` for the diagonal part `D` of the R-matrix. -/
theorem diagFactor_mul_F_tmul_one (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    diagFactor C s ρ * (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₜ[K]
        (1 : Matrix ι ι K)) =
      (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₜ[K]
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
        diagFactor C s ρ := by
  refine diagFactor_mul_tmul_one hq hW (F_mul_weightProj hq hW i)
    (K_mul_weightProj hq hW (-Finsupp.single i 1)) fun lam μ => ?_
  rw [C.scaledWeightForm_add_left, C.scaledWeightForm_neg_left,
    C.scaledWeightForm_simpleRoot_left, zpow_add, ← mul_neg, zpow_mul, Units.val_mul,
    ← Finsupp.single_neg, sum_single_mul, neg_one_mul]

/-- `D (1 ⊗ F_i) = (K_i⁻¹ ⊗ F_i) D` for the diagonal part `D` of the R-matrix. -/
theorem diagFactor_mul_one_tmul_F (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    diagFactor C s ρ * ((1 : Matrix ι ι K) ⊗ₜ[K]
        ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) =
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) ⊗ₜ[K]
        ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) * diagFactor C s ρ := by
  refine diagFactor_mul_one_tmul hq hW (F_mul_weightProj hq hW i)
    (K_mul_weightProj hq hW (-Finsupp.single i 1)) fun lam μ => ?_
  rw [C.scaledWeightForm_add_right, C.scaledWeightForm_neg_right,
    C.scaledWeightForm_simpleRoot_right, zpow_add, ← mul_neg, zpow_mul, Units.val_mul,
    ← Finsupp.single_neg, sum_single_mul, neg_one_mul]

/-- The diagonal part of the R-matrix commutes with `K_γ ⊗ K_γ'`. -/
theorem diagFactor_mul_K_tmul_K (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (γ γ' : I →₀ ℤ) :
    diagFactor C s ρ * (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) ⊗ₜ[K]
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ')) =
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ) ⊗ₜ[K]
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) γ')) * diagFactor C s ρ :=
  diagFactor_mul_tmul_comm hq hW (K_mul_weightProj hq hW γ) (K_mul_weightProj hq hW γ')

/-- **The twist of the coproduct of `E_i` by the diagonal part.**  For the diagonal part `D` of
the R-matrix, `D (E_i ⊗ K_i⁻¹ + 1 ⊗ E_i) = (E_i ⊗ 1 + K_i ⊗ E_i) D`. -/
theorem diagFactor_mul_comulBar_E (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    diagFactor C s ρ *
        (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₜ[K]
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι ι K) ⊗ₜ[K] ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)) =
      (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₜ[K] (1 : Matrix ι ι K) +
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) ⊗ₜ[K]
            ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i)) * diagFactor C s ρ := by
  have h1 : ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₜ[K]
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) =
      (ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₜ[K] (1 : Matrix ι ι K)) *
        ((1 : Matrix ι ι K) ⊗ₜ[K]
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h2 : diagFactor C s ρ * ((1 : Matrix ι ι K) ⊗ₜ[K]
      ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) =
      ((1 : Matrix ι ι K) ⊗ₜ[K]
        ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1))) *
        diagFactor C s ρ := by
    have h := diagFactor_mul_K_tmul_K (ρ := ρ) hq hW 0 (-Finsupp.single i 1)
    rwa [Uq.K_zero, map_one] at h
  rw [mul_add, add_mul, diagFactor_mul_one_tmul_E hq hW, h1, ← mul_assoc,
    diagFactor_mul_E_tmul_one hq hW, mul_assoc, h2, ← mul_assoc,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← map_mul, Uq.K_mul_K_neg, map_one]

/-- **The twist of the coproduct of `F_i` by the diagonal part.**  For the diagonal part `D` of
the R-matrix, `D (F_i ⊗ 1 + K_i ⊗ F_i) = (F_i ⊗ K_i⁻¹ + 1 ⊗ F_i) D`. -/
theorem diagFactor_mul_comulBar_F (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) :
    diagFactor C s ρ *
        (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₜ[K] (1 : Matrix ι ι K) +
          ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) ⊗ₜ[K]
            ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) =
      (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) ⊗ₜ[K]
            ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-Finsupp.single i 1)) +
          (1 : Matrix ι ι K) ⊗ₜ[K] ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) *
        diagFactor C s ρ := by
  have h1 : ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) ⊗ₜ[K]
      ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) =
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) ⊗ₜ[K]
          (1 : Matrix ι ι K)) *
        ((1 : Matrix ι ι K) ⊗ₜ[K] ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h2 : diagFactor C s ρ *
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) ⊗ₜ[K]
        (1 : Matrix ι ι K)) =
      (ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (Finsupp.single i 1)) ⊗ₜ[K]
        (1 : Matrix ι ι K)) * diagFactor C s ρ := by
    have h := diagFactor_mul_K_tmul_K (ρ := ρ) hq hW (Finsupp.single i 1) 0
    rwa [Uq.K_zero, map_one] at h
  rw [mul_add, add_mul, diagFactor_mul_F_tmul_one hq hW, h1, ← mul_assoc, h2, mul_assoc,
    diagFactor_mul_one_tmul_F hq hW, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    ← map_mul, Uq.K_mul_K_neg, map_one]

/-! ### The diagonal factor on vectors -/

/-- The diagonal factor acts on the tensor of two weight vectors of weights `ν`, `κ` by the
scalar `s ^ (D (ν, κ))`. -/
theorem diagFactor_mulVec (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {ν κ : I → ℤ} {y z : ι → K}
    (hy : IsWeightVector C s ρ ν y) (hz : IsWeightVector C s ρ κ z) :
    (Matrix.kroneckerAlgEquiv ι ι K (diagFactor C s ρ)).mulVec (fun p => y p.1 * z p.2) =
      ((s ^ C.scaledWeightForm ν κ : Kˣ) : K) • fun p : ι × ι => y p.1 * z p.2 := by
  have hy' : y ∈ weightVectors C s ρ ν := hy
  have hz' : z ∈ weightVectors C s ρ κ := hz
  have h1 : (fun p : ι × ι => y p.1 * z p.2) =
      (Matrix.kroneckerAlgEquiv ι ι K
        (weightProj C s ρ ν ⊗ₜ[K] weightProj C s ρ κ)).mulVec (fun p => y p.1 * z p.2) := by
    rw [Matrix.kroneckerAlgEquiv_apply, kroneckerLinearEquiv_tmul, kronecker_mulVec_pure,
      weightProj_mulVec_of_mem hq hW hy', weightProj_mulVec_of_mem hq hW hz']
  conv_lhs => rw [h1]
  rw [Matrix.mulVec_mulVec, ← map_mul, diagFactor_mul_weightProj_tmul_weightProj hq hW,
    map_smul, Matrix.smul_mulVec, ← h1]

/-! ### The diagonal factor and the two coproducts -/

/-- **The diagonal factor turns the twisted coproduct into the opposite coproduct**, in the
module: `D (ρ ⊗ ρ)(Δ̄ u) = ((ρ ⊗ ρ)(Δ u))^op D` for every element `u` of the quantum group. -/
theorem diagFactor_mul_map_comulBar (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤)
    (u : Uq K (s ^ C.index) (RootDatum.rootLattice C)) :
    diagFactor C s ρ * Algebra.TensorProduct.map ρ ρ
        (Uq.comulBar K (s ^ C.index) (RootDatum.rootLattice C) u) =
      Algebra.TensorProduct.comm K (Matrix ι ι K) (Matrix ι ι K)
          (Algebra.TensorProduct.map ρ ρ
            (Uq.comul K (s ^ C.index) (RootDatum.rootLattice C) u)) *
        diagFactor C s ρ := by
  induction u using Uq.induction_on with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes]
    exact (Algebra.commutes r _).symm
  | E i =>
    rw [Uq.comulBar_E, Uq.comul_E]
    simp only [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, map_one]
    exact (diagFactor_mul_comulBar_E hq hW i).trans
      (congrArg (· * diagFactor C s ρ) (add_comm _ _))
  | F i =>
    rw [Uq.comulBar_F, Uq.comul_F]
    simp only [map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.comm_tmul, map_one]
    exact (diagFactor_mul_comulBar_F hq hW i).trans
      (congrArg (· * diagFactor C s ρ) (add_comm _ _))
  | K μ =>
    rw [Uq.comulBar_K, Uq.comul_K, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.comm_tmul]
    exact diagFactor_mul_K_tmul_K hq hW μ μ
  | add x y hx hy =>
    rw [map_add, map_add, mul_add, hx, hy, map_add, map_add, map_add, add_mul]
  | mul x y hx hy =>
    rw [map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, ← mul_assoc, map_mul, map_mul,
      map_mul]

end QuantumGroup
