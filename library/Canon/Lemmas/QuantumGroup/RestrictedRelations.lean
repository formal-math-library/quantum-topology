/-
Relations among the generators of the restricted quantum group at a value of the parameter.
-/
import Canon.QuantumGroup.Restricted
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Integrality
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.RestrictedWeyl

/-!
# Relations in the restricted quantum group

The restricted quantum group `RestrictedUq R B ζ` is the base change of Lusztig's integral form
over `ℤ[X, X⁻¹]` along `X ↦ ζ`.  The map `x ↦ 1 ⊗ x` from the integral form is a ring
homomorphism (`RestrictedUq.ofLusztigForm`), semilinear over the specialisation
`ℤ[X, X⁻¹] → B` (`RestrictedUq.specializationHom`, `RestrictedUq.ofLusztigForm_smul`).  Through
it the relations of the quantum group give relations among the generators `E_i^(n)`, `F_i^(n)`,
`K_μ` and the binomial elements:

* `RestrictedUq.E_zero`, `RestrictedUq.F_zero`, `RestrictedUq.K_zero`, `RestrictedUq.K_mul_K`;
* `RestrictedUq.K_mul_E`, `RestrictedUq.K_mul_F`: `K_μ E_i^(n) = ζ ^ (n ⟨μ, α_i⟩) E_i^(n) K_μ`
  and its analogue for `F_i^(n)`;
* `RestrictedUq.E_one_pow`, `RestrictedUq.F_one_pow`: `E_i ^ n = [n]! E_i^(n)` at
  `ζ_i = ζ ^ d_i`, so that the `n`-th power vanishes where `[n]! = 0` and `E_i^(n)` is the
  divided power where `[n]!` is a unit;
* `RestrictedUq.E_mul_F_sub`: `E_i F_i - F_i E_i = [K_i; 0 choose 1]`, and
  `RestrictedUq.sub_inv_smul_kBinomial_one`:
  `(ζ_i - ζ_i⁻¹) [K_i; c choose 1] = ζ_i ^ c K_i - ζ_i ^ (-c) K_i⁻¹`.
-/

namespace QuantumGroup.RestrictedUq

open TensorProduct
section General

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The canonical ring homomorphism from Lusztig's integral form over `ℤ[X, X⁻¹]` to the
restricted quantum group at `ζ`, `x ↦ 1 ⊗ x`. -/
noncomputable def ofLusztigForm :
    Uq.lusztigForm ℤ ℚ R →+*
      RestrictedUq R B ζ :=
  letI := specializationAlgebra B ζ
  (Algebra.TensorProduct.includeRight :
    Uq.lusztigForm ℤ ℚ R →ₐ[
      laurentSubalgebra ℤ ℚ] B ⊗[laurentSubalgebra ℤ ℚ]
        Uq.lusztigForm ℤ ℚ
          R).toRingHom

/-- The ring homomorphism `ℤ[X, X⁻¹] → B` with `X ↦ ζ` along which the integral form is
specialised. -/
noncomputable def specializationHom : laurentSubalgebra ℤ ℚ →+* B :=
  (adjoinUnitEval (genericParameter ℚ) transcendental_int_ratFunc_X ζ).toRingHom

/-- The generic parameter `X` as a unit of `ℤ[X, X⁻¹]`. -/
noncomputable def parameterUnit : (laurentSubalgebra ℤ ℚ)ˣ :=
  unitOfMem (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
    genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra

/-- The specialisation sends `X` to `ζ`. -/
theorem map_parameterUnit :
    Units.map (specializationHom B ζ : laurentSubalgebra ℤ ℚ →* B) parameterUnit = ζ :=
  map_adjoinUnitEval_unitOfMem (genericParameter ℚ) transcendental_int_ratFunc_X ζ _ _

/-- Scalars of `ℤ[X, X⁻¹]` act on the restricted quantum group through `X ↦ ζ`. -/
theorem ofLusztigForm_smul (a : laurentSubalgebra ℤ ℚ)
    (x : Uq.lusztigForm ℤ ℚ R) :
    ofLusztigForm R B ζ (a • x) = specializationHom B ζ a • ofLusztigForm R B ζ x := by
  let _ := specializationAlgebra B ζ
  change (1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] (a • x) =
    (adjoinUnitEval (genericParameter ℚ) transcendental_int_ratFunc_X ζ a) •
      ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] x)
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    Algebra.smul_def, mul_one, smul_eq_mul, mul_one]
  rfl

/-- `E_i^(0) = 1`. -/
theorem E_zero (i : I) : E R B ζ i 0 = 1 :=
  (congrArg (ofLusztigForm R B ζ) (Subtype.ext (dividedPower_zero _ _))).trans (map_one _)

/-- `F_i^(0) = 1`. -/
theorem F_zero (i : I) : F R B ζ i 0 = 1 :=
  (congrArg (ofLusztigForm R B ζ) (Subtype.ext (dividedPower_zero _ _))).trans (map_one _)

/-- `K_0 = 1`. -/
theorem K_zero : K R B ζ 0 = 1 :=
  (congrArg (ofLusztigForm R B ζ) (Subtype.ext Uq.K_zero)).trans (map_one _)

/-- `K_μ K_ν = K_(μ + ν)`. -/
theorem K_mul_K (μ ν : Λ) : K R B ζ μ * K R B ζ ν = K R B ζ (μ + ν) :=
  ((map_mul (ofLusztigForm R B ζ) _ _).symm.trans
    (congrArg (ofLusztigForm R B ζ) (Subtype.ext (Uq.K_mul_K μ ν))))

/-- The powers of `E_i = E_i^(1)` are the quantum factorial multiples of the divided powers:
`E_i ^ n = [n]! E_i^(n)`, the quantum factorial taken at `ζ_i = ζ ^ d_i`. -/
theorem E_one_pow (i : I) (n : ℕ) :
    E R B ζ i 1 ^ n = qFactorial (ζ ^ C.d i) n • E R B ζ i n := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h : (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ :
      Uq.lusztigForm ℤ ℚ R) ^ n =
      qFactorial (parameterUnit ^ C.d i) n • ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ := by
    apply Subtype.ext
    change dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1 ^ n =
      ((qFactorial (parameterUnit ^ C.d i) n : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n
    rw [parameterUnit, coe_qFactorial_unitOfMem, dividedPower_one,
      qFactorial_smul_dividedPower _ _ hgen]
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [map_pow, ofLusztigForm_smul, map_qFactorial, map_pow, map_parameterUnit] at h2
  exact h2


/-- The powers of `F_i = F_i^(1)` are the quantum factorial multiples of the divided powers:
`F_i ^ n = [n]! F_i^(n)`, the quantum factorial taken at `ζ_i = ζ ^ d_i`. -/
theorem F_one_pow (i : I) (n : ℕ) :
    F R B ζ i 1 ^ n = qFactorial (ζ ^ C.d i) n • F R B ζ i n := by
  have hgen : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 :=
    qFactorial_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne') n
  have h : (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
      (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
        Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩ :
      Uq.lusztigForm ℤ ℚ R) ^ n =
      qFactorial (parameterUnit ^ C.d i) n • ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ := by
    apply Subtype.ext
    change dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1 ^ n =
      ((qFactorial (parameterUnit ^ C.d i) n : laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n
    rw [parameterUnit, coe_qFactorial_unitOfMem, dividedPower_one,
      qFactorial_smul_dividedPower _ _ hgen]
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [map_pow, ofLusztigForm_smul, map_qFactorial, map_pow, map_parameterUnit] at h2
  exact h2

/-- At a parameter `ζ` with `[n]! = 0` at `ζ_i = ζ ^ d_i`, as happens at roots of unity, the
`n`-th power of `E_i` vanishes in the restricted quantum group. -/
theorem E_one_pow_eq_zero (i : I) (n : ℕ) (h : qFactorial (ζ ^ C.d i) n = 0) :
    E R B ζ i 1 ^ n = 0 := by
  rw [E_one_pow, h, zero_smul]

/-- At a parameter `ζ` with `[n]! = 0` at `ζ_i = ζ ^ d_i`, the `n`-th power of `F_i`
vanishes in the restricted quantum group. -/
theorem F_one_pow_eq_zero (i : I) (n : ℕ) (h : qFactorial (ζ ^ C.d i) n = 0) :
    F R B ζ i 1 ^ n = 0 := by
  rw [F_one_pow, h, zero_smul]

/-- Where the quantum factorial `[n]!` at `ζ_i` is a unit, for instance over a field in which it
does not vanish, `E_i^(n)` is the divided power `E_i ^ n / [n]!` of `E_i = E_i^(1)`. -/
theorem E_eq_dividedPower (i : I) (n : ℕ) (h : IsUnit (qFactorial (ζ ^ C.d i) n)) :
    E R B ζ i n = dividedPowerB (ζ ^ C.d i) (E R B ζ i 1) n := by
  rw [dividedPowerB, E_one_pow, smul_smul, Ring.inverse_mul_cancel _ h, one_smul]

/-- Where the quantum factorial `[n]!` at `ζ_i` is a unit, `F_i^(n)` is the divided power
`F_i ^ n / [n]!` of `F_i = F_i^(1)`. -/
theorem F_eq_dividedPower (i : I) (n : ℕ) (h : IsUnit (qFactorial (ζ ^ C.d i) n)) :
    F R B ζ i n = dividedPowerB (ζ ^ C.d i) (F R B ζ i 1) n := by
  rw [dividedPowerB, F_one_pow, smul_smul, Ring.inverse_mul_cancel _ h, one_smul]

/-- `K_μ E_i^(n) = (ζ ^ ⟨μ, α_i⟩) ^ n E_i^(n) K_μ`. -/
theorem K_mul_E (μ : Λ) (i : I) (n : ℕ) :
    K R B ζ μ * E R B ζ i n =
      ((ζ ^ R.pairing i μ : Bˣ) : B) ^ n • (E R B ζ i n * K R B ζ μ) := by
  have h : (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ,
        Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ :
      Uq.lusztigForm ℤ ℚ R) *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
            Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ =
      ((parameterUnit ^ R.pairing i μ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ n •
        (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n,
            Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩ *
          ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ,
            Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩) := by
    apply Subtype.ext
    change Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ *
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n =
      (((parameterUnit ^ R.pairing i μ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) ^ n •
        (dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) n *
            Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ)
    rw [parameterUnit, coe_unitOfMem_zpow]
    exact mul_dividedPower_of_mul_eq_smul _ _ (Uq.K_mul_E μ i) n
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [map_mul, ofLusztigForm_smul, map_mul, map_pow, map_val_zpow, map_parameterUnit] at h2
  exact h2

/-- `K_μ F_i^(n) = (ζ ^ (-⟨μ, α_i⟩)) ^ n F_i^(n) K_μ`. -/
theorem K_mul_F (μ : Λ) (i : I) (n : ℕ) :
    K R B ζ μ * F R B ζ i n =
      ((ζ ^ (-R.pairing i μ) : Bˣ) : B) ^ n • (F R B ζ i n * K R B ζ μ) := by
  have h : (⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ,
        Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩ :
      Uq.lusztigForm ℤ ℚ R) *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ =
      ((parameterUnit ^ (-R.pairing i μ) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) ^ n •
        (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩ *
          ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ,
            Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩) := by
    apply Subtype.ext
    change Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ *
        dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n =
      (((parameterUnit ^ (-R.pairing i μ) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) ^ n •
        (dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) n *
            Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ)
    rw [parameterUnit, coe_unitOfMem_zpow]
    exact mul_dividedPower_of_mul_eq_smul _ _ (Uq.K_mul_F μ i) n
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [map_mul, ofLusztigForm_smul, map_mul, map_pow, map_val_zpow, map_parameterUnit] at h2
  exact h2

/-- The binomial element `[K_i; c choose 0]` is `1`. -/
theorem kBinomial_zero (i : I) (c : ℤ) : kBinomial R B ζ i c 0 = 1 :=
  (congrArg (ofLusztigForm R B ζ) (Subtype.ext rfl)).trans (map_one _)

/-- The commutator of `E_i` and `F_i` is the binomial element `[K_i; 0 choose 1]`, which stands
for `(K_i - K_i⁻¹) / (ζ_i - ζ_i⁻¹)`. -/
theorem E_mul_F_sub (i : I) :
    E R B ζ i 1 * F R B ζ i 1 - F R B ζ i 1 * E R B ζ i 1 = kBinomial R B ζ i 0 1 := by
  have h : (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ :
      Uq.lusztigForm ℤ ℚ R) *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩ -
      ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩ *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
            Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ =
      ⟨kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) 0 1,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i
          (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') 0 1⟩ := by
    apply Subtype.ext
    change dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1 *
          dividedPowerB (genericParameter ℚ ^ C.d i)
            (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1 -
        dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1 *
          dividedPowerB (genericParameter ℚ ^ C.d i)
            (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1 =
      kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) 0 1
    rw [dividedPower_one, dividedPower_one, Uq.E_mul_F_sub]
    simp [kBinom, kBracket]
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [map_sub, map_mul, map_mul] at h2
  exact h2

/-- The binomial element `[K_i; c choose 1]` stands for
`(ζ_i ^ c K_i - ζ_i ^ (-c) K_i⁻¹) / (ζ_i - ζ_i⁻¹)`, with `ζ_i = ζ ^ d_i`:
`(ζ_i - ζ_i⁻¹) [K_i; c choose 1] = ζ_i ^ c K_i - ζ_i ^ (-c) K_i⁻¹`. -/
theorem sub_inv_smul_kBinomial_one (i : I) (c : ℤ) :
    (((ζ ^ C.d i : Bˣ) : B) - (((ζ ^ C.d i)⁻¹ : Bˣ) : B)) • kBinomial R B ζ i c 1 =
      (((ζ ^ C.d i) ^ c : Bˣ) : B) • K R B ζ (R.root i) -
        (((ζ ^ C.d i) ^ (-c) : Bˣ) : B) • K R B ζ (-R.root i) := by
  have hv : ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹ ≠ 0 := by
    rw [← Units.val_inv_eq_inv_val]
    exact val_sub_val_inv_ne_zero _ (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one
      (C.d_pos i).ne')
  have h : ((((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) -
        (((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ)) •
      (⟨kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c 1,
        Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i
          (Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne') c 1⟩ :
        Uq.lusztigForm ℤ ℚ R)) =
      (((parameterUnit ^ C.d i) ^ c : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) •
        ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i),
          Algebra.subset_adjoin (Or.inr ⟨R.root i, rfl⟩)⟩ -
      (((parameterUnit ^ C.d i) ^ (-c) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) •
        ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i),
          Algebra.subset_adjoin (Or.inr ⟨-R.root i, rfl⟩)⟩ := by
    apply Subtype.ext
    change ((((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) -
        ((((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ)) •
      kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c 1 =
      ((((parameterUnit ^ C.d i) ^ c : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i) -
      ((((parameterUnit ^ C.d i) ^ (-c) : (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) : RatFunc ℚ) •
        Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)
    have e1 : (((parameterUnit ^ C.d i : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
          ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      have := coe_unitOfMem_zpow (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
        genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra
        (C.d i : ℤ)
      rwa [zpow_natCast, zpow_natCast] at this
    have e2 : ((((parameterUnit ^ C.d i)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
          ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ)⁻¹ := by
      have := coe_unitOfMem_zpow (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
        genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra
        (-(C.d i : ℤ))
      rwa [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val] at this
    have e3 : ∀ a : ℤ, ((((parameterUnit ^ C.d i) ^ a : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
          ((genericParameter ℚ ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ a := by
      intro a
      have := coe_unitOfMem_zpow (genericParameter ℚ) (laurentSubalgebra ℤ ℚ)
        genericParameter_mem_laurentSubalgebra genericParameter_inv_mem_laurentSubalgebra
        ((C.d i : ℤ) * a)
      rwa [zpow_mul, zpow_natCast, zpow_mul, zpow_natCast, Units.val_zpow_eq_zpow_val] at this
    rw [e1, e2, e3, e3]
    have hk : kBinom (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c 1 =
      kBracket (genericParameter ℚ ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c := by
      simp [kBinom]
    rw [hk, kBracket, smul_smul, mul_inv_cancel₀ hv, one_smul]
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [ofLusztigForm_smul, map_sub (ofLusztigForm R B ζ), ofLusztigForm_smul, ofLusztigForm_smul,
    map_sub (specializationHom B ζ)] at h2
  simp only [← zpow_natCast parameterUnit, ← zpow_neg, ← zpow_mul, map_val_zpow,
    map_parameterUnit] at h2
  rw [← zpow_natCast ζ (C.d i), ← zpow_neg, ← zpow_mul, ← zpow_mul]
  exact h2

/-- Where `ζ_i = ζ_i⁻¹`, in particular at `ζ = 1`, the elements `K_i` and `K_i⁻¹` of the
restricted quantum group agree. -/
theorem K_root_eq_K_neg_root (i : I) (h : ((ζ ^ C.d i : Bˣ) : B) = (((ζ ^ C.d i)⁻¹ : Bˣ) : B)) :
    K R B ζ (R.root i) = K R B ζ (-R.root i) := by
  have h1 := sub_inv_smul_kBinomial_one R B ζ i 0
  rw [h, sub_self, zero_smul, zpow_zero, neg_zero, zpow_zero, Units.val_one, one_smul,
    one_smul] at h1
  exact (sub_eq_zero.mp h1.symm)

/-- The powers of the inverse of the unit `X ^ d` of `ℤ[X, X⁻¹]`, read in `ℚ(X)`. -/
theorem coe_parameterUnit_inv_pow (d m : ℕ) :
    (((((parameterUnit ^ d)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ m :
        laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      ((((genericParameter ℚ) ^ d)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ m := by
  have h := congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ))
    (map_inv (Units.map ((algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) :
      laurentSubalgebra ℤ ℚ →+* RatFunc ℚ) :
      laurentSubalgebra ℤ ℚ →* RatFunc ℚ)) (parameterUnit ^ d))
  rw [map_pow, parameterUnit, map_unitOfMem] at h
  rw [Subalgebra.coe_pow]
  exact congrArg (· ^ m) h

/-- The powers of the unit `X ^ d` of `ℤ[X, X⁻¹]`, read in `ℚ(X)`. -/
theorem coe_parameterUnit_pow (d m : ℕ) :
    ((((parameterUnit ^ d : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ m :
        laurentSubalgebra ℤ ℚ) : RatFunc ℚ) =
      (((genericParameter ℚ) ^ d : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ m := by
  have h := congrArg (fun u : (RatFunc ℚ)ˣ => (u : RatFunc ℚ))
    (map_pow (Units.map ((algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) :
      laurentSubalgebra ℤ ℚ →+* RatFunc ℚ) :
      laurentSubalgebra ℤ ℚ →* RatFunc ℚ)) parameterUnit d)
  rw [parameterUnit, map_unitOfMem] at h
  rw [Subalgebra.coe_pow]
  exact congrArg (· ^ m) h

/-- The specialisation `X ↦ ζ` sends the powers of the inverse of `X ^ d` to those of the
inverse of `ζ ^ d`. -/
theorem specializationHom_parameterUnit_inv_pow (d m : ℕ) :
    specializationHom B ζ ((((parameterUnit ^ d)⁻¹ : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ m) =
      (((ζ ^ d)⁻¹ : Bˣ) : B) ^ m := by
  have h := congrArg (fun u : Bˣ => (u : B))
    (map_inv (Units.map (specializationHom B ζ : laurentSubalgebra ℤ ℚ →* B))
      (parameterUnit ^ d))
  rw [map_pow, map_parameterUnit] at h
  rw [map_pow]
  exact congrArg (· ^ m) h

/-- The specialisation `X ↦ ζ` sends the powers of `X ^ d` to those of `ζ ^ d`. -/
theorem specializationHom_parameterUnit_pow (d m : ℕ) :
    specializationHom B ζ (((parameterUnit ^ d : (laurentSubalgebra ℤ ℚ)ˣ) :
        laurentSubalgebra ℤ ℚ) ^ m) =
      ((ζ ^ d : Bˣ) : B) ^ m := by
  have h := congrArg (fun u : Bˣ => (u : B))
    (map_pow (Units.map (specializationHom B ζ : laurentSubalgebra ℤ ℚ →* B))
      parameterUnit d)
  rw [map_parameterUnit] at h
  rw [map_pow]
  exact congrArg (· ^ m) h

end General

end QuantumGroup.RestrictedUq
