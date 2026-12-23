/-
The extremal constituent of a product of two Weyl characters.
-/
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.Lemmas.QuantumInvariant.IndexQuotient
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.RootSystem.WeylMultiplicityCount

/-!
# The extremal constituent of a product of two Weyl characters

Let `C` be a Cartan datum of finite type and `N(z) = D (z, z)` the integer numerator
`C.scaledWeightForm z z` of the square length of a weight `z`.  For dominant weights `γ`, `λ`,
`x`, the multiplicity `m_{γλ}^x` of the Weyl character of `x` in the product `χ_γ χ_λ` is given
by the classical Racah formula
`m_{γλ}^x = ∑ τ, sgn(τ) (χ_γ).coeff (τ (x + ρ) - (λ + ρ))`.

For `τ ≠ 1` the weight `τ b - a`, with `a = λ + ρ` and `b = x + ρ` strictly dominant, is longer
than `b - a = x - λ`: the difference of the square lengths is `2 (b - τ b, a) > 0`, as
`b - τ b` is a nonzero nonnegative combination of simple roots.  The weights of `χ_γ` are not
longer than `γ`.  So when `γ` is not longer than `x - λ`, only `τ = 1` contributes and
`m_{γλ}^x` is the coefficient of `χ_γ` at `x - λ`: it is `1` when `x - λ` is conjugate to `γ`
under the Weyl group, and `0` when `γ` is shorter than `x - λ`; and `m_{γλ}^x ≠ 0` forces
`x - λ` to be not longer than `γ`.

## Main results

* `CartanDatum.IsFiniteType.exists_of_coeff_weylCharacter_ne_zero`: the weights of the Weyl
  character of a dominant weight `x` lie below `x`.
* `CartanDatum.scaledWeightForm_apply_apply`: the Weyl group preserves the form on the weights.
* `CartanDatum.IsFiniteType.scaledWeightForm_le_of_coeff_weylCharacter_ne_zero`: the weights of
  the Weyl character of a dominant weight `γ` are not longer than `γ`.
* `CartanDatum.IsFiniteType.scaledWeightForm_sub_lt`: a strictly dominant weight `b` is the
  only point of its orbit under the Weyl group nearest to a strictly dominant weight `a`.
* `CartanDatum.IsFiniteType.tensorMultiplicity_eq_coeff`: `m_{γλ}^x = (χ_γ).coeff (x - λ)` when
  `γ` is not longer than `x - λ`.
* `CartanDatum.IsFiniteType.tensorMultiplicity_eq_one_of_apply_eq_sub`: `m_{γλ}^x = 1` when
  `x - λ` is conjugate to `γ`.
* `CartanDatum.IsFiniteType.tensorMultiplicity_eq_zero_of_scaledWeightForm_lt`: `m_{γλ}^x = 0`
  when `γ` is shorter than `x - λ`.
* `CartanDatum.IsFiniteType.scaledWeightForm_sub_le_of_tensorMultiplicity_ne_zero`: if
  `m_{γλ}^κ ≠ 0` then `κ - λ` is not longer than `γ`.
* `CartanDatum.weylMultiplicity_sum_mul_sum`: the multiplicity of `χ_κ` in a product of two
  sums of Weyl characters of dominant weights.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- The weights of the Weyl character of a dominant weight `x` of a Cartan datum of finite type
lie below `x`: they are `x` minus a nonnegative combination of simple roots. -/
theorem IsFiniteType.exists_of_coeff_weylCharacter_ne_zero (hC : C.IsFiniteType) {x : I → ℤ}
    (hx : C.IsDominant x) {z : I → ℤ} (h : (C.weylCharacter x).coeff z ≠ 0) :
    ∃ ν : I → ℤ, 0 ≤ ν ∧ z = x - C.toWeight ν := by
  classical
  have hq : ∀ n : ℕ, n ≠ 0 → Units.mk0 (2 : ℚ) two_ne_zero ^ n ≠ 1 := by
    intro n hn h1
    have h2 : ((Units.mk0 (2 : ℚ) two_ne_zero ^ n : ℚˣ) : ℚ) = 1 := by rw [h1]; rfl
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, pow_eq_one_iff_of_nonneg (by norm_num) hn] at h2
    norm_num at h2
  rw [hC.coeff_weylCharacter hq hx z] at h
  exact exists_of_finrank_weightSpace_simpleModule_ne_zero hq (by exact_mod_cast h)

section ScaledWeightForm

variable [DecidableEq I]

variable (C) in
/-- The Weyl group preserves the integer numerator of the form on the weights. -/
theorem scaledWeightForm_apply_apply {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup)
    (x y : I → ℤ) : C.scaledWeightForm (w x) (w y) = C.scaledWeightForm x y := by
  refine C.weylGroup_induction
    (p := fun w => ∀ x y, C.scaledWeightForm (w x) (w y) = C.scaledWeightForm x y)
    (fun x y => rfl) ?_ hw x y
  intro i w _ ih x y
  rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, simpleReflectionEquiv_apply,
    simpleReflectionEquiv_apply, scaledWeightForm_simpleReflection, ih]

/-- The weights of the Weyl character of a dominant weight `γ` of a Cartan datum of finite type
are not longer than `γ`. -/
theorem IsFiniteType.scaledWeightForm_le_of_coeff_weylCharacter_ne_zero (hC : C.IsFiniteType)
    {γ : I → ℤ} (hγ : C.IsDominant γ) {ν : I → ℤ} (h : (C.weylCharacter γ).coeff ν ≠ 0) :
    C.scaledWeightForm ν ν ≤ C.scaledWeightForm γ γ := by
  obtain ⟨σ, hσ, hdom⟩ := hC.exists_weylGroup_apply_nonneg ν
  have h1 : (C.weylCharacter γ).coeff (σ ν) ≠ 0 := by
    rw [C.coeff_weylCharacter_apply ⟨σ, hσ⟩ γ ν]
    exact h
  obtain ⟨β, hβ, hβeq⟩ := hC.exists_of_coeff_weylCharacter_ne_zero hγ h1
  rw [← C.scaledWeightForm_apply_apply hσ ν ν]
  have hβ' : C.toWeight β = γ + -(σ ν) := by
    rw [hβeq]
    abel
  have hkey : C.scaledWeightForm γ γ - C.scaledWeightForm (σ ν) (σ ν) =
      C.index * C.form β (γ + σ ν) := by
    rw [← scaledWeightForm_toWeight_left, hβ', scaledWeightForm_add_left,
      scaledWeightForm_add_right, scaledWeightForm_add_right, scaledWeightForm_neg_left,
      scaledWeightForm_neg_left, C.scaledWeightForm_comm (σ ν) γ]
    ring
  have hnonneg : 0 ≤ C.form β (γ + σ ν) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hβ i)
      (mul_nonneg (Int.natCast_nonneg _) (add_nonneg (hγ i) (hdom i)))
  have := mul_nonneg (C.index_pos hC).le hnonneg
  linarith

variable (C) in
/-- The square lengths of `τ b - a` and `b - a`, for `τ` in the Weyl group with
`τ b = b - ∑ β_i α_i`, differ by `2 D (β, a)`. -/
theorem scaledWeightForm_apply_sub_sub {τ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hτ : τ ∈ C.weylGroup)
    {a b β : I → ℤ} (hβeq : τ b = b - C.toWeight β) :
    C.scaledWeightForm (τ b - a) (τ b - a) - C.scaledWeightForm (b - a) (b - a) =
      2 * (C.index * C.form β a) := by
  have hN : C.scaledWeightForm (τ b) (τ b) = C.scaledWeightForm b b :=
    C.scaledWeightForm_apply_apply hτ b b
  have hβ' : C.toWeight β = b + -(τ b) := by
    rw [hβeq]
    abel
  rw [← scaledWeightForm_toWeight_left, hβ']
  simp only [sub_eq_add_neg, scaledWeightForm_add_left, scaledWeightForm_add_right,
    scaledWeightForm_neg_left, scaledWeightForm_neg_right]
  rw [hN, C.scaledWeightForm_comm a (τ b), C.scaledWeightForm_comm a b]
  ring

/-- For strictly dominant weights `a`, `b` of a Cartan datum of finite type and an element
`τ ≠ 1` of the Weyl group, the weight `τ b - a` is longer than `b - a`. -/
theorem IsFiniteType.scaledWeightForm_sub_lt (hC : C.IsFiniteType)
    {τ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hτ : τ ∈ C.weylGroup) (hτ1 : τ ≠ 1) {a b : I → ℤ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    C.scaledWeightForm (b - a) (b - a) < C.scaledWeightForm (τ b - a) (τ b - a) := by
  obtain ⟨β, hβ, hβeq⟩ := hC.weylLowers b (fun i => (hb i).le) τ hτ
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [toWeight_zero, sub_zero] at hβeq
    exact hτ1 (hC.eq_one_of_apply_pos hτ hb hb hβeq).1
  have hkey := C.scaledWeightForm_apply_sub_sub hτ (a := a) hβeq
  have hpos : 0 < C.form β a := by
    obtain ⟨j, hj⟩ : ∃ j, β j ≠ 0 := by
      by_contra hne
      exact hβ0 (funext fun j => not_not.1 fun hj => hne ⟨j, hj⟩)
    have hjpos : 0 < β j := lt_of_le_of_ne (hβ j) (Ne.symm hj)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hβ i)
      (mul_nonneg (Int.natCast_nonneg _) (ha i).le))
      ⟨j, Finset.mem_univ j, mul_pos hjpos (mul_pos (by exact_mod_cast C.d_pos j) (ha j))⟩
  have := mul_pos (C.index_pos hC) hpos
  linarith

/-- For dominant weights `γ`, `lam`, `x` of a Cartan datum of finite type with `γ` not longer
than `x - lam`, the multiplicity `m_{γλ}^x` of the classical Racah formula is the coefficient of
the Weyl character of `γ` at `x - lam`: the terms of `τ ≠ 1` vanish. -/
theorem IsFiniteType.tensorMultiplicity_eq_coeff (hC : C.IsFiniteType) {γ lam x : I → ℤ}
    (hγ : C.IsDominant γ) (hlam : C.IsDominant lam) (hx : C.IsDominant x)
    (hle : C.scaledWeightForm γ γ ≤ C.scaledWeightForm (x - lam) (x - lam)) :
    C.tensorMultiplicity γ lam x = (C.weylCharacter γ).coeff (x - lam) := by
  have ha : ∀ i, 0 < (lam + C.rho) i := fun i => by
    have := hlam i
    simp only [Pi.add_apply, rho]
    omega
  have hb : ∀ i, 0 < (x + C.rho) i := fun i => by
    have := hx i
    simp only [Pi.add_apply, rho]
    omega
  have := hC.finite_weylGroup
  unfold tensorMultiplicity
  rw [if_pos ⟨hγ, hlam, hx⟩, finsum_eq_single _ (1 : C.weylGroup)]
  · rw [Subgroup.coe_one, map_one, Units.val_one, one_mul, dotAction, LinearEquiv.coe_one, id_eq,
      add_sub_cancel_right]
  · intro τ hτ
    have hτ1 : (τ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) ≠ 1 := fun h' => hτ (Subtype.ext h')
    have h0 : (C.weylCharacter γ).coeff
        (C.dotAction (⇑(τ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) x - lam) = 0 := by
      by_contra hne
      have h2 := hC.scaledWeightForm_le_of_coeff_weylCharacter_ne_zero hγ hne
      have h3 := hC.scaledWeightForm_sub_lt τ.2 hτ1 ha hb
      have h4 : C.dotAction (⇑(τ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ))) x - lam =
          (τ : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)) (x + C.rho) - (lam + C.rho) := by
        rw [dotAction]
        abel
      have h5 : x + C.rho - (lam + C.rho) = x - lam := by abel
      rw [h4] at h2
      rw [h5] at h3
      exact absurd (hle.trans_lt (h3.trans_le h2)) (lt_irrefl _)
    rw [h0, mul_zero]

/-- For weights `γ`, `lam`, `x` of a Cartan datum of finite type with `γ` shorter than
`x - lam`, the multiplicity `m_{γλ}^x` of the classical Racah formula is `0`. -/
theorem IsFiniteType.tensorMultiplicity_eq_zero_of_scaledWeightForm_lt (hC : C.IsFiniteType)
    {γ lam x : I → ℤ}
    (hlt : C.scaledWeightForm γ γ < C.scaledWeightForm (x - lam) (x - lam)) :
    C.tensorMultiplicity γ lam x = 0 := by
  by_cases hd : C.IsDominant γ ∧ C.IsDominant lam ∧ C.IsDominant x
  · rw [hC.tensorMultiplicity_eq_coeff hd.1 hd.2.1 hd.2.2 hlt.le]
    by_contra hne
    exact absurd (hC.scaledWeightForm_le_of_coeff_weylCharacter_ne_zero hd.1 hne) (not_le.2 hlt)
  · unfold tensorMultiplicity
    exact if_neg hd

/-- If the Weyl character of `κ` occurs in the product of those of `γ` and `lam`, for a Cartan
datum of finite type, then `κ - lam` is not longer than `γ`. -/
theorem IsFiniteType.scaledWeightForm_sub_le_of_tensorMultiplicity_ne_zero
    (hC : C.IsFiniteType) {γ lam κ : I → ℤ} (h : C.tensorMultiplicity γ lam κ ≠ 0) :
    C.scaledWeightForm (κ - lam) (κ - lam) ≤ C.scaledWeightForm γ γ := by
  by_contra hlt
  exact h (hC.tensorMultiplicity_eq_zero_of_scaledWeightForm_lt (not_le.1 hlt))

end ScaledWeightForm

/-- **The extremal constituent.**  For dominant weights `γ`, `lam`, `x` of a Cartan datum of
finite type with `x - lam` conjugate to `γ` under the Weyl group, the multiplicity `m_{γλ}^x` of
the classical Racah formula is `1`: the Weyl character of `x` occurs exactly once in the product
of those of `γ` and `lam`. -/
theorem IsFiniteType.tensorMultiplicity_eq_one_of_apply_eq_sub (hC : C.IsFiniteType)
    {γ lam x : I → ℤ} (hγ : C.IsDominant γ) (hlam : C.IsDominant lam) (hx : C.IsDominant x)
    {w : (I → ℤ) ≃ₗ[ℤ] (I → ℤ)} (hw : w ∈ C.weylGroup) (h : w γ = x - lam) :
    C.tensorMultiplicity γ lam x = 1 := by
  classical
  rw [hC.tensorMultiplicity_eq_coeff hγ hlam hx
      (by rw [← h, C.scaledWeightForm_apply_apply hw]), ← h,
    C.coeff_weylCharacter_apply ⟨w, hw⟩ γ γ, hC.coeff_weylCharacter_self hγ]

variable (C) in
/-- The multiplicity of the Weyl character of `κ` in the product of two finite sums of Weyl
characters of dominant weights is the sum of the multiplicities of the classical Racah
formula. -/
theorem weylMultiplicity_sum_mul_sum (hC : C.IsFiniteType) {n m : ℕ} (y : Fin n → I → ℤ)
    (z : Fin m → I → ℤ) (hy : ∀ j, C.IsDominant (y j)) (hz : ∀ l, C.IsDominant (z l))
    (κ : I → ℤ) :
    C.weylMultiplicity ((∑ j, C.weylCharacter (y j)) * ∑ l, C.weylCharacter (z l)) κ =
      ∑ j, ∑ l, C.tensorMultiplicity (y j) (z l) κ := by
  rw [Finset.sum_mul_sum, weylMultiplicity_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weylMultiplicity_sum]
  exact Finset.sum_congr rfl fun l _ => C.weylMultiplicity_weylCharacter_mul hC (hy j) (hz l) κ

end CartanDatum

end QuantumGroup
