import Canon.Bridge.Proofs.QuantumGroup.Specialisation
import Canon.Lemmas.KacMoody.Enveloping
import Canon.Lemmas.QuantumGroup.SerreLadder

/-!
# Lusztig's integral form and divided powers

The library has a second integral form of the quantum group of a Cartan datum inside its proofs,
`Canon.lusztigForm`. The isomorphism `QuantumGroup.Uq.lusztigFormOtherEquiv` of the two forms over
`ℚ[q, q⁻¹]` matches the elements `K_μ` and the divided powers.

The divided powers `E_i^(r) = E_i ^ r / [r]!` of the form are compared with the divided powers
`e_i^(r) = e_i ^ r / r!` of the enveloping algebra as well. They become those at `q = 1`, and they
are different over `ℚ[q, q⁻¹]`.

## Main results

* `SharedLemmasB.lusztigFormOtherEquiv_K`, `SharedLemmasB.lusztigFormOtherEquiv_dividedE`: the
  isomorphism of the integral forms on `K_μ` and on the divided powers.
* `SharedLemmasB.exists_algHom_divPow`: at `q = 1` the divided powers of the enveloping algebra are
  those of the integral form.
* `SharedLemmasB.not_exists_ringHom_divPow`: over `ℚ[q, q⁻¹]` they are not.
-/

open QuantumGroup

namespace SharedLemmasB

section Form

variable {I : Type*} (C : CartanDatum I)

/-- The isomorphism of the integral forms sends `K_μ` to `K_μ`. -/
theorem lusztigFormOtherEquiv_K (μ : I →₀ ℤ) :
    Uq.lusztigFormOtherEquiv C ⟨Uq.K _ _ _ μ, Uq.K_mem_lusztigForm μ⟩ =
      Canon.lusztigForm.K C.toOther μ :=
  Subtype.ext (Uq.genericEquiv_K C μ)

/-- The isomorphism of the integral forms sends the divided powers of `E_i` to those of `E_i`. -/
theorem lusztigFormOtherEquiv_dividedE (i : I) (r : ℕ) :
    Uq.lusztigFormOtherEquiv C
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E _ _ _ i) r,
          Uq.dividedPower_E_mem_lusztigForm i r⟩ =
      Canon.lusztigForm.dividedE C.toOther i r :=
  Subtype.ext (Uq.genericEquiv_dividedPower_E C i r)

/-- Over `ℚ[q, q⁻¹]` the divided powers of the integral form satisfy
`E_i ^ 2 = (q_i + q_i⁻¹) E_i^(2)` and those of the enveloping algebra `e_i ^ 2 = 2 e_i^(2)`, so no
homomorphism matches them. -/
theorem not_exists_ringHom_divPow [Nonempty I] :
    ¬ ∃ φ : KacMoody.U1Plus C.cartan →+* Canon.lusztigForm C.toOther, ∀ i r,
      φ (KacMoody.U1Plus.divPow C.cartan i r) = Canon.lusztigForm.dividedE C.toOther i r := by
  rintro ⟨φ, hφ⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  set v := genericParameter ℚ ^ C.d i
  let E := Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i
  have hE : ∀ r, (Uq.genericEquiv C).symm (Canon.lusztigForm.dividedE C.toOther i r).1 =
      dividedPowerB v E r := fun r => by
    rw [AlgEquiv.symm_apply_eq, Uq.genericEquiv_dividedPower_E]
    rfl
  -- the relation `e_i ^ 2 = 2 e_i^(2)`, carried to the quantum group
  have h : (1 - 2 * (qFactorial v 2)⁻¹) • E ^ 2 = 0 := by
    have h := congrArg (fun u => (Uq.genericEquiv C).symm (φ u).1)
      (KacMoody.U1Plus.divPow_mul_divPow (a := C.cartan) i 1 1)
    simp only [map_mul, map_zsmul, hφ, Subalgebra.coe_mul, AddSubgroupClass.coe_zsmul, hE] at h
    rw [dividedPower_one, dividedPowerB, Ring.inverse_eq_inv'] at h
    rw [sub_smul, one_smul, mul_smul, sub_eq_zero]
    exact (pow_two E).trans (h.trans ((two_zsmul _).trans (two_smul _ _).symm))
  have h2 := (smul_eq_zero.1 h).resolve_right (Uq.pow_E_ne_zero _ i 2)
  -- hence `q_i + q_i⁻¹ = 2`, and `q_i = 1`
  have h3 : qFactorial v 2 = 2 := by
    rw [sub_eq_zero, eq_comm, ← div_eq_mul_inv] at h2
    exact (eq_of_div_eq_one h2).symm
  have hv : (v : RatFunc ℚ) = 1 := by
    rw [qFactorial_two, Units.val_inv_eq_inv_val] at h3
    have h4 : ((v : RatFunc ℚ) - 1) ^ 2 = 0 := by
      have := v.ne_zero
      field_simp at h3
      linear_combination h3
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  exact (C.d_pos i).ne' (Int.natCast_eq_zero.1 (ratFuncX_zpow_eq_one (F := ℚ) (C.d i)
    ((zpow_natCast _ _).trans (Units.ext hv))))

end Form

/-- The classical Serre sum is a multiple of the quantum Serre element at `q = 1`. -/
theorem factorial_smul_serreSum {A : Type*} [Ring A] [Algebra ℚ A] (x y : A) (n : ℕ) :
    (n.factorial : ℚ) • KacMoody.serreSum x y n = (-1 : ℚ) ^ n • qSerre ℚ 1 n x y := by
  rw [KacMoody.serreSum, qSerre, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hl : l ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
  simp only [Prod.swap_prod_mk, KacMoody.dividedPowerB, qBinomial_one_unit, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  congr 1
  rw [Nat.cast_choose ℚ hl]
  have h1 : (-1 : ℚ) ^ (n - l) = (-1) ^ n * (-1) ^ l := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [Nat.add_sub_cancel_left, pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
    simp
  rw [h1]
  field_simp

/-- **Divided powers at `q = 1`.** The positive part of the enveloping algebra maps to the quantum
group at `q = 1`, and the divided powers `e_i^(r)` go to the classes of the `E_i^(r)`. -/
theorem exists_algHom_divPow {I : Type} (C : CartanDatum I) :
    ∃ φ : KacMoody.EnvelopingPos C.cartan →ₐ[ℚ] Canon.LusztigSpecialisation C.toOther (1 : ℚˣ),
      ∀ i r, φ (KacMoody.U1Plus.divPow C.cartan i r) =
        Canon.LusztigSpecialisation.ofForm C.toOther 1
          (Canon.lusztigForm.dividedE C.toOther i r) := by
  let R := RootDatum.rootLattice C
  let ψ : KacMoody.EnvelopingPos C.cartan →ₐ[ℚ] RestrictedUq R ℚ 1 :=
    KacMoody.EnvelopingPos.lift (fun i => RestrictedUq.E R ℚ 1 i 1) fun i j hij => by
      have h := RestrictedUq.qSerre_E R ℚ 1 hij
      have hn : C.serreExp i j = (-C.cartan i j).toNat + 1 := by
        have := C.cartan_nonpos i j hij
        rw [CartanDatum.serreExp]
        omega
      rw [one_pow, hn] at h
      refine (smul_eq_zero.1 ((factorial_smul_serreSum _ _ _).trans
        (by rw [h, smul_zero]))).resolve_left ?_
      exact_mod_cast Nat.factorial_ne_zero _
  refine ⟨(RestrictedUq.otherEquiv C ℚ 1).toAlgHom.comp ψ, fun i r => ?_⟩
  have hr : IsUnit (qFactorial ((1 : ℚˣ) ^ C.d i) r) := by
    rw [one_pow, qFactorial_one_unit]
    exact (Nat.cast_ne_zero.2 r.factorial_ne_zero).isUnit
  rw [← RestrictedUq.otherEquiv_E, RestrictedUq.E_eq_dividedPower R ℚ 1 i r hr]
  refine congrArg (RestrictedUq.otherEquiv C ℚ 1) ((KacMoody.map_dividedPower ψ _ r).trans ?_)
  rw [KacMoody.EnvelopingPos.lift_e, dividedPowerB, one_pow, qFactorial_one_unit,
    Ring.inverse_eq_inv', KacMoody.dividedPowerB]

end SharedLemmasB
