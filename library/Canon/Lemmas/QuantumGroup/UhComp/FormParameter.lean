/-
The parameters of the h-adic quantum group of an invariant form, in terms of the values of the
form on the simple roots.
-/
import Canon.Lemmas.QuantumGroup.UhComp.FormOfScale
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# The parameters `q_i` of an invariant form

Let `B` be an invariant inner product on the simple roots of a Cartan datum `C` and `t` the
family of its constants, `t κ = B i i / (4 d_i)` for the nodes `i` of the component `κ`.  The
algebra of `B` is the presentation `QuantumGroup.UhComp.ofSeries k C t`, with the parameters
`q_i = e^{d_i t_κ h}`.  This file expresses them in the values of the form.

## Main definitions

* `QuantumGroup.CartanDatum.InvariantForm k C`: the type of the invariant forms.
* `QuantumGroup.CartanDatum.IsFormFamily k C t B`: `t` is the family of the constants of `B`.

## Main statements

* `QuantumGroup.CartanDatum.nsmul_family_of_form`: `d_i · t κ = B i i / 4`.
* `QuantumGroup.CartanDatum.q_family_pow`: `q_i = e^{h B i i / 4}`.
* `QuantumGroup.CartanDatum.q_family_pow_zpow`: `q_i ^ a_ij = e^{h B i j / 2}`.
* `QuantumGroup.CartanDatum.form_apply_of_family_eq_C`: `B i j = 2 c d_i a_ij` for the constant
  `c` of the component of `i`.
* `QuantumGroup.CartanDatum.family_eq_C_of_form_eq`: the constants of the form `2 s d_i a_ij`
  are all equal to `s`.
-/

namespace QuantumGroup

namespace CartanDatum

open PowerSeries

variable {I : Type*} (k : Type*) [CommRing k] [Algebra ℚ k] (C : CartanDatum I)

/-- The invariant inner products on the simple roots of a Cartan datum `C` with values in `k`:
the functions `B` with `B i j = B j i`, `2 * B i j = B i i * a i j` and `B i i` a unit, the type
of the argument `B` of `QuantumGroup.UhComp`. -/
abbrev InvariantForm : Type _ :=
  {B : I → I → k // (∀ i j, B i j = B j i) ∧ (∀ i j, 2 * B i j = B i i * C.cartan i j) ∧
    ∀ i, IsUnit (B i i)}

/-- A family `t` of power series indexed by the components is the family of the constants of
the invariant form `B`: `t κ` is the constant series `B i i / (4 d_i)` for every node `i` of
`κ`, as `C.formConstant k B` is. -/
abbrev IsFormFamily (t : C.Component → k⟦X⟧) (B : C.InvariantForm k) : Prop :=
  ∀ i, t (C.component i) = PowerSeries.C (B.1 i i * algebraMap ℚ k (1 / (4 * C.d i)))

variable (t : C.Component → k⟦X⟧) (B : C.InvariantForm k) (ht : C.IsFormFamily k t B)

include ht in
/-- The multiple `d_i` of the constant of the form on the component of `i` is `B i i / 4`. -/
theorem nsmul_family_of_form (i : I) :
    C.d i • t (C.component i) = PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i) := by
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  rw [ht i, nsmul_eq_mul, ← map_natCast (PowerSeries.C : k →+* k⟦X⟧), ← map_mul,
    mul_left_comm, ← map_natCast (algebraMap ℚ k), ← map_mul, mul_comm]
  congr 3
  field_simp

include ht in
/-- The parameter `q_i = q ^ d_i` of the node `i` is `v_i = e^{h B i i / 4}`. -/
theorem q_family_pow (i : I) :
    UhB.q k (t (C.component i)) ^ C.d i =
      UhB.q k (PowerSeries.C (algebraMap ℚ k 4⁻¹ * B.1 i i)) := by
  rw [← UhB.q_nsmul_eq, nsmul_family_of_form k C t B ht]

include ht in
/-- The power `q_i ^ a_ij` of the parameter of the node `i` is `e^{h B i j / 2}`. -/
theorem q_family_pow_zpow (i j : I) :
    (UhB.q k (t (C.component i)) ^ C.d i) ^ C.cartan i j =
      UhB.q k (PowerSeries.C (algebraMap ℚ k 2⁻¹ * B.1 i j)) := by
  have h2 : algebraMap ℚ k 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have h4 : algebraMap ℚ k 4⁻¹ = algebraMap ℚ k 2⁻¹ * algebraMap ℚ k 2⁻¹ := by
    rw [← map_mul]
    norm_num
  have h : (C.cartan i j : k) * (algebraMap ℚ k 4⁻¹ * B.1 i i) = algebraMap ℚ k 2⁻¹ * B.1 i j :=
    calc (C.cartan i j : k) * (algebraMap ℚ k 4⁻¹ * B.1 i i)
        = algebraMap ℚ k 2⁻¹ * (algebraMap ℚ k 2⁻¹ * (B.1 i i * C.cartan i j)) := by
          rw [h4]
          ring
      _ = algebraMap ℚ k 2⁻¹ * B.1 i j := by
          rw [← B.2.2.1, ← mul_assoc _ 2, h2, one_mul]
  rw [q_family_pow k C t B ht]
  ext1
  rw [UhB.q_zpow_val, UhB.q_val, mul_left_comm, ← map_mul, h]

include ht in
/-- The form in terms of its constants: `B i j = 2 c d_i a_ij` when `c` is the constant of the
form on the component of `i`. -/
theorem form_apply_of_family_eq_C (i j : I) (c : k) (hc : t (C.component i) = PowerSeries.C c) :
    B.1 i j = 2 * c * (C.d i : k) * (C.cartan i j : k) := by
  have hd : (C.d i : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have h2 : algebraMap ℚ k 2⁻¹ * 2 = 1 := by
    rw [← map_ofNat (algebraMap ℚ k) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
  have e : algebraMap ℚ k (1 / (4 * C.d i)) * (2 * (C.d i : k)) = algebraMap ℚ k 2⁻¹ := by
    rw [← map_natCast (algebraMap ℚ k), ← map_ofNat (algebraMap ℚ k) 2, ← map_mul, ← map_mul]
    congr 1
    field_simp
    norm_num
  have hc' : c = B.1 i i * algebraMap ℚ k (1 / (4 * C.d i)) :=
    PowerSeries.C_injective (hc.symm.trans (ht i))
  calc B.1 i j = algebraMap ℚ k 2⁻¹ * (2 * B.1 i j) := by rw [← mul_assoc, h2, one_mul]
    _ = algebraMap ℚ k 2⁻¹ * (B.1 i i * (C.cartan i j : k)) := by rw [B.2.2.1]
    _ = B.1 i i * (algebraMap ℚ k (1 / (4 * C.d i)) * (2 * (C.d i : k))) * (C.cartan i j : k) := by
      rw [e]
      ring
    _ = 2 * c * (C.d i : k) * (C.cartan i j : k) := by
      rw [hc']
      ring

include ht in
/-- The constants of the form `B i j = 2 s d_i a_ij` are all equal to `s`. -/
theorem family_eq_C_of_form_eq (s : k)
    (hs : ∀ i j, B.1 i j = 2 * s * (C.d i : k) * (C.cartan i j : k)) (κ : C.Component) :
    t κ = PowerSeries.C s := by
  obtain ⟨i, rfl⟩ := C.component_surjective κ
  have hd : (4 * (C.d i : ℚ)) ≠ 0 :=
    mul_ne_zero four_ne_zero (Nat.cast_ne_zero.2 (C.d_pos i).ne')
  have e : (4 * (C.d i : k)) * algebraMap ℚ k (1 / (4 * C.d i)) = 1 := by
    rw [← map_natCast (algebraMap ℚ k), ← map_ofNat (algebraMap ℚ k) 4, ← map_mul, ← map_mul,
      mul_one_div_cancel hd, map_one]
  rw [ht i, hs i i, C.cartan_diag i,
    show 2 * s * (C.d i : k) * ((2 : ℤ) : k) = s * (4 * (C.d i : k)) by push_cast; ring,
    mul_assoc, e, mul_one]

end CartanDatum

end QuantumGroup
