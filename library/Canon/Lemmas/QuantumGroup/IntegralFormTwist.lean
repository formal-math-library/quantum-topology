/-
The automorphism of a quantum group that multiplies the Chevalley generators by torus elements.
-/
import Canon.Lemmas.QuantumGroup.IntegralFormHopf

/-!
# Twisting the Chevalley generators by the torus

For an integer `c` the quantum group `U_q(𝔤)` has the automorphism

* `E_i ↦ E_i K_i ^ (-c)`, `F_i ↦ K_i ^ c F_i`, `K_μ ↦ K_μ`,

and the automorphisms of `c` and `-c` are inverse to each other.  The automorphism of `c = 1`
carries the coproduct `E_i ↦ E_i ⊗ K_i + 1 ⊗ E_i`, `F_i ↦ F_i ⊗ 1 + K_i⁻¹ ⊗ F_i` to the other
usual one.

If `q` and `q⁻¹` come from the coefficient ring `A`, these automorphisms preserve Lusztig's
integral form over `A`, since the `n`-th divided power of `E_i K_i ^ (-c)` is
`q_i ^ (-c n (n - 1)) E_i ^ (n) K_i ^ (-c n)`.

## Main definitions

* `QuantumGroup.Uq.torusTwistHom`: the automorphism of `U_q(𝔤)` as an algebra map.
* `QuantumGroup.Uq.twistLusztigForm`: the automorphism of `c = 1` on the integral form.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]

section Hom

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- `K_i^c F_i E_j K_j^(-c)` with the torus elements moved to the right. -/
theorem K_mul_F_mul_E_mul_K (c : ℤ) (i j : I) :
    K k q R (c • R.root i) * F k q R i * (E k q R j * K k q R (-(c • R.root j))) =
      ((q ^ (c * (R.pairing j (R.root i) - R.pairing i (R.root i))) : kˣ) : k) •
        (F k q R i * E k q R j * K k q R (c • R.root i - c • R.root j)) := by
  rw [K_mul_F, smul_mul_assoc, mul_assoc (F k q R i), ← mul_assoc (K k q R (c • R.root i)),
    K_mul_E, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc (E k q R j), K_mul_K,
    ← sub_eq_add_neg, ← mul_assoc, ← Units.val_mul, ← zpow_add, map_zsmul, map_zsmul]
  congr 3
  simp only [smul_eq_mul]
  ring

/-- `E_j K_j^(-c) K_i^c F_i` with the torus elements moved to the right. -/
theorem E_mul_K_mul_K_mul_F (c : ℤ) (i j : I) :
    E k q R j * K k q R (-(c • R.root j)) * (K k q R (c • R.root i) * F k q R i) =
      ((q ^ (c * (R.pairing i (R.root j) - R.pairing i (R.root i))) : kˣ) : k) •
        (E k q R j * F k q R i * K k q R (c • R.root i - c • R.root j)) := by
  rw [mul_assoc, ← mul_assoc (K k q R (-(c • R.root j))), K_mul_K, neg_add_eq_sub, K_mul_F,
    mul_smul_comm, ← mul_assoc, map_sub, map_zsmul, map_zsmul]
  congr 3
  simp only [smul_eq_mul]
  ring

/-- The elements `E_i K_i^(-c)` satisfy the quantum Serre relations. -/
theorem qSerre_E_mul_K (c : ℤ) {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (E k q R i * K k q R (-(c • R.root i)))
      (E k q R j * K k q R (-(c • R.root j))) = 0 := by
  refine qSerre_mul_right_eq_zero _ _ (K_mul_E _ i) (K_mul_E _ j) ?_ (K_comm _ _) (qSerre_E hij)
  rw [K_mul_E, map_neg, map_neg, map_zsmul, map_zsmul, pairing_root_comm]

/-- The elements `K_i^c F_i` satisfy the quantum Serre relations. -/
theorem qSerre_K_mul_F (c : ℤ) {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (K k q R (c • R.root i) * F k q R i)
      (K k q R (c • R.root j) * F k q R j) = 0 := by
  rw [K_mul_F, K_mul_F, ← mul_smul_comm, ← mul_smul_comm]
  refine qSerre_mul_right_eq_zero (a := ((q ^ (-R.pairing i (c • R.root i)) : kˣ) : k))
    (b := ((q ^ (-R.pairing j (c • R.root i)) : kˣ) : k)) _ _ ?_ ?_ ?_ ?_ (qSerre_F hij)
  · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm]
  · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm]
  · rw [smul_mul_assoc, K_mul_F, mul_smul_comm, smul_comm, map_zsmul _ c (R.root j),
      map_zsmul _ c (R.root i), pairing_root_comm]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, K_comm, mul_comm]

variable (k q R) in
/-- The algebra map `E_i ↦ E_i K_i^(-c)`, `F_i ↦ K_i^c F_i`, `K_μ ↦ K_μ` of `U_q(𝔤)`. -/
noncomputable def torusTwistHom (c : ℤ) : Uq k q R →ₐ[k] Uq k q R :=
  lift (fun i => E k q R i * K k q R (-(c • R.root i)))
    (fun i => K k q R (c • R.root i) * F k q R i) (K k q R) K_zero K_mul_K
    (fun μ i => by
      rw [← mul_assoc, K_mul_E, smul_mul_assoc, mul_assoc, mul_assoc, K_comm])
    (fun μ i => by
      rw [← mul_assoc, K_comm, mul_assoc, K_mul_F, mul_smul_comm, mul_assoc])
    (fun i => by
      rw [K_mul_F_mul_E_mul_K, E_mul_K_mul_K_mul_F, sub_self, sub_self, mul_zero, zpow_zero,
        Units.val_one, one_smul, one_smul, K_zero, mul_one, mul_one, E_mul_F_sub])
    (fun i j hij => by
      rw [K_mul_F_mul_E_mul_K, E_mul_K_mul_K_mul_F, pairing_root_comm, E_mul_F_comm hij])
    (fun _ _ => qSerre_E_mul_K c) (fun _ _ => qSerre_K_mul_F c)

/-- The twisted generator `E_i K_i^(-c)`. -/
@[simp]
theorem torusTwistHom_E (c : ℤ) (i : I) :
    torusTwistHom k q R c (E k q R i) = E k q R i * K k q R (-(c • R.root i)) :=
  lift_E ..

/-- The twisted generator `K_i^c F_i`. -/
@[simp]
theorem torusTwistHom_F (c : ℤ) (i : I) :
    torusTwistHom k q R c (F k q R i) = K k q R (c • R.root i) * F k q R i :=
  lift_F ..

/-- The torus is fixed. -/
@[simp]
theorem torusTwistHom_K (c : ℤ) (μ : Λ) : torusTwistHom k q R c (K k q R μ) = K k q R μ :=
  lift_K ..

/-- The automorphisms of `c` and `-c` are inverse to each other. -/
theorem torusTwistHom_comp_neg (c : ℤ) :
    (torusTwistHom k q R c).comp (torusTwistHom k q R (-c)) = AlgHom.id k (Uq k q R) := by
  apply hom_ext <;> intro i
  · rw [AlgHom.comp_apply, torusTwistHom_E, map_mul, torusTwistHom_E, torusTwistHom_K, mul_assoc,
      K_mul_K, neg_zsmul, neg_neg, neg_add_cancel, K_zero, mul_one, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, torusTwistHom_F, map_mul, torusTwistHom_F, torusTwistHom_K, ← mul_assoc,
      K_mul_K, neg_zsmul, neg_add_cancel, K_zero, one_mul, AlgHom.id_apply]
  · rw [AlgHom.comp_apply, torusTwistHom_K, torusTwistHom_K, AlgHom.id_apply]

end Hom

section IntegralForm

variable {A : Type*} [CommRing A] {k : Type*} [Field k] [Algebra A k] {q : kˣ}
variable {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The divided powers of `E_i K_i^(-c)` lie in the integral form: they are
`q_i^(-c n (n - 1)) E_i^(n) K_i^(-c n)`. -/
theorem dividedPower_E_mul_K_mem (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (c : ℤ) (i : I) (n : ℕ) :
    dividedPowerB (q ^ C.d i) (E k q R i * K k q R (-(c • R.root i))) n ∈
      lusztigFormOver A q R := by
  have := isScalarTower A q R
  have h : K k q R (-(c • R.root i)) * E k q R i =
      ((((q ^ C.d i) ^ (-c) : kˣ) : k) ^ 2) • (E k q R i * K k q R (-(c • R.root i))) := by
    rw [K_mul_E, map_neg, map_zsmul, pairing_root_self, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast q (C.d i), ← zpow_natCast _ 2, ← zpow_mul, ← zpow_mul]
    congr 3
    push_cast
    rw [smul_eq_mul]
    ring
  rw [dividedPower_eq_inv_smul, mul_pow_of_qcomm _ h, smul_comm, ← smul_mul_assoc,
    ← dividedPower_eq_inv_smul]
  refine smul_mem_of_mem_range _ ?_
    (mul_mem (dividedPower_E_mem_lusztigForm i n) (pow_mem (K_mem_lusztigForm _) n))
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast q (C.d i), ← zpow_natCast, ← zpow_mul,
    ← zpow_mul]
  exact zpow_mem_range_algebraMap hq hq' _

/-- The divided powers of `K_i^c F_i` lie in the integral form: they are
`q_i^(c n (n - 1)) K_i^(c n) F_i^(n)`. -/
theorem dividedPower_K_mul_F_mem (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (c : ℤ) (i : I) (n : ℕ) :
    dividedPowerB (q ^ C.d i) (K k q R (c • R.root i) * F k q R i) n ∈
      lusztigFormOver A q R := by
  have := isScalarTower A q R
  have h : F k q R i * K k q R (c • R.root i) =
      ((((q ^ C.d i) ^ c : kˣ) : k) ^ 2) • (K k q R (c • R.root i) * F k q R i) := by
    rw [K_mul_F, map_zsmul, pairing_root_self, ← Units.val_pow_eq_pow_val,
      ← zpow_natCast q (C.d i), ← zpow_natCast _ 2, ← zpow_mul, ← zpow_mul, smul_smul,
      ← Units.val_mul, ← zpow_add]
    conv_lhs => rw [← one_smul k (F k q R i * K k q R (c • R.root i)), ← Units.val_one,
      ← zpow_zero q]
    congr 3
    push_cast
    rw [smul_eq_mul]
    ring
  rw [dividedPower_eq_inv_smul, mul_pow_of_qcomm _ h, smul_comm, ← mul_smul_comm,
    ← dividedPower_eq_inv_smul]
  refine smul_mem_of_mem_range _ ?_
    (mul_mem (pow_mem (K_mem_lusztigForm _) n) (dividedPower_F_mem_lusztigForm i n))
  rw [← Units.val_pow_eq_pow_val, ← zpow_natCast q (C.d i), ← zpow_natCast, ← zpow_mul,
    ← zpow_mul]
  exact zpow_mem_range_algebraMap hq hq' _

/-- The twist of the generators by the torus maps Lusztig's integral form into itself. -/
theorem torusTwistHom_mem_lusztigForm (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (c : ℤ) {x : Uq k q R}
    (hx : x ∈ lusztigFormOver A q R) : torusTwistHom k q R c x ∈ lusztigFormOver A q R := by
  have := isScalarTower A q R
  have h : (lusztigFormOver A q R).map ((torusTwistHom k q R c).restrictScalars A) ≤
      lusztigFormOver A q R := by
    rw [lusztigFormOver, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨g, (⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩, rfl⟩
    · change torusTwistHom k q R c _ ∈ _
      rw [map_dividedPower, torusTwistHom_E]
      exact dividedPower_E_mul_K_mem hq hq' c i n
    · change torusTwistHom k q R c _ ∈ _
      rw [map_dividedPower, torusTwistHom_F]
      exact dividedPower_K_mul_F_mem hq hq' c i n
    · change torusTwistHom k q R c _ ∈ _
      rw [torusTwistHom_K]
      exact K_mem_lusztigForm μ
  exact h ⟨x, hx, rfl⟩

variable (A q R)

/-- The twist of the generators by the torus on Lusztig's integral form, as an algebra map over
the coefficient ring. -/
noncomputable def torusTwistLusztigFormHom (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (c : ℤ) :
    lusztigFormOver A q R →ₐ[A] lusztigFormOver A q R :=
  haveI := isScalarTower A q R
  (((torusTwistHom k q R c).restrictScalars A).comp (lusztigFormOver A q R).val).codRestrict
    (lusztigFormOver A q R) fun x => torusTwistHom_mem_lusztigForm hq hq' c x.2

/-- The automorphism `E_i ↦ E_i K_i⁻¹`, `F_i ↦ K_i F_i`, `K_μ ↦ K_μ` of Lusztig's integral form
over a ring `A` that contains `q` and `q⁻¹`. -/
noncomputable def twistLusztigForm (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) :
    lusztigFormOver A q R ≃ₐ[A] lusztigFormOver A q R :=
  AlgEquiv.ofAlgHom (torusTwistLusztigFormHom A q R hq hq' 1)
    (torusTwistLusztigFormHom A q R hq hq' (-1))
    (by
      ext x
      exact congrArg (fun f : Uq k q R →ₐ[k] Uq k q R => f x) (torusTwistHom_comp_neg 1))
    (by
      ext x
      have h := torusTwistHom_comp_neg (k := k) (q := q) (R := R) (-1)
      rw [neg_neg] at h
      exact congrArg (fun f : Uq k q R →ₐ[k] Uq k q R => f x) h)

/-- The automorphism of the integral form acts as the automorphism of `U_q(𝔤)`. -/
theorem coe_twistLusztigForm (hq : (q : k) ∈ (algebraMap A k).range)
    (hq' : ((q⁻¹ : kˣ) : k) ∈ (algebraMap A k).range) (x : lusztigFormOver A q R) :
    (twistLusztigForm A q R hq hq' x : Uq k q R) = torusTwistHom k q R 1 x := rfl

end IntegralForm

end Uq

end QuantumGroup
