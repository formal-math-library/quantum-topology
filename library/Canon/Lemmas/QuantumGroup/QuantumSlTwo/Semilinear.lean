/-
Semilinear ring maps out of the quantum group of `sl₂`.
-/
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.Lemmas.QuantumGroup.Sl2Dot.Presentation

/-!
# Semilinear maps out of `U_q(sl₂)`

Besides its algebra maps, the quantum group `QuantumGroup.QuantumSlTwo q` over a field `k` has
ring maps that act on the scalars through a ring endomorphism `σ` of `k`; the bar involution is
one.  Such a map is given by four elements that satisfy the defining relations at the parameter
`σ q`.

## Main definitions and results

* `QuantumGroup.QuantumSlTwo.semilinearLift`: the ring map, semilinear along `σ`, that a
  quadruple satisfying the relations at `σ q` defines.
* `QuantumGroup.QuantumSlTwo.ringHom_ext_of_semilinear`: two ring maps, semilinear along the
  same `σ`, that agree on `E`, `F`, `K` are equal.
* `QuantumGroup.QuantumSlTwo.Kinv_mul_E_mul_K`, `Kinv_mul_F_mul_K`: conjugation by `K⁻¹`.
-/

universe u v

namespace QuantumGroup

namespace QuantumSlTwo

variable {k : Type u} [Field k] (q : kˣ)

/-- `K⁻¹ E K = q⁻² E` in the quantum group of `sl₂`. -/
theorem Kinv_mul_E_mul_K : Kinv q * E q * K q = ((q : k) ^ 2)⁻¹ • E q := by
  have h := congrArg (fun x => Kinv q * x * K q) (K_mul_E_mul_Kinv q)
  simp only [mul_smul_comm, smul_mul_assoc] at h
  rw [show Kinv q * (K q * E q * Kinv q) * K q = (Kinv q * K q) * E q * (Kinv q * K q) by
    simp only [mul_assoc], Kinv_mul_K, one_mul, mul_one] at h
  conv_rhs => rw [h]
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 q.ne_zero), one_smul]

/-- `K⁻¹ F K = q² F` in the quantum group of `sl₂`. -/
theorem Kinv_mul_F_mul_K : Kinv q * F q * K q = ((q : k) ^ (-2 : ℤ))⁻¹ • F q := by
  have h := congrArg (fun x => Kinv q * x * K q) (K_mul_F_mul_Kinv q)
  simp only [mul_smul_comm, smul_mul_assoc] at h
  rw [show Kinv q * (K q * F q * Kinv q) * K q = (Kinv q * K q) * F q * (Kinv q * K q) by
    simp only [mul_assoc], Kinv_mul_K, one_mul, mul_one] at h
  conv_rhs => rw [h]
  rw [smul_smul, inv_mul_cancel₀ (zpow_ne_zero _ q.ne_zero), one_smul]

section semilinearLift

variable {A : Type v} [Ring A] [Algebra k A] (σ : k →+* k)

/-- The ring map out of the quantum group of `sl₂` that is semilinear along a ring endomorphism
`σ` of the field of scalars and sends `E`, `F`, `K`, `K⁻¹` to elements `e`, `f`, `κ`, `κ'` of a
`k`-algebra: these must satisfy the defining relations with the parameter `q` replaced by
`σ q`. -/
noncomputable def semilinearLift (e f κ κ' : A) (h₁ : κ * κ' = 1) (h₂ : κ' * κ = 1)
    (h₃ : κ * e * κ' = σ (q : k) ^ 2 • e) (h₄ : κ * f * κ' = σ (q : k) ^ (-2 : ℤ) • f)
    (h₅ : e * f - f * e = (σ (q : k) - (σ (q : k))⁻¹)⁻¹ • (κ - κ')) : QuantumSlTwo q →+* A :=
  RingQuot.lift (r := rel q) ⟨IdemSl2.semilinearLift σ ![e, f, κ, κ'], by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simpa using h₁
    · simpa using h₂
    · simpa [IdemSl2.semilinearLift_smul] using h₃
    · simpa [IdemSl2.semilinearLift_smul, map_zpow₀] using h₄
    · simpa [IdemSl2.semilinearLift_smul, map_inv₀] using h₅⟩

variable (e f κ κ' : A) (h₁ : κ * κ' = 1) (h₂ : κ' * κ = 1)
  (h₃ : κ * e * κ' = σ (q : k) ^ 2 • e) (h₄ : κ * f * κ' = σ (q : k) ^ (-2 : ℤ) • f)
  (h₅ : e * f - f * e = (σ (q : k) - (σ (q : k))⁻¹)⁻¹ • (κ - κ'))

/-- The semilinear lift, on the class of an element of the free algebra. -/
theorem semilinearLift_mk (x : FreeAlgebra k (Fin 4)) :
    semilinearLift q σ e f κ κ' h₁ h₂ h₃ h₄ h₅ (mk q x) =
      IdemSl2.semilinearLift σ ![e, f, κ, κ'] x := by
  have h : mk q x = RingQuot.mkRingHom (rel q) x := by
    rw [mk, ← RingQuot.mkAlgHom_coe k]
    rfl
  rw [h]
  exact RingQuot.lift_mkRingHom_apply _ _ x

/-- The semilinear lift sends `E` to `e`. -/
@[simp]
theorem semilinearLift_E : semilinearLift q σ e f κ κ' h₁ h₂ h₃ h₄ h₅ (E q) = e := by
  simp [E, semilinearLift_mk]

/-- The semilinear lift sends `F` to `f`. -/
@[simp]
theorem semilinearLift_F : semilinearLift q σ e f κ κ' h₁ h₂ h₃ h₄ h₅ (F q) = f := by
  simp [F, semilinearLift_mk]

/-- The semilinear lift sends `K` to `κ`. -/
@[simp]
theorem semilinearLift_K : semilinearLift q σ e f κ κ' h₁ h₂ h₃ h₄ h₅ (K q) = κ := by
  simp [K, semilinearLift_mk]

/-- The semilinear lift sends `K⁻¹` to `κ'`. -/
@[simp]
theorem semilinearLift_Kinv : semilinearLift q σ e f κ κ' h₁ h₂ h₃ h₄ h₅ (Kinv q) = κ' := by
  simp [Kinv, semilinearLift_mk]

/-- The semilinear lift is semilinear along `σ`. -/
theorem semilinearLift_smul (c : k) (x : QuantumSlTwo q) :
    semilinearLift q σ e f κ κ' h₁ h₂ h₃ h₄ h₅ (c • x) =
      σ c • semilinearLift q σ e f κ κ' h₁ h₂ h₃ h₄ h₅ x := by
  obtain ⟨y, rfl⟩ := mk_surjective q x
  rw [← map_smul, semilinearLift_mk, semilinearLift_mk, IdemSl2.semilinearLift_smul]

variable {q σ} in
/-- Two ring maps out of the quantum group of `sl₂` that are semilinear along the same ring
endomorphism of the scalars and agree on `E`, `F` and `K` are equal. -/
theorem ringHom_ext_of_semilinear {φ ψ : QuantumSlTwo q →+* A}
    (hφ : ∀ (c : k) (x : QuantumSlTwo q), φ (c • x) = σ c • φ x)
    (hψ : ∀ (c : k) (x : QuantumSlTwo q), ψ (c • x) = σ c • ψ x)
    (hE : φ (E q) = ψ (E q)) (hF : φ (F q) = ψ (F q)) (hK : φ (K q) = ψ (K q)) : φ = ψ := by
  have hKinv : φ (Kinv q) = ψ (Kinv q) := by
    calc φ (Kinv q) = φ (Kinv q) * (ψ (K q) * ψ (Kinv q)) := by
          rw [← map_mul, K_mul_Kinv, map_one, mul_one]
      _ = φ (Kinv q) * φ (K q) * ψ (Kinv q) := by rw [hK, mul_assoc]
      _ = ψ (Kinv q) := by rw [← map_mul, Kinv_mul_K, map_one, one_mul]
  ext x
  obtain ⟨y, rfl⟩ := mk_surjective q x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, hφ, hψ, map_one, map_one]
  | grade1 i =>
    fin_cases i
    · exact hE
    · exact hF
    · exact hK
    · exact hKinv
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

end semilinearLift

end QuantumSlTwo

end QuantumGroup
