/-
The quantum groups at `q` and at `q⁻¹`.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.IntegralFree.Parts

/-!
# From the quantum group at `q⁻¹` to the quantum group at `q`

The quantum Serre relations do not change under `q ↦ q⁻¹`, so there are algebra maps from
`U_(q⁻¹)` to `U_q` with `E_i ↦ E_i`, `F_i ↦ F_i`, `K_μ ↦ K_(-μ)` (`Uq.invParameterHom`) and with
`E_i ↦ F_i`, `F_i ↦ E_i`, `K_μ ↦ K_μ` (`Uq.invParameterSwap`).
-/

noncomputable section

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] (k : Type*) [Field k] (q : kˣ)
  {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The `qSerre` expression does not change under `v ↦ v⁻¹`. -/
theorem qSerre_inv_pow {B : Type*} [Ring B] [Algebra k B] (d n : ℕ) (x y : B) :
    qSerre k (q⁻¹ ^ d) n x y = qSerre k (q ^ d) n x y := by
  simp only [inv_pow, qSerre, qBinomial_inv]

/-- The algebra map `U_(q⁻¹) → U_q` with `E_i ↦ E_i`, `F_i ↦ F_i` and `K_μ ↦ K_(-μ)`. -/
def invParameterHom : Uq k q⁻¹ R →ₐ[k] Uq k q R :=
  lift (E k q R) (F k q R) (fun μ => K k q R (-μ)) (by rw [neg_zero, K_zero])
    (fun μ ν => by rw [K_mul_K, ← neg_add])
    (fun μ i => by rw [K_mul_E, map_neg, inv_zpow, zpow_neg])
    (fun μ i => by rw [K_mul_F, map_neg, neg_neg, zpow_neg, inv_zpow, inv_inv])
    (fun i => by
      rw [E_mul_F_sub, inv_pow, inv_inv, neg_neg, ← neg_sub ((q ^ C.d i : kˣ) : k)
        (((q ^ C.d i)⁻¹ : kˣ) : k), inv_neg, neg_smul, ← smul_neg, neg_sub])
    (fun i j hij => E_mul_F_comm hij)
    (fun i j hij => by rw [qSerre_inv_pow, qSerre_E hij])
    (fun i j hij => by rw [qSerre_inv_pow, qSerre_F hij])

/-- The algebra map `U_(q⁻¹) → U_q` with `E_i ↦ F_i`, `F_i ↦ E_i` and `K_μ ↦ K_μ`. -/
def invParameterSwap : Uq k q⁻¹ R →ₐ[k] Uq k q R :=
  lift (F k q R) (E k q R) (K k q R) K_zero K_mul_K
    (fun μ i => by rw [K_mul_F, zpow_neg, inv_zpow])
    (fun μ i => by rw [K_mul_E, zpow_neg, inv_zpow, inv_inv])
    (fun i => by
      rw [← neg_sub (E k q R i * F k q R i), E_mul_F_sub, inv_pow, inv_inv,
        ← neg_sub ((q ^ C.d i : kˣ) : k) (((q ^ C.d i)⁻¹ : kˣ) : k), inv_neg, neg_smul])
    (fun i j hij => (E_mul_F_comm hij.symm).symm)
    (fun i j hij => by rw [qSerre_inv_pow, qSerre_F hij])
    (fun i j hij => by rw [qSerre_inv_pow, qSerre_E hij])

/-- The value on `E_i`. -/
theorem invParameterHom_E (i : I) : invParameterHom k q R (E k q⁻¹ R i) = E k q R i :=
  lift_E ..

/-- The value on `F_i`. -/
theorem invParameterHom_F (i : I) : invParameterHom k q R (F k q⁻¹ R i) = F k q R i :=
  lift_F ..

/-- The value on `K_μ`. -/
theorem invParameterHom_K (μ : Λ) : invParameterHom k q R (K k q⁻¹ R μ) = K k q R (-μ) :=
  lift_K ..

/-- The value on `E_i`. -/
theorem invParameterSwap_E (i : I) : invParameterSwap k q R (E k q⁻¹ R i) = F k q R i :=
  lift_E ..

/-- The value on `F_i`. -/
theorem invParameterSwap_F (i : I) : invParameterSwap k q R (F k q⁻¹ R i) = E k q R i :=
  lift_F ..

/-- The value on `K_μ`. -/
theorem invParameterSwap_K (μ : Λ) : invParameterSwap k q R (K k q⁻¹ R μ) = K k q R μ :=
  lift_K ..

end Uq

end QuantumGroup

end
