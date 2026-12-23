/-
The coproduct of the quantum group with the torus inverted.
-/
import Canon.Lemmas.QuantumGroup.HopfOpposite
import Mathlib.LinearAlgebra.TensorProduct.Opposite

/-!
# The coproduct of `U_q(𝔤)` with `K_i` and `K_i⁻¹` exchanged

The algebra `QuantumGroup.Uq k q R` has an anti-automorphism that fixes the `E_i` and the `F_i`
and sends `K_μ` to `K_(-μ)` (`Uq.invAntiHom`).  It carries the Hopf algebra structure of
`Canon.QuantumGroup.Hopf` to a third one, in which `K_i` and `K_i⁻¹` have changed places:

* `Δ'' E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ'' F_i = F_i ⊗ 1 + K_i ⊗ F_i`, `Δ'' K_μ = K_μ ⊗ K_μ`;
* `S'' E_i = -E_i K_i`, `S'' F_i = -K_i⁻¹ F_i`, `S'' K_μ = K_(-μ)`;

the counit is the same.

## Main results

* `Uq.comulInv`, `Uq.antipodeInv`: this coproduct and its antipode, as lifts of their values on
  the generators; the values satisfy the defining relations because they are the values of the
  coproduct, and of the antipode of the opposite coproduct, conjugated by the anti-automorphism
  (`Uq.invComul`, `Uq.invAntipode`).
* `Uq.comulInv_coassoc`, `Uq.counit_rTensor_comulInv`, `Uq.counit_lTensor_comulInv`,
  `Uq.antipodeInv_left`, `Uq.antipodeInv_right`: the Hopf algebra axioms.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]

section Values

variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The anti-automorphism of `U_q(𝔤)` that fixes the `E_i` and the `F_i` and inverts the `K_μ`,
as an algebra map to the opposite algebra. -/
noncomputable def invAntiHom : Uq k q R →ₐ[k] (Uq k q R)ᵐᵒᵖ :=
  lift (fun i => MulOpposite.op (E k q R i)) (fun i => MulOpposite.op (F k q R i))
    (fun μ => MulOpposite.op (K k q R (-μ))) (by simp [K_zero])
    (fun μ ν => by rw [← MulOpposite.op_mul, K_mul_K, neg_add, add_comm])
    (fun μ i => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul, K_mul_E, smul_smul,
        ← Units.val_mul, ← zpow_add, map_neg, add_neg_cancel, zpow_zero, Units.val_one, one_smul])
    (fun μ i => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_smul, K_mul_F, smul_smul,
        ← Units.val_mul, ← zpow_add, map_neg, neg_neg, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul])
    (fun i => by
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_sub,
        ← MulOpposite.op_smul, neg_neg, ← neg_sub (E k q R i * F k q R i), E_mul_F_sub,
        ← smul_neg, neg_sub])
    (fun i j hij => by rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, E_mul_F_comm hij])
    (fun i j hij => qSerre_op_eq_zero _ _ (qSerre_E hij))
    (fun i j hij => qSerre_op_eq_zero _ _ (qSerre_F hij))

variable {k q R}

/-- The anti-automorphism fixes `E_i`. -/
@[simp]
theorem invAntiHom_E (i : I) : invAntiHom k q R (E k q R i) = MulOpposite.op (E k q R i) :=
  lift_E ..

/-- The anti-automorphism fixes `F_i`. -/
@[simp]
theorem invAntiHom_F (i : I) : invAntiHom k q R (F k q R i) = MulOpposite.op (F k q R i) :=
  lift_F ..

/-- The anti-automorphism sends `K_μ` to `K_(-μ)`. -/
@[simp]
theorem invAntiHom_K (μ : Λ) : invAntiHom k q R (K k q R μ) = MulOpposite.op (K k q R (-μ)) :=
  lift_K ..

variable (k q R)

/-- The value on `E i` of the coproduct with `K_i` and `K_i⁻¹` exchanged:
`E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
noncomputable def comulInvE (i : I) : Uq k q R ⊗[k] Uq k q R :=
  E k q R i ⊗ₜ[k] K k q R (-R.root i) + 1 ⊗ₜ[k] E k q R i

/-- The value on `F i` of the coproduct with `K_i` and `K_i⁻¹` exchanged:
`F_i ⊗ 1 + K_i ⊗ F_i`. -/
noncomputable def comulInvF (i : I) : Uq k q R ⊗[k] Uq k q R :=
  F k q R i ⊗ₜ[k] 1 + K k q R (R.root i) ⊗ₜ[k] F k q R i

/-- The value on `E i` of the antipode of the coproduct with `K_i` and `K_i⁻¹` exchanged, in the
opposite algebra: `-E_i K_i`. -/
noncomputable def antipodeInvE (i : I) : (Uq k q R)ᵐᵒᵖ :=
  MulOpposite.op (-(E k q R i * K k q R (R.root i)))

/-- The value on `F i` of the antipode of the coproduct with `K_i` and `K_i⁻¹` exchanged, in the
opposite algebra: `-K_i⁻¹ F_i`. -/
noncomputable def antipodeInvF (i : I) : (Uq k q R)ᵐᵒᵖ :=
  MulOpposite.op (-(K k q R (-R.root i) * F k q R i))

/-- The coproduct conjugated by the anti-automorphism that inverts the `K_μ`. -/
noncomputable def invComul : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R :=
  (AlgHom.opComm ((Algebra.TensorProduct.opAlgEquiv k k (Uq k q R) (Uq k q R)).toAlgHom.comp
    (Algebra.TensorProduct.map (invAntiHom k q R) (invAntiHom k q R)))).comp
      ((AlgHom.op (comul k q R)).comp (invAntiHom k q R))

/-- The antipode of the opposite coproduct conjugated by the anti-automorphism that inverts the
`K_μ`. -/
noncomputable def invAntipode : Uq k q R →ₐ[k] (Uq k q R)ᵐᵒᵖ :=
  (invAntiHom k q R).comp ((AlgHom.opComm (antipodeOp k q R)).comp (invAntiHom k q R))

variable {k q R}

/-- The conjugated coproduct of `E_i` is `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
theorem invComul_E (i : I) : invComul k q R (E k q R i) = comulInvE k q R i := by
  simp [invComul, comulInvE]

/-- The conjugated coproduct of `F_i` is `F_i ⊗ 1 + K_i ⊗ F_i`. -/
theorem invComul_F (i : I) : invComul k q R (F k q R i) = comulInvF k q R i := by
  simp [invComul, comulInvF]

/-- The conjugated coproduct of `K_μ` is `K_μ ⊗ K_μ`. -/
theorem invComul_K (μ : Λ) : invComul k q R (K k q R μ) = comulK k q R μ := by
  simp [invComul, comulK]

/-- The conjugated antipode of `E_i` is `-E_i K_i`. -/
theorem invAntipode_E (i : I) : invAntipode k q R (E k q R i) = antipodeInvE k q R i := by
  simp [invAntipode, antipodeInvE]

/-- The conjugated antipode of `F_i` is `-K_i⁻¹ F_i`. -/
theorem invAntipode_F (i : I) : invAntipode k q R (F k q R i) = antipodeInvF k q R i := by
  simp [invAntipode, antipodeInvF]

/-- The conjugated antipode of `K_μ` is `K_(-μ)`. -/
theorem invAntipode_K (μ : Λ) : invAntipode k q R (K k q R μ) = antipodeK k q R μ := by
  simp [invAntipode, antipodeK]

/-- The values of the coproduct with `K_i` and `K_i⁻¹` exchanged satisfy
`K_μ E_i = q^(pairing i μ) E_i K_μ`. -/
theorem comulK_mul_comulInvE (μ : Λ) (i : I) :
    comulK k q R μ * comulInvE k q R i =
      ((q ^ R.pairing i μ : kˣ) : k) • (comulInvE k q R i * comulK k q R μ) := by
  rw [← invComul_K, ← invComul_E]
  exact map_K_mul_map_E _ μ i

/-- The values of the coproduct with `K_i` and `K_i⁻¹` exchanged satisfy
`K_μ F_i = q^(-pairing i μ) F_i K_μ`. -/
theorem comulK_mul_comulInvF (μ : Λ) (i : I) :
    comulK k q R μ * comulInvF k q R i =
      ((q ^ (-R.pairing i μ) : kˣ) : k) • (comulInvF k q R i * comulK k q R μ) := by
  rw [← invComul_K, ← invComul_F]
  exact map_K_mul_map_F _ μ i

/-- The values of the coproduct with `K_i` and `K_i⁻¹` exchanged satisfy
`E_i F_i - F_i E_i = (q_i - q_i⁻¹)⁻¹ (K_i - K_i⁻¹)`. -/
theorem comulInvE_mul_comulInvF_sub (i : I) :
    comulInvE k q R i * comulInvF k q R i - comulInvF k q R i * comulInvE k q R i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (comulK k q R (R.root i) - comulK k q R (-R.root i)) := by
  rw [← invComul_K, ← invComul_K, ← invComul_E, ← invComul_F]
  exact map_E_mul_map_F_sub _ i

/-- The values of the coproduct with `K_i` and `K_i⁻¹` exchanged on `E_i` and `F_j` commute for
`i ≠ j`. -/
theorem comulInvE_mul_comulInvF_comm {i j : I} (hij : i ≠ j) :
    comulInvE k q R i * comulInvF k q R j = comulInvF k q R j * comulInvE k q R i := by
  rw [← invComul_E, ← invComul_F]
  exact map_E_mul_map_F_comm _ hij

/-- The values of the coproduct with `K_i` and `K_i⁻¹` exchanged on the `E_i` satisfy the quantum
Serre relations. -/
theorem qSerre_comulInvE {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (comulInvE k q R i) (comulInvE k q R j) = 0 := by
  rw [← invComul_E, ← invComul_E]
  exact qSerre_map_E _ hij

/-- The values of the coproduct with `K_i` and `K_i⁻¹` exchanged on the `F_i` satisfy the quantum
Serre relations. -/
theorem qSerre_comulInvF {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (comulInvF k q R i) (comulInvF k q R j) = 0 := by
  rw [← invComul_F, ← invComul_F]
  exact qSerre_map_F _ hij

/-- The values of the antipode that goes with it satisfy, in the opposite algebra,
`K_μ E_i = q^(pairing i μ) E_i K_μ`. -/
theorem antipodeK_mul_antipodeInvE (μ : Λ) (i : I) :
    antipodeK k q R μ * antipodeInvE k q R i =
      ((q ^ R.pairing i μ : kˣ) : k) • (antipodeInvE k q R i * antipodeK k q R μ) := by
  rw [← invAntipode_K, ← invAntipode_E]
  exact map_K_mul_map_E _ μ i

/-- The values of the antipode that goes with it satisfy, in the opposite algebra,
`K_μ F_i = q^(-pairing i μ) F_i K_μ`. -/
theorem antipodeK_mul_antipodeInvF (μ : Λ) (i : I) :
    antipodeK k q R μ * antipodeInvF k q R i =
      ((q ^ (-R.pairing i μ) : kˣ) : k) • (antipodeInvF k q R i * antipodeK k q R μ) := by
  rw [← invAntipode_K, ← invAntipode_F]
  exact map_K_mul_map_F _ μ i

/-- The values of the antipode that goes with it satisfy, in the opposite algebra,
`E_i F_i - F_i E_i = (q_i - q_i⁻¹)⁻¹ (K_i - K_i⁻¹)`. -/
theorem antipodeInvE_mul_antipodeInvF_sub (i : I) :
    antipodeInvE k q R i * antipodeInvF k q R i - antipodeInvF k q R i * antipodeInvE k q R i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (antipodeK k q R (R.root i) - antipodeK k q R (-R.root i)) := by
  rw [← invAntipode_K, ← invAntipode_K, ← invAntipode_E,
    ← invAntipode_F]
  exact map_E_mul_map_F_sub _ i

/-- The values of the antipode that goes with it on `E_i` and `F_j` commute for
`i ≠ j`. -/
theorem antipodeInvE_mul_antipodeInvF_comm {i j : I} (hij : i ≠ j) :
    antipodeInvE k q R i * antipodeInvF k q R j = antipodeInvF k q R j * antipodeInvE k q R i := by
  rw [← invAntipode_E, ← invAntipode_F]
  exact map_E_mul_map_F_comm _ hij

/-- The values of the antipode that goes with it on the `E_i` satisfy, in the opposite
algebra, the quantum Serre relations. -/
theorem qSerre_antipodeInvE {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (antipodeInvE k q R i) (antipodeInvE k q R j) = 0 := by
  rw [← invAntipode_E, ← invAntipode_E]
  exact qSerre_map_E _ hij

/-- The values of the antipode that goes with it on the `F_i` satisfy, in the opposite
algebra, the quantum Serre relations. -/
theorem qSerre_antipodeInvF {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (antipodeInvF k q R i) (antipodeInvF k q R j) = 0 := by
  rw [← invAntipode_F, ← invAntipode_F]
  exact qSerre_map_F _ hij

end Values

section Maps

variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The coproduct `Δ''` of `U_q(𝔤)` with `K_i` and `K_i⁻¹` exchanged: the algebra map
`U_q(𝔤) → U_q(𝔤) ⊗ U_q(𝔤)` with `Δ'' E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`,
`Δ'' F_i = F_i ⊗ 1 + K_i ⊗ F_i` and `Δ'' K_μ = K_μ ⊗ K_μ`. -/
noncomputable def comulInv : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R :=
  lift (comulInvE k q R) (comulInvF k q R) (comulK k q R) comulK_zero comulK_mul_comulK
    comulK_mul_comulInvE comulK_mul_comulInvF comulInvE_mul_comulInvF_sub
    (fun _ _ => comulInvE_mul_comulInvF_comm) (fun _ _ => qSerre_comulInvE)
    (fun _ _ => qSerre_comulInvF)

/-- The antipode `S''` of the coproduct with `K_i` and `K_i⁻¹` exchanged, as an algebra map from
`U_q(𝔤)` to its opposite algebra: `S'' E_i = -E_i K_i`, `S'' F_i = -K_i⁻¹ F_i` and
`S'' K_μ = K_(-μ)`. -/
noncomputable def antipodeInv : Uq k q R →ₐ[k] (Uq k q R)ᵐᵒᵖ :=
  lift (antipodeInvE k q R) (antipodeInvF k q R) (antipodeK k q R) antipodeK_zero
    antipodeK_mul_antipodeK antipodeK_mul_antipodeInvE antipodeK_mul_antipodeInvF
    antipodeInvE_mul_antipodeInvF_sub (fun _ _ => antipodeInvE_mul_antipodeInvF_comm)
    (fun _ _ => qSerre_antipodeInvE) (fun _ _ => qSerre_antipodeInvF)

end Maps

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- `Δ'' E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
@[simp]
theorem comulInv_E (i : I) :
    comulInv k q R (E k q R i) = E k q R i ⊗ₜ[k] K k q R (-R.root i) + 1 ⊗ₜ[k] E k q R i :=
  lift_E ..

/-- `Δ'' F_i = F_i ⊗ 1 + K_i ⊗ F_i`. -/
@[simp]
theorem comulInv_F (i : I) :
    comulInv k q R (F k q R i) = F k q R i ⊗ₜ[k] 1 + K k q R (R.root i) ⊗ₜ[k] F k q R i :=
  lift_F ..

/-- `Δ'' K_μ = K_μ ⊗ K_μ`. -/
@[simp]
theorem comulInv_K (μ : Λ) : comulInv k q R (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ :=
  lift_K ..

/-- `S'' E_i = -E_i K_i`, in the opposite algebra. -/
@[simp]
theorem antipodeInv_E (i : I) :
    antipodeInv k q R (E k q R i) = MulOpposite.op (-(E k q R i * K k q R (R.root i))) :=
  lift_E ..

/-- `S'' F_i = -K_i⁻¹ F_i`, in the opposite algebra. -/
@[simp]
theorem antipodeInv_F (i : I) :
    antipodeInv k q R (F k q R i) = MulOpposite.op (-(K k q R (-R.root i) * F k q R i)) :=
  lift_F ..

/-- `S'' K_μ = K_(-μ)`, in the opposite algebra. -/
@[simp]
theorem antipodeInv_K (μ : Λ) : antipodeInv k q R (K k q R μ) = MulOpposite.op (K k q R (-μ)) :=
  lift_K ..

/-- The coproduct with `K_i` and `K_i⁻¹` exchanged is coassociative. -/
theorem comulInv_coassoc :
    (Algebra.TensorProduct.assoc k k k (Uq k q R) (Uq k q R) (Uq k q R)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comulInv k q R) (.id k (Uq k q R))).comp (comulInv k q R)) =
      (Algebra.TensorProduct.map (.id k (Uq k q R)) (comulInv k q R)).comp (comulInv k q R) := by
  apply hom_ext <;> intro <;>
    simp [TensorProduct.tmul_add, TensorProduct.add_tmul, Algebra.TensorProduct.one_def,
      add_assoc]

/-- The counit of `U_q(𝔤)` is a left unit for the coproduct with `K_i` and `K_i⁻¹` exchanged. -/
theorem counit_rTensor_comulInv :
    (Algebra.TensorProduct.map (counit k q R) (.id k (Uq k q R))).comp (comulInv k q R) =
      (Algebra.TensorProduct.lid k (Uq k q R)).symm := by
  apply hom_ext <;> intro <;> simp

/-- The counit of `U_q(𝔤)` is a right unit for the coproduct with `K_i` and `K_i⁻¹` exchanged. -/
theorem counit_lTensor_comulInv :
    (Algebra.TensorProduct.map (.id k (Uq k q R)) (counit k q R)).comp (comulInv k q R) =
      (Algebra.TensorProduct.rid k k (Uq k q R)).symm := by
  apply hom_ext <;> intro <;> simp

/-- The antipode identity `∑ S''(a₁) a₂ = ε(a)` for the coproduct with `K_i` and `K_i⁻¹`
exchanged. -/
theorem antipodeInv_left (a : Uq k q R) :
    LinearMap.mul' k (Uq k q R)
        ((Hopf.antiHomLinear (antipodeInv k q R)).rTensor _ (comulInv k q R a)) =
      algebraMap k (Uq k q R) (counit k q R a) := by
  induction a using induction_on with
  | algebraMap r => exact Hopf.antipode_left_algebraMap _ _ _ r
  | E i => simp [mul_assoc, K_mul_K_neg]
  | F i => simp
  | K μ => simp [K_neg_mul_K]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => exact Hopf.antipode_left_mul _ _ _ hx hy

/-- The antipode identity `∑ a₁ S''(a₂) = ε(a)` for the coproduct with `K_i` and `K_i⁻¹`
exchanged. -/
theorem antipodeInv_right (a : Uq k q R) :
    LinearMap.mul' k (Uq k q R)
        ((Hopf.antiHomLinear (antipodeInv k q R)).lTensor _ (comulInv k q R a)) =
      algebraMap k (Uq k q R) (counit k q R a) := by
  induction a using induction_on with
  | algebraMap r => exact Hopf.antipode_right_algebraMap _ _ _ r
  | E i => simp
  | F i => simp [← mul_assoc, K_mul_K_neg]
  | K μ => simp [K_mul_K_neg]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => exact Hopf.antipode_right_mul _ _ _ hx hy

end Uq

end QuantumGroup
