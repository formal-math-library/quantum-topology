/-
The opposite coproduct of the quantum group.
-/
import Canon.Lemmas.QuantumGroup.Hopf

/-!
# The opposite coproduct of `U_q(𝔤)`

Next to the coproduct `Uq.comul`, with `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i` and
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, the algebra `QuantumGroup.Uq k q R` carries the opposite
coproduct, with the two tensor factors exchanged:

* `Δ' E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ' F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `Δ' K_μ = K_μ ⊗ K_μ`.

With the same counit it is again a Hopf algebra structure; its antipode is the inverse of the
antipode `Uq.antipode`:

* `S' E_i = -K_i⁻¹ E_i`, `S' F_i = -F_i K_i`, `S' K_μ = K_(-μ)`.

## Main results

* `Uq.map_K_mul_map_E` and its companions: the values of an algebra map out of `U_q(𝔤)` on the
  generators satisfy the defining relations.
* `Uq.comulOp`, `Uq.antipodeOp`: the opposite coproduct and its antipode, as lifts of their
  values on the generators; the values satisfy the defining relations because they are the
  values of `Δ` followed by the exchange of the factors (`Uq.commComul`), and of the antipode
  conjugated by the Chevalley involution (`Uq.chevalleyAntipode`).
* `Uq.comulOp_coassoc`, `Uq.counit_rTensor_comulOp`, `Uq.counit_lTensor_comulOp`,
  `Uq.antipodeOp_left`, `Uq.antipodeOp_right`: the Hopf algebra axioms.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]

section Images

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}
variable {B : Type*} [Ring B] [Algebra k B] (f : Uq k q R →ₐ[k] B)

/-- The images of the generators satisfy `K_μ E_i = q^(pairing i μ) E_i K_μ`. -/
theorem map_K_mul_map_E (μ : Λ) (i : I) :
    f (K k q R μ) * f (E k q R i) =
      ((q ^ R.pairing i μ : kˣ) : k) • (f (E k q R i) * f (K k q R μ)) := by
  rw [← map_mul, K_mul_E, map_smul, map_mul]

/-- The images of the generators satisfy `K_μ F_i = q^(-pairing i μ) F_i K_μ`. -/
theorem map_K_mul_map_F (μ : Λ) (i : I) :
    f (K k q R μ) * f (F k q R i) =
      ((q ^ (-R.pairing i μ) : kˣ) : k) • (f (F k q R i) * f (K k q R μ)) := by
  rw [← map_mul, K_mul_F, map_smul, map_mul]

/-- The images of the generators satisfy
`E_i F_i - F_i E_i = (q_i - q_i⁻¹)⁻¹ (K_i - K_i⁻¹)`. -/
theorem map_E_mul_map_F_sub (i : I) :
    f (E k q R i) * f (F k q R i) - f (F k q R i) * f (E k q R i) =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (f (K k q R (R.root i)) - f (K k q R (-R.root i))) := by
  rw [← map_mul, ← map_mul, ← map_sub, E_mul_F_sub, map_smul, map_sub]

/-- The images of `E_i` and `F_j` commute for `i ≠ j`. -/
theorem map_E_mul_map_F_comm {i j : I} (hij : i ≠ j) :
    f (E k q R i) * f (F k q R j) = f (F k q R j) * f (E k q R i) := by
  rw [← map_mul, E_mul_F_comm hij, map_mul]

/-- The images of the `E_i` satisfy the quantum Serre relations. -/
theorem qSerre_map_E {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (f (E k q R i)) (f (E k q R j)) = 0 := by
  rw [← map_qSerre, qSerre_E hij, map_zero]

/-- The images of the `F_i` satisfy the quantum Serre relations. -/
theorem qSerre_map_F {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (f (F k q R i)) (f (F k q R j)) = 0 := by
  rw [← map_qSerre, qSerre_F hij, map_zero]

end Images

section Values

variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The value of the opposite coproduct on `E i`: `E_i ⊗ 1 + K_i ⊗ E_i`. -/
noncomputable def comulOpE (i : I) : Uq k q R ⊗[k] Uq k q R :=
  E k q R i ⊗ₜ[k] 1 + K k q R (R.root i) ⊗ₜ[k] E k q R i

/-- The value of the opposite coproduct on `F i`: `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
noncomputable def comulOpF (i : I) : Uq k q R ⊗[k] Uq k q R :=
  F k q R i ⊗ₜ[k] K k q R (-R.root i) + 1 ⊗ₜ[k] F k q R i

/-- The value of the antipode of the opposite coproduct on `E i`, in the opposite algebra:
`-K_i⁻¹ E_i`. -/
noncomputable def antipodeOpE (i : I) : (Uq k q R)ᵐᵒᵖ :=
  MulOpposite.op (-(K k q R (-R.root i) * E k q R i))

/-- The value of the antipode of the opposite coproduct on `F i`, in the opposite algebra:
`-F_i K_i`. -/
noncomputable def antipodeOpF (i : I) : (Uq k q R)ᵐᵒᵖ :=
  MulOpposite.op (-(F k q R i * K k q R (R.root i)))

/-- The coproduct followed by the exchange of the two tensor factors. -/
noncomputable def commComul : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R :=
  (Algebra.TensorProduct.comm k (Uq k q R) (Uq k q R)).toAlgHom.comp (comul k q R)

/-- The antipode conjugated by the Chevalley involution, as an algebra map to the opposite
algebra. -/
noncomputable def chevalleyAntipode : Uq k q R →ₐ[k] (Uq k q R)ᵐᵒᵖ :=
  (AlgHom.op (chevalleyHom k q R)).comp ((antipode k q R).comp (chevalleyHom k q R))

variable {k q R}

/-- The exchanged coproduct of `E_i` is `E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem commComul_E (i : I) : commComul k q R (E k q R i) = comulOpE k q R i := by
  simp [commComul, comulOpE, add_comm]

/-- The exchanged coproduct of `F_i` is `F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
theorem commComul_F (i : I) : commComul k q R (F k q R i) = comulOpF k q R i := by
  simp [commComul, comulOpF, add_comm]

/-- The exchanged coproduct of `K_μ` is `K_μ ⊗ K_μ`. -/
theorem commComul_K (μ : Λ) : commComul k q R (K k q R μ) = comulK k q R μ := by
  simp [commComul, comulK]

/-- The conjugated antipode of `E_i` is `-K_i⁻¹ E_i`. -/
theorem chevalleyAntipode_E (i : I) :
    chevalleyAntipode k q R (E k q R i) = antipodeOpE k q R i := by
  simp [chevalleyAntipode, antipodeOpE]

/-- The conjugated antipode of `F_i` is `-F_i K_i`. -/
theorem chevalleyAntipode_F (i : I) :
    chevalleyAntipode k q R (F k q R i) = antipodeOpF k q R i := by
  simp [chevalleyAntipode, antipodeOpF]

/-- The conjugated antipode of `K_μ` is `K_(-μ)`. -/
theorem chevalleyAntipode_K (μ : Λ) : chevalleyAntipode k q R (K k q R μ) = antipodeK k q R μ := by
  simp [chevalleyAntipode, antipodeK]

/-- The values of the opposite coproduct satisfy `K_μ E_i = q^(pairing i μ) E_i K_μ`. -/
theorem comulK_mul_comulOpE (μ : Λ) (i : I) :
    comulK k q R μ * comulOpE k q R i =
      ((q ^ R.pairing i μ : kˣ) : k) • (comulOpE k q R i * comulK k q R μ) := by
  rw [← commComul_K, ← commComul_E]
  exact map_K_mul_map_E _ μ i

/-- The values of the opposite coproduct satisfy `K_μ F_i = q^(-pairing i μ) F_i K_μ`. -/
theorem comulK_mul_comulOpF (μ : Λ) (i : I) :
    comulK k q R μ * comulOpF k q R i =
      ((q ^ (-R.pairing i μ) : kˣ) : k) • (comulOpF k q R i * comulK k q R μ) := by
  rw [← commComul_K, ← commComul_F]
  exact map_K_mul_map_F _ μ i

/-- The values of the opposite coproduct satisfy
`E_i F_i - F_i E_i = (q_i - q_i⁻¹)⁻¹ (K_i - K_i⁻¹)`. -/
theorem comulOpE_mul_comulOpF_sub (i : I) :
    comulOpE k q R i * comulOpF k q R i - comulOpF k q R i * comulOpE k q R i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (comulK k q R (R.root i) - comulK k q R (-R.root i)) := by
  rw [← commComul_K, ← commComul_K, ← commComul_E, ← commComul_F]
  exact map_E_mul_map_F_sub _ i

/-- The values of the opposite coproduct on `E_i` and `F_j` commute for `i ≠ j`. -/
theorem comulOpE_mul_comulOpF_comm {i j : I} (hij : i ≠ j) :
    comulOpE k q R i * comulOpF k q R j = comulOpF k q R j * comulOpE k q R i := by
  rw [← commComul_E, ← commComul_F]
  exact map_E_mul_map_F_comm _ hij

/-- The values of the opposite coproduct on the `E_i` satisfy the quantum Serre relations. -/
theorem qSerre_comulOpE {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (comulOpE k q R i) (comulOpE k q R j) = 0 := by
  rw [← commComul_E, ← commComul_E]
  exact qSerre_map_E _ hij

/-- The values of the opposite coproduct on the `F_i` satisfy the quantum Serre relations. -/
theorem qSerre_comulOpF {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (comulOpF k q R i) (comulOpF k q R j) = 0 := by
  rw [← commComul_F, ← commComul_F]
  exact qSerre_map_F _ hij

/-- The values of the antipode of the opposite coproduct satisfy, in the opposite algebra,
`K_μ E_i = q^(pairing i μ) E_i K_μ`. -/
theorem antipodeK_mul_antipodeOpE (μ : Λ) (i : I) :
    antipodeK k q R μ * antipodeOpE k q R i =
      ((q ^ R.pairing i μ : kˣ) : k) • (antipodeOpE k q R i * antipodeK k q R μ) := by
  rw [← chevalleyAntipode_K, ← chevalleyAntipode_E]
  exact map_K_mul_map_E _ μ i

/-- The values of the antipode of the opposite coproduct satisfy, in the opposite algebra,
`K_μ F_i = q^(-pairing i μ) F_i K_μ`. -/
theorem antipodeK_mul_antipodeOpF (μ : Λ) (i : I) :
    antipodeK k q R μ * antipodeOpF k q R i =
      ((q ^ (-R.pairing i μ) : kˣ) : k) • (antipodeOpF k q R i * antipodeK k q R μ) := by
  rw [← chevalleyAntipode_K, ← chevalleyAntipode_F]
  exact map_K_mul_map_F _ μ i

/-- The values of the antipode of the opposite coproduct satisfy, in the opposite algebra,
`E_i F_i - F_i E_i = (q_i - q_i⁻¹)⁻¹ (K_i - K_i⁻¹)`. -/
theorem antipodeOpE_mul_antipodeOpF_sub (i : I) :
    antipodeOpE k q R i * antipodeOpF k q R i - antipodeOpF k q R i * antipodeOpE k q R i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (antipodeK k q R (R.root i) - antipodeK k q R (-R.root i)) := by
  rw [← chevalleyAntipode_K, ← chevalleyAntipode_K, ← chevalleyAntipode_E,
    ← chevalleyAntipode_F]
  exact map_E_mul_map_F_sub _ i

/-- The values of the antipode of the opposite coproduct on `E_i` and `F_j` commute for
`i ≠ j`. -/
theorem antipodeOpE_mul_antipodeOpF_comm {i j : I} (hij : i ≠ j) :
    antipodeOpE k q R i * antipodeOpF k q R j = antipodeOpF k q R j * antipodeOpE k q R i := by
  rw [← chevalleyAntipode_E, ← chevalleyAntipode_F]
  exact map_E_mul_map_F_comm _ hij

/-- The values of the antipode of the opposite coproduct on the `E_i` satisfy, in the opposite
algebra, the quantum Serre relations. -/
theorem qSerre_antipodeOpE {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (antipodeOpE k q R i) (antipodeOpE k q R j) = 0 := by
  rw [← chevalleyAntipode_E, ← chevalleyAntipode_E]
  exact qSerre_map_E _ hij

/-- The values of the antipode of the opposite coproduct on the `F_i` satisfy, in the opposite
algebra, the quantum Serre relations. -/
theorem qSerre_antipodeOpF {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (antipodeOpF k q R i) (antipodeOpF k q R j) = 0 := by
  rw [← chevalleyAntipode_F, ← chevalleyAntipode_F]
  exact qSerre_map_F _ hij

end Values

section Maps

variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The opposite coproduct `Δ'` of `U_q(𝔤)`: the algebra map `U_q(𝔤) → U_q(𝔤) ⊗ U_q(𝔤)` with
`Δ' E_i = E_i ⊗ 1 + K_i ⊗ E_i`, `Δ' F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i` and `Δ' K_μ = K_μ ⊗ K_μ`. -/
noncomputable def comulOp : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R :=
  lift (comulOpE k q R) (comulOpF k q R) (comulK k q R) comulK_zero comulK_mul_comulK
    comulK_mul_comulOpE comulK_mul_comulOpF comulOpE_mul_comulOpF_sub
    (fun _ _ => comulOpE_mul_comulOpF_comm) (fun _ _ => qSerre_comulOpE)
    (fun _ _ => qSerre_comulOpF)

/-- The antipode `S'` of the opposite coproduct, as an algebra map from `U_q(𝔤)` to its opposite
algebra: `S' E_i = -K_i⁻¹ E_i`, `S' F_i = -F_i K_i` and `S' K_μ = K_(-μ)`. -/
noncomputable def antipodeOp : Uq k q R →ₐ[k] (Uq k q R)ᵐᵒᵖ :=
  lift (antipodeOpE k q R) (antipodeOpF k q R) (antipodeK k q R) antipodeK_zero
    antipodeK_mul_antipodeK antipodeK_mul_antipodeOpE antipodeK_mul_antipodeOpF
    antipodeOpE_mul_antipodeOpF_sub (fun _ _ => antipodeOpE_mul_antipodeOpF_comm)
    (fun _ _ => qSerre_antipodeOpE) (fun _ _ => qSerre_antipodeOpF)

end Maps

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- `Δ' E_i = E_i ⊗ 1 + K_i ⊗ E_i`. -/
@[simp]
theorem comulOp_E (i : I) :
    comulOp k q R (E k q R i) = E k q R i ⊗ₜ[k] 1 + K k q R (R.root i) ⊗ₜ[k] E k q R i :=
  lift_E ..

/-- `Δ' F_i = F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`. -/
@[simp]
theorem comulOp_F (i : I) :
    comulOp k q R (F k q R i) = F k q R i ⊗ₜ[k] K k q R (-R.root i) + 1 ⊗ₜ[k] F k q R i :=
  lift_F ..

/-- `Δ' K_μ = K_μ ⊗ K_μ`. -/
@[simp]
theorem comulOp_K (μ : Λ) : comulOp k q R (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ :=
  lift_K ..

/-- `S' E_i = -K_i⁻¹ E_i`, in the opposite algebra. -/
@[simp]
theorem antipodeOp_E (i : I) :
    antipodeOp k q R (E k q R i) = MulOpposite.op (-(K k q R (-R.root i) * E k q R i)) :=
  lift_E ..

/-- `S' F_i = -F_i K_i`, in the opposite algebra. -/
@[simp]
theorem antipodeOp_F (i : I) :
    antipodeOp k q R (F k q R i) = MulOpposite.op (-(F k q R i * K k q R (R.root i))) :=
  lift_F ..

/-- `S' K_μ = K_(-μ)`, in the opposite algebra. -/
@[simp]
theorem antipodeOp_K (μ : Λ) : antipodeOp k q R (K k q R μ) = MulOpposite.op (K k q R (-μ)) :=
  lift_K ..

/-- The opposite coproduct is the coproduct followed by the exchange of the two tensor
factors. -/
theorem comulOp_eq :
    comulOp k q R =
      (Algebra.TensorProduct.comm k (Uq k q R) (Uq k q R)).toAlgHom.comp (comul k q R) := by
  apply hom_ext <;> intro <;> simp [add_comm]

/-- The antipode of the opposite coproduct is the antipode conjugated by the Chevalley
involution. -/
theorem antipodeOp_eq :
    antipodeOp k q R =
      (AlgHom.op (chevalleyHom k q R)).comp ((antipode k q R).comp (chevalleyHom k q R)) := by
  apply hom_ext <;> intro <;> simp

/-- The opposite coproduct of `U_q(𝔤)` is coassociative. -/
theorem comulOp_coassoc :
    (Algebra.TensorProduct.assoc k k k (Uq k q R) (Uq k q R) (Uq k q R)).toAlgHom.comp
        ((Algebra.TensorProduct.map (comulOp k q R) (.id k (Uq k q R))).comp (comulOp k q R)) =
      (Algebra.TensorProduct.map (.id k (Uq k q R)) (comulOp k q R)).comp (comulOp k q R) := by
  apply hom_ext <;> intro <;>
    simp [TensorProduct.tmul_add, TensorProduct.add_tmul, Algebra.TensorProduct.one_def,
      add_assoc]

/-- The counit of `U_q(𝔤)` is a left unit for the opposite coproduct. -/
theorem counit_rTensor_comulOp :
    (Algebra.TensorProduct.map (counit k q R) (.id k (Uq k q R))).comp (comulOp k q R) =
      (Algebra.TensorProduct.lid k (Uq k q R)).symm := by
  apply hom_ext <;> intro <;> simp

/-- The counit of `U_q(𝔤)` is a right unit for the opposite coproduct. -/
theorem counit_lTensor_comulOp :
    (Algebra.TensorProduct.map (.id k (Uq k q R)) (counit k q R)).comp (comulOp k q R) =
      (Algebra.TensorProduct.rid k k (Uq k q R)).symm := by
  apply hom_ext <;> intro <;> simp

/-- The antipode identity `∑ S'(a₁) a₂ = ε(a)` for the opposite coproduct. -/
theorem antipodeOp_left (a : Uq k q R) :
    LinearMap.mul' k (Uq k q R)
        ((Hopf.antiHomLinear (antipodeOp k q R)).rTensor _ (comulOp k q R a)) =
      algebraMap k (Uq k q R) (counit k q R a) := by
  induction a using induction_on with
  | algebraMap r => exact Hopf.antipode_left_algebraMap _ _ _ r
  | E i => simp
  | F i => simp [mul_assoc, K_mul_K_neg]
  | K μ => simp [K_neg_mul_K]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => exact Hopf.antipode_left_mul _ _ _ hx hy

/-- The antipode identity `∑ a₁ S'(a₂) = ε(a)` for the opposite coproduct. -/
theorem antipodeOp_right (a : Uq k q R) :
    LinearMap.mul' k (Uq k q R)
        ((Hopf.antiHomLinear (antipodeOp k q R)).lTensor _ (comulOp k q R a)) =
      algebraMap k (Uq k q R) (counit k q R a) := by
  induction a using induction_on with
  | algebraMap r => exact Hopf.antipode_right_algebraMap _ _ _ r
  | E i => simp [← mul_assoc, K_mul_K_neg]
  | F i => simp
  | K μ => simp [K_mul_K_neg]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => exact Hopf.antipode_right_mul _ _ _ hx hy

end Uq

end QuantumGroup
