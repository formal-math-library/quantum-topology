/-
Kashiwara's coproduct of the quantum group and the tensor product of modules through it.
-/
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.RepFd.Legs

/-!
# Kashiwara's coproduct `Δ₋` of `U_q(𝔤)`

Besides the coproduct `Uq.comul` of its Hopf algebra structure, the quantum group
`QuantumGroup.Uq k q R` has the coproduct that Kashiwara uses for the tensor product of crystal
bases,

`Δ₋ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ₋ F_i = F_i ⊗ 1 + K_i ⊗ F_i`, `Δ₋ K_μ = K_μ ⊗ K_μ`.

It is an algebra map `U_q(𝔤) → U_q(𝔤) ⊗ U_q(𝔤)`: the values satisfy the Drinfeld–Jimbo
relations, the quantum Serre relations by the description of the Serre element as an iterated
twisted commutator, as for `Uq.comul`.

## Main definitions

* `Uq.comulMinus k q R`: the algebra map `Δ₋`.
* `Uq.tensorRepMinus ρ σ`: the tensor product of two modules of the quantum group through `Δ₋`.

## Main results

* `Uq.comulMinus_E`, `Uq.comulMinus_F`, `Uq.comulMinus_K`: the values on the generators.
* `Uq.tensorRepMinus_E`, `Uq.tensorRepMinus_F`, `Uq.tensorRepMinus_K`: the generators on a
  tensor product.
* `Uq.tensorRepMinus_apply_tmul_of_eq_sum`: an element `u` with `Δ₋ u = ∑ a_s ⊗ b_s` acts on a
  pure tensor `v ⊗ w` as `∑ a_s v ⊗ b_s w`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ]

section values

variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- The value of Kashiwara's coproduct on `E i`: `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
noncomputable def comulMinusE (i : I) : Uq k q R ⊗[k] Uq k q R :=
  E k q R i ⊗ₜ[k] K k q R (-R.root i) + 1 ⊗ₜ[k] E k q R i

/-- The value of Kashiwara's coproduct on `F i`: `F_i ⊗ 1 + K_i ⊗ F_i`. -/
noncomputable def comulMinusF (i : I) : Uq k q R ⊗[k] Uq k q R :=
  F k q R i ⊗ₜ[k] 1 + K k q R (R.root i) ⊗ₜ[k] F k q R i

variable {k q R}

/-- The values of Kashiwara's coproduct satisfy the relation
`K_μ E_i = q^(pairing i μ) E_i K_μ`. -/
theorem comulK_mul_comulMinusE (μ : Λ) (i : I) :
    comulK k q R μ * comulMinusE k q R i =
      ((q ^ R.pairing i μ : kˣ) : k) • (comulMinusE k q R i * comulK k q R μ) := by
  simp only [comulK, comulMinusE, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
    K_comm μ (-R.root i), one_mul, mul_one, smul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]

/-- The values of Kashiwara's coproduct satisfy the relation
`K_μ F_i = q^(-pairing i μ) F_i K_μ`. -/
theorem comulK_mul_comulMinusF (μ : Λ) (i : I) :
    comulK k q R μ * comulMinusF k q R i =
      ((q ^ (-R.pairing i μ) : kˣ) : k) • (comulMinusF k q R i * comulK k q R μ) := by
  simp only [comulK, comulMinusF, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F,
    K_comm μ (R.root i), one_mul, mul_one, smul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul]

/-- The values of Kashiwara's coproduct satisfy the relation
`E_i F_i - F_i E_i = (q_i - q_i⁻¹)⁻¹ (K_i - K_i⁻¹)`. -/
theorem comulMinusE_mul_comulMinusF_sub (i : I) :
    comulMinusE k q R i * comulMinusF k q R i - comulMinusF k q R i * comulMinusE k q R i =
      (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
        (comulK k q R (R.root i) - comulK k q R (-R.root i)) := by
  have h1 : E k q R i * K k q R (R.root i) =
      ((q ^ (-(2 * (C.d i : ℤ))) : kˣ) : k) • (K k q R (R.root i) * E k q R i) := by
    rw [K_mul_E, smul_smul, ← Units.val_mul, ← zpow_add, pairing_root_self]
    simp
  have h2 : K k q R (-R.root i) * F k q R i =
      ((q ^ (2 * (C.d i : ℤ)) : kˣ) : k) • (F k q R i * K k q R (-R.root i)) := by
    rw [K_mul_F, map_neg, neg_neg, pairing_root_self]
  have h3 : (E k q R i * K k q R (R.root i)) ⊗ₜ[k] (K k q R (-R.root i) * F k q R i) =
      (K k q R (R.root i) * E k q R i) ⊗ₜ[k] (F k q R i * K k q R (-R.root i)) := by
    rw [h1, h2, TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add]
    simp
  have h4 := E_mul_F_sub (k := k) (q := q) (R := R) i
  simp only [comulMinusE, comulMinusF, comulK, mul_add, add_mul,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, h3]
  refine Eq.trans
    (b := (E k q R i * F k q R i - F k q R i * E k q R i) ⊗ₜ[k] K k q R (-R.root i) +
      K k q R (R.root i) ⊗ₜ[k] (E k q R i * F k q R i - F k q R i * E k q R i)) ?_ ?_
  · rw [TensorProduct.sub_tmul, TensorProduct.tmul_sub]; abel
  · rw [h4, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add,
      TensorProduct.sub_tmul, TensorProduct.tmul_sub]
    congr 1
    abel

/-- The values of Kashiwara's coproduct on `E_i` and `F_j` commute for `i ≠ j`. -/
theorem comulMinusE_mul_comulMinusF_comm {i j : I} (hij : i ≠ j) :
    comulMinusE k q R i * comulMinusF k q R j = comulMinusF k q R j * comulMinusE k q R i := by
  have h1 : E k q R i * K k q R (R.root j) =
      ((q ^ (-R.pairing i (R.root j)) : kˣ) : k) • (K k q R (R.root j) * E k q R i) := by
    rw [K_mul_E, smul_smul, ← Units.val_mul, ← zpow_add]
    simp
  have h2 : K k q R (-R.root i) * F k q R j =
      ((q ^ (R.pairing i (R.root j)) : kˣ) : k) • (F k q R j * K k q R (-R.root i)) := by
    rw [K_mul_F, map_neg, neg_neg, pairing_root_comm]
  have h3 : (E k q R i * K k q R (R.root j)) ⊗ₜ[k] (K k q R (-R.root i) * F k q R j) =
      (K k q R (R.root j) * E k q R i) ⊗ₜ[k] (F k q R j * K k q R (-R.root i)) := by
    rw [h1, h2, TensorProduct.smul_tmul_smul, ← Units.val_mul, ← zpow_add]
    simp
  simp only [comulMinusE, comulMinusF, mul_add, add_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul, mul_one, h3, E_mul_F_comm hij]
  abel

/-- The values of Kashiwara's coproduct on the `E_i` satisfy the quantum Serre relations. -/
theorem qSerre_comulMinusE {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (comulMinusE k q R i) (comulMinusE k q R j) = 0 := by
  obtain ⟨m, hm, hm'⟩ := serreExp_eq (C := C) hij
  have hS := qSerre_E (k := k) (q := q) (R := R) hij
  rw [hm] at hS ⊢
  have hxy : ((1 : Uq k q R) ⊗ₜ[k] E k q R i) * (E k q R i ⊗ₜ[k] K k q R (-R.root i)) =
      (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) •
        ((E k q R i ⊗ₜ[k] K k q R (-R.root i)) * (1 ⊗ₜ[k] E k q R i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      map_neg, pairing_root_self, TensorProduct.tmul_smul, smul_smul, mul_one, one_mul,
      ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    have h0 : (C.d i : ℤ) * 2 + -(2 * (C.d i : ℤ)) = 0 := by ring
    rw [h0, zpow_zero, Units.val_one, one_smul]
  have hxw : ((1 : Uq k q R) ⊗ₜ[k] E k q R i) * (E k q R j ⊗ₜ[k] K k q R (-R.root j)) =
      (((q ^ C.d i) ^ (-(m : ℤ)) : kˣ) : k) •
        ((E k q R j ⊗ₜ[k] K k q R (-R.root j)) * (1 ⊗ₜ[k] E k q R i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      map_neg, ← pairing_root_comm, R.pairing_root, TensorProduct.tmul_smul, smul_smul, mul_one,
      one_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add, hm']
    have h0 : (C.d i : ℤ) * - -C.cartan i j + -((C.d i : ℤ) * C.cartan i j) = 0 := by ring
    rw [h0, zpow_zero, Units.val_one, one_smul]
  have hyz : (E k q R i ⊗ₜ[k] K k q R (-R.root i)) * ((1 : Uq k q R) ⊗ₜ[k] E k q R j) =
      (((q ^ C.d i) ^ (m : ℤ) : kˣ) : k) •
        (((1 : Uq k q R) ⊗ₜ[k] E k q R j) * (E k q R i ⊗ₜ[k] K k q R (-R.root i))) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_E,
      map_neg, R.pairing_root, TensorProduct.tmul_smul, mul_one, one_mul]
    congr 2
    rw [← zpow_natCast, ← zpow_mul, hm', mul_neg]
  unfold comulMinusE
  rw [add_comm (E k q R i ⊗ₜ[k] K k q R (-R.root i)),
    add_comm (E k q R j ⊗ₜ[k] K k q R (-R.root j)), qSerre_add_add (q ^ C.d i) m hxy hxw hyz]
  have h1 : qSerre k (q ^ C.d i) (m + 1) (E k q R i ⊗ₜ[k] K k q R (-R.root i))
      (E k q R j ⊗ₜ[k] K k q R (-R.root j)) = 0 := by
    have e1 : E k q R i ⊗ₜ[k] K k q R (-R.root i) =
        (Algebra.TensorProduct.includeLeft : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R)
            (E k q R i) *
          ((1 : Uq k q R) ⊗ₜ[k] K k q R (-R.root i)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have e2 : E k q R j ⊗ₜ[k] K k q R (-R.root j) =
        (Algebra.TensorProduct.includeLeft : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R)
            (E k q R j) *
          ((1 : Uq k q R) ⊗ₜ[k] K k q R (-R.root j)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1, e2]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, K_comm]
    · rw [← map_qSerre, hS, map_zero]
  have h2 : qSerre k (q ^ C.d i) (m + 1) ((1 : Uq k q R) ⊗ₜ[k] E k q R i)
      ((1 : Uq k q R) ⊗ₜ[k] E k q R j) = 0 := by
    have := map_qSerre (Algebra.TensorProduct.includeRight :
      Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R) (q ^ C.d i) (m + 1) (E k q R i) (E k q R j)
    rw [hS, map_zero] at this
    simpa using this.symm
  rw [h1, h2, add_zero]

/-- The values of Kashiwara's coproduct on the `F_i` satisfy the quantum Serre relations. -/
theorem qSerre_comulMinusF {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (comulMinusF k q R i) (comulMinusF k q R j) = 0 := by
  obtain ⟨m, hm, hm'⟩ := serreExp_eq (C := C) hij
  have hS := qSerre_F (k := k) (q := q) (R := R) hij
  rw [hm] at hS ⊢
  have hxy : (F k q R i ⊗ₜ[k] (1 : Uq k q R)) * (K k q R (R.root i) ⊗ₜ[k] F k q R i) =
      (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) •
        ((K k q R (R.root i) ⊗ₜ[k] F k q R i) * (F k q R i ⊗ₜ[k] 1)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F,
      pairing_root_self, TensorProduct.smul_tmul', smul_smul, mul_one, one_mul,
      ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    have h0 : (C.d i : ℤ) * 2 + -(2 * (C.d i : ℤ)) = 0 := by ring
    rw [h0, zpow_zero, Units.val_one, one_smul]
  have hxw : (F k q R i ⊗ₜ[k] (1 : Uq k q R)) * (K k q R (R.root j) ⊗ₜ[k] F k q R j) =
      (((q ^ C.d i) ^ (-(m : ℤ)) : kˣ) : k) •
        ((K k q R (R.root j) ⊗ₜ[k] F k q R j) * (F k q R i ⊗ₜ[k] 1)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F,
      ← pairing_root_comm, R.pairing_root, TensorProduct.smul_tmul', smul_smul, mul_one,
      one_mul, ← Units.val_mul, ← zpow_natCast, ← zpow_mul, ← zpow_add, hm']
    have h0 : (C.d i : ℤ) * - -C.cartan i j + -((C.d i : ℤ) * C.cartan i j) = 0 := by ring
    rw [h0, zpow_zero, Units.val_one, one_smul]
  have hyz : (K k q R (R.root i) ⊗ₜ[k] F k q R i) * (F k q R j ⊗ₜ[k] (1 : Uq k q R)) =
      (((q ^ C.d i) ^ (m : ℤ) : kˣ) : k) •
        ((F k q R j ⊗ₜ[k] (1 : Uq k q R)) * (K k q R (R.root i) ⊗ₜ[k] F k q R i)) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, K_mul_F,
      R.pairing_root, TensorProduct.smul_tmul', mul_one, one_mul]
    congr 2
    rw [← zpow_natCast, ← zpow_mul, hm', mul_neg]
  unfold comulMinusF
  rw [qSerre_add_add (q ^ C.d i) m hxy hxw hyz]
  have h1 : qSerre k (q ^ C.d i) (m + 1) (K k q R (R.root i) ⊗ₜ[k] F k q R i)
      (K k q R (R.root j) ⊗ₜ[k] F k q R j) = 0 := by
    have e1 : K k q R (R.root i) ⊗ₜ[k] F k q R i =
        (Algebra.TensorProduct.includeRight : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R)
            (F k q R i) *
          (K k q R (R.root i) ⊗ₜ[k] (1 : Uq k q R)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    have e2 : K k q R (R.root j) ⊗ₜ[k] F k q R j =
        (Algebra.TensorProduct.includeRight : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R)
            (F k q R j) *
          (K k q R (R.root j) ⊗ₜ[k] (1 : Uq k q R)) := by
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [e1, e2]
    refine qSerre_mul_right_eq_zero (a := 1) (b := 1) _ _ ?_ ?_ ?_ ?_ ?_
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul]
    · simp [Algebra.TensorProduct.tmul_mul_tmul, K_comm]
    · rw [← map_qSerre, hS, map_zero]
  have h2 : qSerre k (q ^ C.d i) (m + 1) (F k q R i ⊗ₜ[k] (1 : Uq k q R))
      (F k q R j ⊗ₜ[k] (1 : Uq k q R)) = 0 := by
    have := map_qSerre (Algebra.TensorProduct.includeLeft :
      Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R) (q ^ C.d i) (m + 1) (F k q R i) (F k q R j)
    rw [hS, map_zero] at this
    simpa using this.symm
  rw [h1, h2, add_zero]

end values

section comulMinus

variable (k : Type*) [Field k] (q : kˣ) {C : CartanDatum I} (R : LatticeDatum C Λ)

/-- **Kashiwara's coproduct** `Δ₋` of `U_q(𝔤)`: the algebra map `U_q(𝔤) → U_q(𝔤) ⊗ U_q(𝔤)` with
`Δ₋ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `Δ₋ F_i = F_i ⊗ 1 + K_i ⊗ F_i` and `Δ₋ K_μ = K_μ ⊗ K_μ`, where
`K_i = K (R.root i)` and `K_i⁻¹ = K (-R.root i)`. -/
noncomputable def comulMinus : Uq k q R →ₐ[k] Uq k q R ⊗[k] Uq k q R :=
  lift (comulMinusE k q R) (comulMinusF k q R) (comulK k q R) comulK_zero comulK_mul_comulK
    comulK_mul_comulMinusE comulK_mul_comulMinusF comulMinusE_mul_comulMinusF_sub
    (fun _ _ => comulMinusE_mul_comulMinusF_comm) (fun _ _ => qSerre_comulMinusE)
    (fun _ _ => qSerre_comulMinusF)

variable {k q R}

/-- `Δ₋ E_i = E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
@[simp]
theorem comulMinus_E (i : I) :
    comulMinus k q R (E k q R i) = E k q R i ⊗ₜ[k] K k q R (-R.root i) + 1 ⊗ₜ[k] E k q R i :=
  lift_E ..

/-- `Δ₋ F_i = F_i ⊗ 1 + K_i ⊗ F_i`. -/
@[simp]
theorem comulMinus_F (i : I) :
    comulMinus k q R (F k q R i) = F k q R i ⊗ₜ[k] 1 + K k q R (R.root i) ⊗ₜ[k] F k q R i :=
  lift_F ..

/-- `Δ₋ K_μ = K_μ ⊗ K_μ`. -/
@[simp]
theorem comulMinus_K (μ : Λ) : comulMinus k q R (K k q R μ) = K k q R μ ⊗ₜ[k] K k q R μ :=
  lift_K ..

end comulMinus

section tensorRepMinus

variable {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I} {R : LatticeDatum C Λ}
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : Uq k q R →ₐ[k] Module.End k V) (σ : Uq k q R →ₐ[k] Module.End k W)

/-- The tensor product of two modules of a quantum group through Kashiwara's coproduct: the
action on `V ⊗ W` with `E_i ↦ E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`, `F_i ↦ F_i ⊗ 1 + K_i ⊗ F_i`,
`K_μ ↦ K_μ ⊗ K_μ`. -/
noncomputable def tensorRepMinus : Uq k q R →ₐ[k] Module.End k (V ⊗[k] W) :=
  (Algebra.TensorProduct.lift (legL ρ W) (legR V σ) (commute_legL_legR ρ σ)).comp
    (comulMinus k q R)

/-- An element `u` with `Δ₋ u = ∑ a_s ⊗ b_s` acts on a pure tensor `v ⊗ w` as
`∑ a_s v ⊗ b_s w`. -/
theorem tensorRepMinus_apply_tmul_of_eq_sum {ι : Type*} {s : Finset ι} {a b : ι → Uq k q R}
    {u : Uq k q R} (hu : comulMinus k q R u = ∑ j ∈ s, a j ⊗ₜ[k] b j) (v : V) (w : W) :
    tensorRepMinus ρ σ u (v ⊗ₜ[k] w) = ∑ j ∈ s, ρ (a j) v ⊗ₜ[k] σ (b j) w := by
  rw [tensorRepMinus, AlgHom.comp_apply, hu, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.TensorProduct.lift_tmul, Module.End.mul_apply, legR_apply_tmul, legL_apply_tmul]

/-- Through Kashiwara's coproduct `E_i` acts on a tensor product as `E_i ⊗ K_i⁻¹ + 1 ⊗ E_i`. -/
theorem tensorRepMinus_E (i : I) :
    tensorRepMinus ρ σ (E k q R i) =
      legL ρ W (E k q R i) * legR V σ (K k q R (-R.root i)) + legR V σ (E k q R i) := by
  rw [tensorRepMinus, AlgHom.comp_apply, comulMinus_E, map_add, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- Through Kashiwara's coproduct `F_i` acts on a tensor product as `F_i ⊗ 1 + K_i ⊗ F_i`. -/
theorem tensorRepMinus_F (i : I) :
    tensorRepMinus ρ σ (F k q R i) =
      legL ρ W (F k q R i) + legL ρ W (K k q R (R.root i)) * legR V σ (F k q R i) := by
  rw [tensorRepMinus, AlgHom.comp_apply, comulMinus_F, map_add, Algebra.TensorProduct.lift_tmul,
    Algebra.TensorProduct.lift_tmul, map_one, mul_one]

/-- Through Kashiwara's coproduct `K_μ` acts on a tensor product as `K_μ ⊗ K_μ`. -/
theorem tensorRepMinus_K (μ : Λ) :
    tensorRepMinus ρ σ (K k q R μ) = legL ρ W (K k q R μ) * legR V σ (K k q R μ) := by
  rw [tensorRepMinus, AlgHom.comp_apply, comulMinus_K, Algebra.TensorProduct.lift_tmul]

end tensorRepMinus

end Uq

end QuantumGroup
