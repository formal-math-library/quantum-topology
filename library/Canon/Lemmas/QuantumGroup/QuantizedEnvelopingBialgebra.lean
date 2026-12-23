/-
The quantized enveloping algebra `U_h(𝔤)` is a topological bialgebra.
-/
import Canon.QuantumGroup.QuantizedEnveloping
import Canon.Hadic.Bialgebra
import Canon.Lemmas.Hadic.Bialgebra

/-!
# The bialgebra structure of `U_h(𝔤)`

The comultiplication `QuantumGroup.quantizedEnveloping.comul` of the quantized enveloping algebra
of Drinfeld and Jimbo is coassociative, and the algebra homomorphism
`QuantumGroup.quantizedEnveloping.counit` to `ℂ⟦X⟧` that kills the generators `a`, `X_i⁺`, `X_i⁻`
is a counit for it: `QuantumGroup.quantizedEnveloping.isBialgebra`.
-/

namespace QuantumGroup

namespace quantizedEnveloping

open PowerSeries

section Series

variable {R : Type*} [Ring R] [Algebra ℂ⟦X⟧ R] [IsAdicComplete (Ideal.span {(X : ℂ⟦X⟧)}) R]

/-- The series `e^{s h b}` is `1` at `b = 0`. -/
@[simp]
theorem expEval_apply_zero (s : ℂ) : expEval s (0 : R) = 1 := by
  have h : (fun n : ℕ => (C (s ^ (n + 1) / (n + 1).factorial) : ℂ⟦X⟧) • (0 : R) ^ (n + 1)) =
      fun _ => 0 := by
    funext n
    rw [zero_pow (Nat.succ_ne_zero n), smul_zero]
  rw [expEval, Hadic.hsum_succ, h, Hadic.hsum_zero, smul_zero, add_zero, pow_zero]
  simp

end Series

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {I : Type*}
  (B : LinearMap.BilinForm ℂ 𝔥) (H : I → 𝔥) (A : Matrix I I ℤ)

/-- The zero map on `𝔥` and the zero families satisfy the relations of `U_h(𝔤)` in `ℂ⟦X⟧`. -/
theorem counit_relations :
    ∀ r ∈ relators B H A,
      preEval (fun _ : 𝔥 => (0 : ℂ⟦X⟧)) (fun _ : I => 0) (fun _ : I => 0) r = 0 :=
  preEval_eq_zero_of_relations _ _ _ (fun _ _ => (add_zero 0).symm)
    (fun _ _ => (smul_zero _).symm) (fun _ _ => rfl) (fun _ _ => by simp) (fun _ _ => by simp)
    (fun _ => by simp) (fun _ _ _ => rfl) (fun _ _ _ => by simp [qSerre])
    fun _ _ _ => by simp [qSerre]

/-- The counit of `U_h(𝔤)`: the algebra homomorphism to `ℂ⟦X⟧` that sends the generators `a`,
`X_i⁺`, `X_i⁻` to `0`. -/
noncomputable def counit : Carrier B H A →ₐ[ℂ⟦X⟧] ℂ⟦X⟧ :=
  lift B H A _ _ _ (counit_relations B H A)

/-- The counit of `U_h(𝔤)` is `0` at the generator of an element `a` of `𝔥`. -/
@[simp]
theorem counit_cartan (a : 𝔥) : counit B H A (cartan B H A a) = 0 :=
  lift_cartan _ _ _ _ a

/-- The counit of `U_h(𝔤)` is `0` at the generators `X_i⁺`. -/
@[simp]
theorem counit_pos (i : I) : counit B H A (pos B H A i) = 0 :=
  lift_pos _ _ _ _ i

/-- The counit of `U_h(𝔤)` is `0` at the generators `X_i⁻`. -/
@[simp]
theorem counit_neg (i : I) : counit B H A (neg B H A i) = 0 :=
  lift_neg _ _ _ _ i

/-- The counit is `1` on the group-like elements `e^{s h a}`. -/
@[simp]
theorem counit_expCartan (s : ℂ) (a : 𝔥) : counit B H A (expCartan B H A s a) = 1 := by
  rw [counit, lift_expCartan, expEval_apply_zero]

/-- An algebra map `a ⊗̂ b ↦ ε(a) b` from the completed tensor square of `U_h(𝔤)` to
`U_h(𝔤)`. -/
theorem exists_counitLeft :
    ∃ cl : Hadic.completedTensor ℂ (Carrier B H A) (Carrier B H A) →ₐ[ℂ⟦X⟧] Carrier B H A,
      ∀ a b, cl (Hadic.tmul ℂ a b) = counit B H A a • b := by
  refine ⟨Hadic.completionLift ℂ
    ((Algebra.TensorProduct.lid ℂ⟦X⟧ (Carrier B H A)).toAlgHom.comp
      (Algebra.TensorProduct.map (counit B H A) (AlgHom.id ℂ⟦X⟧ (Carrier B H A)))),
    fun a b => ?_⟩
  rw [Hadic.tmul, Hadic.completionLift_toCompletion]
  simp

/-- An algebra map `a ⊗̂ b ↦ ε(b) a` from the completed tensor square of `U_h(𝔤)` to
`U_h(𝔤)`. -/
theorem exists_counitRight :
    ∃ cr : Hadic.completedTensor ℂ (Carrier B H A) (Carrier B H A) →ₐ[ℂ⟦X⟧] Carrier B H A,
      ∀ a b, cr (Hadic.tmul ℂ a b) = counit B H A b • a := by
  refine ⟨Hadic.completionLift ℂ
    ((Algebra.TensorProduct.rid ℂ⟦X⟧ ℂ⟦X⟧ (Carrier B H A)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id ℂ⟦X⟧ (Carrier B H A)) (counit B H A))),
    fun a b => ?_⟩
  rw [Hadic.tmul, Hadic.completionLift_toCompletion]
  simp

variable {B H A}
variable (hB : B.IsSymm) (hA : ∀ i j, (A i j : ℂ) * B (H i) (H i) = 2 * B (H i) (H j))

/-- Coassociativity on an element `x` with `Δ x = x ⊗̂ l + l' ⊗̂ x` for group-like elements `l`,
`l'`. -/
theorem coassoc_of_comul_eq (x l l' : Carrier B H A)
    (hx : comul B H A hB hA x = Hadic.tmul ℂ x l + Hadic.tmul ℂ l' x)
    (hl : comul B H A hB hA l = Hadic.tmul ℂ l l)
    (hl' : comul B H A hB hA l' = Hadic.tmul ℂ l' l') :
    Hadic.completedTensorAssoc ℂ (Carrier B H A)
        (Hadic.completedTensorMap ℂ (comul B H A hB hA) (AlgHom.id ℂ⟦X⟧ (Carrier B H A))
          (comul B H A hB hA x)) =
      Hadic.completedTensorMap ℂ (AlgHom.id ℂ⟦X⟧ (Carrier B H A)) (comul B H A hB hA)
        (comul B H A hB hA x) := by
  simp only [hx, hl, hl', map_add, Hadic.completedTensorMap_tmul, AlgHom.id_apply,
    Hadic.add_tmul, Hadic.tmul_add, Hadic.completedTensorAssoc_tmul, add_assoc]

/-- The comultiplication of `U_h(𝔤)` is coassociative. -/
theorem comul_isCoassociative :
    Hadic.IsCoassociative ℂ (Carrier B H A) (comul B H A hB hA) := by
  refine hom_ext (fun a => ?_) (fun i => ?_) fun i => ?_
  · simp only [AlgHom.comp_apply, comul_cartan, comulCartan, map_add,
      Hadic.completedTensorMap_tmul, AlgHom.id_apply, Hadic.add_tmul, Hadic.tmul_add,
      Hadic.completedTensorAssoc_tmul, map_one, ← Hadic.tmul_one_one, add_assoc]
  · exact coassoc_of_comul_eq hB hA (pos B H A i) (expCartan B H A (1 / 4) (H i))
      (expCartan B H A (-(1 / 4)) (H i)) (comul_pos hB hA i) (comul_expCartan hB hA _ _)
      (comul_expCartan hB hA _ _)
  · exact coassoc_of_comul_eq hB hA (neg B H A i) (expCartan B H A (1 / 4) (H i))
      (expCartan B H A (-(1 / 4)) (H i)) (comul_neg hB hA i) (comul_expCartan hB hA _ _)
      (comul_expCartan hB hA _ _)

/-- The comultiplication and the counit of `U_h(𝔤)` satisfy the bialgebra axioms. -/
theorem isBialgebra : Hadic.IsBialgebra ℂ (comul B H A hB hA) (counit B H A) := by
  obtain ⟨cl, hcl⟩ := exists_counitLeft B H A
  obtain ⟨cr, hcr⟩ := exists_counitRight B H A
  have hl : cl.comp (comul B H A hB hA) = AlgHom.id ℂ⟦X⟧ (Carrier B H A) := by
    refine hom_ext (fun a => ?_) (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, comul_cartan, comulCartan, map_add, hcl, hcl, counit_cartan,
        map_one, zero_smul, one_smul, zero_add, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, comul_pos, comulRoot, map_add, hcl, hcl, counit_pos,
        counit_expCartan, zero_smul, one_smul, zero_add, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, comul_neg, comulRoot, map_add, hcl, hcl, counit_neg,
        counit_expCartan, zero_smul, one_smul, zero_add, AlgHom.id_apply]
  have hr : cr.comp (comul B H A hB hA) = AlgHom.id ℂ⟦X⟧ (Carrier B H A) := by
    refine hom_ext (fun a => ?_) (fun i => ?_) fun i => ?_
    · rw [AlgHom.comp_apply, comul_cartan, comulCartan, map_add, hcr, hcr, counit_cartan,
        map_one, zero_smul, one_smul, add_zero, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, comul_pos, comulRoot, map_add, hcr, hcr, counit_pos,
        counit_expCartan, zero_smul, one_smul, add_zero, AlgHom.id_apply]
    · rw [AlgHom.comp_apply, comul_neg, comulRoot, map_add, hcr, hcr, counit_neg,
        counit_expCartan, zero_smul, one_smul, add_zero, AlgHom.id_apply]
  exact Hadic.IsBialgebra.of_counitMaps ℂ (comul_isCoassociative hB hA) cl cr hcl hcr
    (fun a => AlgHom.congr_fun hl a) fun a => AlgHom.congr_fun hr a

end quantizedEnveloping

end QuantumGroup
