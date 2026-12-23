import Canon.Lemmas.QuantumSl2.HopfStructureExistence

/-!
# The relations of `U_h(sl₂)` under a coproduct

Let `f` and `g` be maps of `U_h(sl₂)` into a complete algebra, with commuting images.  The values
`f H + g H`, `f E + f K * g E` and `f F * g K⁻¹ + g F` then satisfy the relations of `H`, `E`, `F`.
For `f = (· ⊗ 1)` and `g = (1 ⊗ ·)` they are the values of the coproduct.
-/

noncomputable section

open PowerSeries QuantumSl2 QuantumSl2.CartanSeries QuantumSl2.StructureMaps

namespace ComparisonTheorems.RepresentationRing

variable {B : Type*} [Ring B] [Algebra ℚ⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : ℚ⟦X⟧)}) B]

/-- Two maps of `U_h(sl₂)` with commuting images define a map of the completed tensor square. -/
theorem exists_algHom_tensorPower_two (f g : Uh →ₐ[ℚ⟦X⟧] B) (h : ∀ x y, Commute (f x) (g y)) :
    ∃ φ : TensorPower 2 →ₐ[ℚ⟦X⟧] B,
      ∀ x, φ (gen 0 x) = f (gen 0 x) ∧ φ (gen 1 x) = g (gen 0 x) := by
  have key : ∀ i : Fin 2, ∃ k : Uh →ₐ[ℚ⟦X⟧] B, ![f, g] i = k := fun i => ⟨_, rfl⟩
  have hr : ∀ r ∈ relations 2, TensorPower.evalSeries
      (fun x : Fin 2 × Generator => ![f, g] x.1 (gen 0 x.2)) r = 0 := by
    refine evalSeries_relations_eq_zero _ (fun i => ?_) (fun i => ?_) (fun i => ?_)
      fun i j hij x y => ?_
    · obtain ⟨k, hk⟩ := key i
      simp only [hk, ← map_mul, ← map_ofNat k 2, ← map_add, gen_H_mul_gen_E]
    · obtain ⟨k, hk⟩ := key i
      simp only [hk, ← map_mul, ← map_ofNat k 2, gen_H_mul_gen_F]
      exact map_sub k _ _
    · obtain ⟨k, hk⟩ := key i
      simp only [hk, ← map_mul, ← map_sinhQuot, ← map_smul, ← map_add, gen_E_mul_gen_F]
    · fin_cases i <;> fin_cases j <;>
        first
        | exact absurd rfl hij
        | exact h _ _
        | exact (h _ _).symm
  exact ⟨TensorPower.lift _ hr, fun x =>
    ⟨TensorPower.lift_gen _ _ _ _, TensorPower.lift_gen _ _ _ _⟩⟩

/-- The values of a coproduct satisfy the relations of `U_h(sl₂)`. -/
theorem evalSeries_eq_zero_of_comul (f g : Uh →ₐ[ℚ⟦X⟧] B) (h : ∀ x y, Commute (f x) (g y))
    (b : Fin 1 × Generator → B) (hH : b (0, .H) = f (gen 0 .H) + g (gen 0 .H))
    (hE : b (0, .E) = f (gen 0 .E) + f (K 0) * g (gen 0 .E))
    (hF : b (0, .F) = f (gen 0 .F) * g (Kinv 0) + g (gen 0 .F)) :
    ∀ r ∈ relations 1, TensorPower.evalSeries b r = 0 := by
  obtain ⟨φ, hφ⟩ := exists_algHom_tensorPower_two f g h
  have hK : φ (K 0) = f (K 0) := by
    rw [K_eq_expElt, K_eq_expElt, map_expElt, map_expElt, (hφ _).1]
  have hK' : φ (Kinv 1) = g (Kinv 0) := by
    rw [Kinv_eq_expElt, Kinv_eq_expElt, map_expElt, map_expElt, (hφ _).2]
  have e : b = fun x => φ.comp (TensorPower.lift (comulGen 2) (evalSeries_comulGen 2))
      (gen x.1 x.2) := by
    funext ⟨i, x⟩
    obtain rfl := Subsingleton.elim 0 i
    rw [AlgHom.comp_apply, TensorPower.lift_gen]
    cases x
    · rw [hH, comulGen, Fin.sum_univ_two, map_add, (hφ _).1, (hφ _).2]
    · have e0 : comulE 2 0 = gen 0 .E := by simp [comulE]
      have e1 : comulE 2 1 = K 0 * gen 1 .E := by simp [comulE]
      rw [hE, comulGen, Fin.sum_univ_two, map_add, e0, e1, map_mul, (hφ _).1, (hφ _).2, hK]
    · have e0 : comulF 2 0 = gen 0 .F * Kinv 1 := by simp [comulF]
      have e1 : comulF 2 1 = gen 1 .F := by simp [comulF]
      rw [hF, comulGen, Fin.sum_univ_two, map_add, e0, e1, map_mul, (hφ _).1, (hφ _).2, hK']
  rw [e]
  exact TensorPower.evalSeries_algHom_eq_zero _

end ComparisonTheorems.RepresentationRing

end
