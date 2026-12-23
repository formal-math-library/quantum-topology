/-
The braiding of the vector representation of type A at every parameter.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBraidingField
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.TypeAVector.Braiding
import Canon.Lemmas.Tilting.TypeA.VectorRepresentation

/-!
# The braiding of the vector representation at every parameter

At every unit `q` of a field, a root of unity or not, the map `vectorBraiding` with `u = 1` on the
square of the vector representation of the restricted quantum group of type `A_n` commutes with
the quantum group.

## Main results

* `QuantumGroup.TypeAVector.isRepHom_vectorBraiding`.
-/

open TensorProduct

noncomputable section

namespace QuantumGroup.TypeAVector

section Operators

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V] {n : ℕ}

/-- The braiding of the vector representation commutes with the coproduct `f ⊗ 1 + g ⊗ f` of a
lowering operator. -/
theorem vectorBraiding_comp_lower (e : Module.Basis (Fin (n + 1)) k V) {q : k} (hq : q ≠ 0)
    (i : Fin n) (f g : Module.End k V)
    (hf : ∀ a, f (e a) = if a = i.castSucc then e i.succ else 0)
    (hg : ∀ a, g (e a) = (if a = i.castSucc then q⁻¹ else if a = i.succ then q else 1) • e a) :
    vectorBraiding e 1 q ∘ₗ (TensorProduct.map f LinearMap.id + TensorProduct.map g f) =
      (TensorProduct.map f LinearMap.id + TensorProduct.map g f) ∘ₗ vectorBraiding e 1 q := by
  refine (e.tensorProduct e).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  rw [Module.Basis.tensorProduct_apply]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, vectorBraiding_apply, one_smul, map_add, map_smul, hf, hg]
  by_cases ha : a = i.castSucc <;> by_cases hb : b = i.castSucc
  · subst ha hb
    simp only [if_true, vectorBraiding_apply, map_smul, ← TensorProduct.smul_tmul', one_smul,
      if_neg hi.ne, if_neg hi.ne', if_pos hi, if_neg hi.not_gt, lt_irrefl, if_false]
    match_scalars
    · field_simp
    · field_simp
      ring
  · subst ha
    have h1 : b < i.succ ↔ b < i.castSucc := by simp [Fin.lt_def, Fin.ext_iff] at hb ⊢; omega
    simp only [if_true, vectorBraiding_apply, ← TensorProduct.smul_tmul', one_smul,
      if_neg hb, if_neg (Ne.symm hb), h1, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      map_zero, add_zero, zero_add, eq_comm (a := i.succ)]
  · subst hb
    have h1 : i.castSucc < a ↔ i.succ < a ∨ a = i.succ := by
      simp [Fin.lt_def, Fin.ext_iff] at ha ⊢; omega
    simp only [if_true, vectorBraiding_apply, map_smul, ← TensorProduct.smul_tmul', one_smul,
      if_neg ha, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, add_zero, zero_add]
    by_cases h2 : a = i.succ
    · subst h2
      simp only [if_true, if_pos hi, lt_irrefl, if_false]
      match_scalars
      field_simp
      ring
    · simp [h1, h2]
  · simp [ha, hb]

/-- The braiding of the vector representation commutes with the coproduct `f ⊗ g + 1 ⊗ f` of a
raising operator. -/
theorem vectorBraiding_comp_raise (e : Module.Basis (Fin (n + 1)) k V) {q : k} (hq : q ≠ 0)
    (i : Fin n) (f g : Module.End k V)
    (hf : ∀ a, f (e a) = if a = i.succ then e i.castSucc else 0)
    (hg : ∀ a, g (e a) = (if a = i.castSucc then q else if a = i.succ then q⁻¹ else 1) • e a) :
    vectorBraiding e 1 q ∘ₗ (TensorProduct.map f g + TensorProduct.map LinearMap.id f) =
      (TensorProduct.map f g + TensorProduct.map LinearMap.id f) ∘ₗ vectorBraiding e 1 q := by
  refine (e.tensorProduct e).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  have hi : i.castSucc < i.succ := Fin.castSucc_lt_succ
  rw [Module.Basis.tensorProduct_apply]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, vectorBraiding_apply, one_smul, map_add, map_smul, hf, hg]
  by_cases ha : a = i.succ <;> by_cases hb : b = i.succ
  · subst ha hb
    simp only [if_true, vectorBraiding_apply, map_smul, TensorProduct.tmul_smul, one_smul,
      if_neg hi.ne, if_neg hi.ne', if_pos hi, if_neg hi.not_gt, lt_irrefl, if_false]
    match_scalars
    · field_simp
      ring
    · field_simp
      ring
  · subst ha
    have h1 : b < i.succ ↔ b < i.castSucc ∨ b = i.castSucc := by
      simp [Fin.lt_def, Fin.ext_iff] at hb ⊢; omega
    simp only [if_true, vectorBraiding_apply, map_smul, TensorProduct.tmul_smul, one_smul,
      if_neg hb, if_neg (Ne.symm hb), TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      map_zero, add_zero]
    by_cases h2 : b = i.castSucc
    · subst h2
      simp only [if_true, if_pos hi, lt_irrefl, if_false]
      match_scalars
      field_simp
      ring
    · simp [h1, h2, eq_comm (a := i.castSucc)]
  · subst hb
    have h1 : i.succ < a ↔ i.castSucc < a := by
      simp [Fin.lt_def, Fin.ext_iff] at ha ⊢; omega
    simp only [if_true, vectorBraiding_apply, TensorProduct.tmul_smul, one_smul, h1,
      if_neg ha, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
    by_cases h2 : a = i.castSucc
    · simp [h2]
    · simp [h2]
  · simp [ha, hb]

/-- The braiding of the vector representation commutes with an operator that sends one square
`e c ⊗ e c` to another and kills the other basis tensors. -/
theorem vectorBraiding_comp_square (e : Module.Basis (Fin (n + 1)) k V) (q : k)
    {N : Module.End k (V ⊗[k] V)} {P : Prop} [Decidable P] {c d : Fin (n + 1)}
    (h : ∀ a b, N (e a ⊗ₜ[k] e b) = if P ∧ a = c ∧ b = c then e d ⊗ₜ[k] e d else 0) :
    vectorBraiding e 1 q ∘ₗ N = N ∘ₗ vectorBraiding e 1 q := by
  refine (e.tensorProduct e).ext fun p => ?_
  obtain ⟨a, b⟩ := p
  rw [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.comp_apply, h,
    vectorBraiding_apply, one_smul, map_add, map_smul, map_smul, h, h]
  by_cases h1 : P ∧ a = c ∧ b = c
  · obtain ⟨h1, rfl, rfl⟩ := h1
    simp [h1, vectorBraiding_apply]
  · have h2 : ¬(P ∧ b = c ∧ a = c) := fun h2 => h1 ⟨h2.1, h2.2.2, h2.2.1⟩
    rw [if_neg h1, if_neg h2, map_zero, smul_zero, smul_zero, add_zero]

end Operators

variable {m : ℕ} {k : Type*} [Field k] (q : kˣ)

/-- The divided powers `F_i^(r)`, `r ≥ 2`, act as zero. -/
theorem restrictedAction_F_eq_zero (i : Fin m) (r : ℕ) :
    restrictedAction m k q
      (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA m)) k q i (r + 2)) = 0 := by
  change Matrix.toLinAlgEquiv' (restrictedRep m k q _) = _
  rw [restrictedRep_F, show unitPower k i.succ i.castSucc (r + 2) = 0 from rfl, map_zero]

/-- The scalars by which `K_i` acts on the basis vectors. -/
theorem restrictedAction_K_single (i : Fin m) (a : Fin (m + 1)) :
    restrictedAction m k q (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA m)) k q
      ((RootDatum.rootLattice (CartanDatum.typeA m)).root i)) (Pi.single a 1) =
      (if a = i.castSucc then (q : k) else if a = i.succ then (q : k)⁻¹ else 1) •
        (Pi.single a 1 : Fin (m + 1) → k) := by
  rw [(single_mem_weightSpace k q a i).1, show (CartanDatum.typeA m).d i = 1 from rfl, pow_one,
    CartanDatum.typeAWeight_apply]
  congr 1
  have hi : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  by_cases h₁ : a = i.castSucc
  · subst h₁
    simp [hi.symm]
  · by_cases h₂ : a = i.succ
    · subst h₂
      simp [hi, hi.symm]
    · simp [Ne.symm h₁, Ne.symm h₂, h₁, h₂]

/-- The scalars by which `K_i⁻¹` acts on the basis vectors. -/
theorem restrictedAction_K_neg_single (i : Fin m) (a : Fin (m + 1)) :
    restrictedAction m k q (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA m)) k q
      (-(RootDatum.rootLattice (CartanDatum.typeA m)).root i)) (Pi.single a 1) =
      (if a = i.castSucc then (q : k)⁻¹ else if a = i.succ then (q : k) else 1) •
        (Pi.single a 1 : Fin (m + 1) → k) := by
  rw [RestrictedUq.K_neg_root_apply_of_mem_weightSpace (single_mem_weightSpace k q a) i,
    show (CartanDatum.typeA m).d i = 1 from rfl, pow_one, CartanDatum.typeAWeight_apply]
  congr 1
  have hi : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  by_cases h₁ : a = i.castSucc
  · subst h₁
    simp [hi.symm]
  · by_cases h₂ : a = i.succ
    · subst h₂
      simp [hi, hi.symm]
    · simp [Ne.symm h₁, Ne.symm h₂, h₁, h₂]

variable [Algebra ℚ k]

/-- The divided powers `E_i^(r)`, `r ≥ 2`, on the square of the vector representation. -/
theorem tensorRep_E_add_two (i : Fin m) (r : ℕ) (a b : Fin (m + 1)) :
    Hopf.tensorRep (restrictedAction m k q) (restrictedAction m k q)
        (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA m)) k q i (r + 2))
        ((Pi.single a 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single b 1 : Fin (m + 1) → k)) =
      if r = 0 ∧ a = i.succ ∧ b = i.succ then
        (Pi.single i.castSucc 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single i.castSucc 1 : Fin (m + 1) → k)
      else 0 := by
  rw [RestrictedUq.tensorRep_E_tmul, Finset.sum_eq_single 1]
  · rcases r with _ | r
    · rw [restrictedAction_E_single, restrictedAction_E_single]
      by_cases ha : a = i.succ <;> by_cases hb : b = i.succ
      · rw [if_pos ha, if_pos hb, if_pos ⟨rfl, ha, hb⟩, show 0 + 2 - 1 = 1 from rfl, mul_one,
          pow_one, pow_one, restrictedAction_K_single, if_pos rfl, TensorProduct.tmul_smul,
          smul_smul, show (CartanDatum.typeA m).d i = 1 from rfl, pow_one, Units.inv_mul, one_smul]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    · rw [show r + 1 + 2 - 1 = r + 2 by omega, restrictedAction_E_eq_zero]
      simp
  · intro s hs h1
    rcases s with _ | _ | s
    · rw [Nat.sub_zero, restrictedAction_E_eq_zero]
      simp
    · exact absurd rfl h1
    · rw [restrictedAction_E_eq_zero]
      simp
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- The divided powers `F_i^(r)`, `r ≥ 2`, on the square of the vector representation. -/
theorem tensorRep_F_add_two (i : Fin m) (r : ℕ) (a b : Fin (m + 1)) :
    Hopf.tensorRep (restrictedAction m k q) (restrictedAction m k q)
        (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA m)) k q i (r + 2))
        ((Pi.single a 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single b 1 : Fin (m + 1) → k)) =
      if r = 0 ∧ a = i.castSucc ∧ b = i.castSucc then
        (Pi.single i.succ 1 : Fin (m + 1) → k) ⊗ₜ[k] (Pi.single i.succ 1 : Fin (m + 1) → k)
      else 0 := by
  rw [RestrictedUq.tensorRep_F_tmul, Finset.sum_eq_single 1]
  · rcases r with _ | r
    · rw [show 0 + 2 - 1 = 1 from rfl, mul_one, pow_one, pow_one, restrictedAction_K_neg_single,
        map_smul, restrictedAction_F_single, restrictedAction_F_single]
      by_cases ha : a = i.castSucc <;> by_cases hb : b = i.castSucc
      · rw [if_pos ha, if_pos ha, if_pos hb, if_pos ⟨rfl, ha, hb⟩, ← TensorProduct.smul_tmul',
          smul_smul, show (CartanDatum.typeA m).d i = 1 from rfl, pow_one,
          mul_inv_cancel₀ q.ne_zero, one_smul]
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    · rw [show r + 1 + 2 - 1 = r + 2 by omega, restrictedAction_F_eq_zero]
      simp
  · intro s hs h1
    rcases s with _ | _ | s
    · rw [Nat.sub_zero, restrictedAction_F_eq_zero]
      simp
    · exact absurd rfl h1
    · rw [restrictedAction_F_eq_zero]
      simp
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The braiding of the vector representation commutes with the quantum group**, at every
parameter. -/
theorem isRepHom_vectorBraiding :
    Hopf.IsRepHom (Hopf.tensorRep (restrictedAction m k q) (restrictedAction m k q))
      (Hopf.tensorRep (restrictedAction m k q) (restrictedAction m k q))
      (vectorBraiding (Pi.basisFun k (Fin (m + 1))) 1 (q : k)) := by
  refine Hopf.isRepHom_of_adjoin_eq_top (RestrictedUq.adjoin_generators _ k q) ?_
  let e := Pi.basisFun k (Fin (m + 1))
  have he : ∀ a, e a = Pi.single a 1 := fun a => Pi.basisFun_apply _ _ a
  have hq := q.ne_zero
  rintro _ ((⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨μ, rfl⟩)
  · rcases r with _ | _ | r
    · dsimp only
      rw [RestrictedUq.E_zero, map_one]
      rfl
    · dsimp only
      rw [Hopf.tensorRep_of_comul_eq _ _ (RestrictedUq.comul_E_one _ k q i)]
      exact vectorBraiding_comp_raise e hq i _ _
        (fun a => by simp only [he]; exact restrictedAction_E_single k q i a)
        (fun a => by simp only [he]; exact restrictedAction_K_single q i a)
    · refine vectorBraiding_comp_square e q (P := r = 0) (c := i.succ) (d := i.castSucc)
        fun a b => ?_
      simp only [he]
      exact tensorRep_E_add_two q i r a b
  · rcases r with _ | _ | r
    · dsimp only
      rw [RestrictedUq.F_zero, map_one]
      rfl
    · have h : Hopf.tensorRep (restrictedAction m k q) (restrictedAction m k q)
          (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA m)) k q i 1) =
          TensorProduct.map (restrictedAction m k q (RestrictedUq.F _ k q i 1)) LinearMap.id +
            TensorProduct.map (restrictedAction m k q (RestrictedUq.K _ k q
              (-(RootDatum.rootLattice (CartanDatum.typeA m)).root i)))
              (restrictedAction m k q (RestrictedUq.F _ k q i 1)) :=
        TensorProduct.ext' fun v w => RestrictedUq.tensorRep_F_one_tmul i v w
      dsimp only
      rw [h]
      exact vectorBraiding_comp_lower e hq i _ _
        (fun a => by simp only [he]; exact restrictedAction_F_single k q i a)
        (fun a => by simp only [he]; exact restrictedAction_K_neg_single q i a)
    · refine vectorBraiding_comp_square e q (P := r = 0) (c := i.castSucc) (d := i.succ)
        fun a b => ?_
      simp only [he]
      exact tensorRep_F_add_two q i r a b
  · refine (e.tensorProduct e).ext fun p => ?_
    obtain ⟨a, b⟩ := p
    have hK : ∀ a, restrictedAction m k q (RestrictedUq.K _ k q μ) (e a) =
        ((q ^ rootExp m a μ : kˣ) : k) • e a := fun a => by
      rw [he]
      change Matrix.toLinAlgEquiv' (restrictedRep m k q _) (Pi.single a 1) = _
      rw [restrictedRep_K, Matrix.toLinAlgEquiv'_apply, rootTorus, Matrix.mulVec_single_one]
      funext b
      rcases eq_or_ne b a with rfl | h
      · simp [Matrix.col_apply]
      · simp [Matrix.col_apply, h]
    rw [Module.Basis.tensorProduct_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      RestrictedUq.tensorRep_K_tmul, hK, hK, vectorBraiding_apply, one_smul, map_add, map_smul,
      map_smul, RestrictedUq.tensorRep_K_tmul, RestrictedUq.tensorRep_K_tmul, hK, hK,
      TensorProduct.smul_tmul_smul, map_smul, vectorBraiding_apply, one_smul,
      TensorProduct.smul_tmul_smul]
    match_scalars <;> ring

end QuantumGroup.TypeAVector

end
