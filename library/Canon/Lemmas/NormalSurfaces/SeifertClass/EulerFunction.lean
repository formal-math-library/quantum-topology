/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.SeifertClass.CommonSign
import Canon.Lemmas.NormalSurfaces.SeifertClass.OrbifoldComplex

/-!
# A function of Euler number one

The free derivative of a word in the generators of an orbifold group is a combination of edges;
that of a relator bounds a combination of faces, which is unique when the group is infinite. The
sum of the coefficients at the faces of the relator, weighted by an orientation character, is an
equivariant function on the relators of Euler number one. So the Euler numbers see the degree of
an isomorphism of orbifold groups, whatever the base.

## Main results

* `NormalSurfaces.SeifertClass.IsOrbifoldSystem.exists_isEquivariant_eulerNumber`: the function.
-/

open Finset

namespace NormalSurfaces.SeifertClass

universe u

variable {Q : Type u} [Group Q] {n r : ℕ}

/-- The step along a generator, recording the edge passed. -/
noncomputable def derivPerm (gen : Fin n → Q) (j : Fin n) :
    Equiv.Perm (Q × (Edge Q n →₀ ℚ)) where
  toFun p := (gen j * p.1, Finsupp.single ⟨j, 1⟩ 1 + permute ℚ (gen j) p.2)
  invFun p := ((gen j)⁻¹ * p.1, permute ℚ (gen j)⁻¹ (p.2 - Finsupp.single ⟨j, 1⟩ 1))
  left_inv p := Prod.ext (inv_mul_cancel_left _ _) (Finsupp.ext fun e => by
    simp only [permute_apply, inv_inv, add_sub_cancel_left, inv_smul_smul])
  right_inv p := Prod.ext (mul_inv_cancel_left _ _) (Finsupp.ext fun e => by
    simp only [Finsupp.add_apply, permute_apply, inv_inv, smul_inv_smul, Finsupp.sub_apply]
    ring)

/-- The free derivative: the edges along a word from the identity. -/
noncomputable def freeDeriv (gen : Fin n → Q) (x : FreeGroup (Fin n)) : Edge Q n →₀ ℚ :=
  (FreeGroup.lift (derivPerm gen) x (1, 0)).2

variable {gen : Fin n → Q}

/-- The steps along a word. -/
theorem lift_derivPerm_apply (x : FreeGroup (Fin n)) (p : Q × (Edge Q n →₀ ℚ)) :
    FreeGroup.lift (derivPerm gen) x p =
      (FreeGroup.lift gen x * p.1, freeDeriv gen x + permute ℚ (FreeGroup.lift gen x) p.2) := by
  induction x using FreeGroup.induction_on generalizing p with
  | C1 => simp [freeDeriv, permute_one]
  | of j => simp [freeDeriv, derivPerm]
  | inv_of j _ =>
    simp [freeDeriv, derivPerm, Equiv.Perm.inv_def, sub_eq_neg_add, add_comm]
  | mul x y hx hy =>
    have e : freeDeriv gen (x * y) =
        freeDeriv gen x + permute ℚ (FreeGroup.lift gen x) (freeDeriv gen y) := by
      rw [freeDeriv, map_mul, Equiv.Perm.mul_apply, hy, hx]
      simp [freeDeriv]
    rw [map_mul, map_mul, Equiv.Perm.mul_apply, hy, hx, e, permute_mul, map_add, mul_assoc,
      add_assoc]

/-- The derivative of a product. -/
theorem freeDeriv_mul (x y : FreeGroup (Fin n)) : freeDeriv gen (x * y) =
    freeDeriv gen x + permute ℚ (FreeGroup.lift gen x) (freeDeriv gen y) := by
  rw [freeDeriv, map_mul, Equiv.Perm.mul_apply, lift_derivPerm_apply y,
    lift_derivPerm_apply x]
  simp

/-- The derivative of one. -/
theorem freeDeriv_one : freeDeriv gen 1 = 0 := by simp [freeDeriv]

/-- The derivative of a power of a generator. -/
theorem freeDeriv_of_pow (j : Fin n) (m : ℕ) : freeDeriv gen (FreeGroup.of j ^ m) =
    ∑ l ∈ range m, Finsupp.single (⟨j, gen j ^ l⟩ : Edge Q n) (1 : ℚ) := by
  induction m with
  | zero => simp [freeDeriv_one]
  | succ m ih =>
    rw [pow_succ, freeDeriv_mul, ih, sum_range_succ, map_pow, FreeGroup.lift_apply_of]
    simp [freeDeriv, derivPerm, permute_single]

/-- The derivative of a letter. -/
theorem freeDeriv_letter (l : Fin n × Bool) : freeDeriv gen (letterValue FreeGroup.of l) =
    Finsupp.single (⟨l.1, if l.2 then 1 else (gen l.1)⁻¹⟩ : Edge Q n) (signOf ℚ l.2) := by
  obtain ⟨j, b⟩ := l
  cases b <;> simp [freeDeriv, derivPerm, letterValue, signOf, Equiv.Perm.inv_def, permute_single]

/-- The derivative of a word is the chain of its sides. -/
theorem freeDeriv_wordValue (L : List (Fin n × Bool)) :
    freeDeriv gen (wordValue FreeGroup.of L) = relatorChain ℚ 1 (sides gen L) := by
  induction L with
  | nil => simp [wordValue, relatorChain, sides, freeDeriv_one]
  | cons l L ih =>
    have hl : FreeGroup.lift gen (letterValue FreeGroup.of l) = letterValue gen l := by
      obtain ⟨j, b⟩ := l
      cases b <;> simp [letterValue]
    rw [show wordValue FreeGroup.of (l :: L) = letterValue FreeGroup.of l *
      wordValue FreeGroup.of L by simp [wordValue], freeDeriv_mul, ih, freeDeriv_letter, hl]
    simp [relatorChain, sides, map_list_sum, Function.comp_def, permute_single]

/-- A word goes to its product. -/
theorem lift_wordValue (gen : Fin n → Q) (L : List (Fin n × Bool)) :
    FreeGroup.lift gen (wordValue FreeGroup.of L) = wordValue gen L := by
  rw [wordValue, wordValue, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  obtain ⟨j, b⟩ := l
  cases b <;> simp [letterValue]

variable {cone : Fin r → Fin n} {L : List (Fin n × Bool)}

/-- **A function of Euler number one.** -/
theorem IsOrbifoldSystem.exists_isEquivariant_eulerNumber [Infinite Q]
    (h : IsOrbifoldSystem gen cone L) (v : Q →* ℤˣ) :
    ∃ χ, IsEquivariant (v.comp (FreeGroup.lift gen))
        (relators (fun i => FreeGroup.of (cone i)) (fun i => orderOf (gen (cone i)))
          (wordValue FreeGroup.of L)) χ ∧
      eulerNumber (fun i => FreeGroup.of (cone i)) (fun i => orderOf (gen (cone i)))
        (wordValue FreeGroup.of L) χ = 1 := by
  classical
  set N := relators (fun i => FreeGroup.of (cone i)) (fun i => orderOf (gen (cone i)))
    (wordValue FreeGroup.of L) with hN
  have hker : N ≤ (FreeGroup.lift gen).ker := Subgroup.normalClosure_le_normal fun x hx => by
    rcases hx with rfl | ⟨i, rfl⟩
    · rw [SetLike.mem_coe, MonoidHom.mem_ker, lift_wordValue, h.word_eq]
    · simp [MonoidHom.mem_ker, pow_orderOf_eq_one]
  have hbound : ∀ x ∈ N, ∃ a, faceBoundary ℚ gen cone L a = freeDeriv gen x := fun x hx => by
    refine Subgroup.closure_induction
      (p := fun y _ => y ∈ N ∧ ∃ a, faceBoundary ℚ gen cone L a = freeDeriv gen y)
      ?_ ?_ ?_ ?_ hx |>.2
    · intro y hy
      refine ⟨Subgroup.subset_closure hy, ?_⟩
      obtain ⟨z, hz, hzy⟩ := Group.mem_conjugatesOfSet_iff.1 hy
      obtain ⟨u, rfl⟩ := isConj_iff.1 hzy
      have hz1 : FreeGroup.lift gen z = 1 := hker (Subgroup.subset_normalClosure hz)
      have hd : ∃ a, faceBoundary ℚ gen cone L a = freeDeriv gen z := by
        rcases hz with rfl | ⟨i, rfl⟩
        · exact ⟨_, (faceBoundary_single_inl 1).trans (freeDeriv_wordValue L).symm⟩
        · refine ⟨_, (faceBoundary_single_inr h.isOfFinOrder i 1).trans ?_⟩
          simp [coneChain, freeDeriv_of_pow]
      obtain ⟨a, ha⟩ := hd
      refine ⟨permute ℚ (FreeGroup.lift gen u) a, ?_⟩
      rw [← h.permute_faceBoundary, ha]
      have e := freeDeriv_mul (gen := gen) u u⁻¹
      rw [mul_inv_cancel, freeDeriv_one] at e
      rw [freeDeriv_mul, freeDeriv_mul, map_mul, hz1, mul_one, add_right_comm, ← e, zero_add]
    · exact ⟨one_mem _, 0, by rw [map_zero, freeDeriv_one]⟩
    · rintro y z _ _ ⟨hy, a, ha⟩ ⟨hz, a', ha'⟩
      refine ⟨mul_mem hy hz, a + a', ?_⟩
      rw [map_add, ha, ha', freeDeriv_mul, show FreeGroup.lift gen y = 1 from hker hy, permute_one]
    · rintro y _ ⟨hy, a, ha⟩
      refine ⟨inv_mem hy, -a, ?_⟩
      have e := freeDeriv_mul (gen := gen) y y⁻¹
      rw [mul_inv_cancel, freeDeriv_one, show FreeGroup.lift gen y = 1 from hker hy,
        permute_one] at e
      rw [map_neg, ha]
      exact neg_eq_of_add_eq_zero_right e.symm
  let lift' : FreeGroup (Fin n) → (Face gen cone →₀ ℚ) := fun x =>
    if hx : x ∈ N then (hbound x hx).choose else 0
  have hlift : ∀ x ∈ N, ∀ a, faceBoundary ℚ gen cone L a = freeDeriv gen x → lift' x = a :=
    fun x hx a ha => h.faceBoundary_injective (by
      simp only [lift', dif_pos hx, (hbound x hx).choose_spec, ha])
  let ℓ : (Face gen cone →₀ ℚ) →ₗ[ℚ] ℚ :=
    Finsupp.linearCombination ℚ (Sum.elim (fun q => charValue v q) fun _ => 0)
  have hℓ : ∀ g a, ℓ (permute ℚ g a) = charValue v g * ℓ a := fun g a => by
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy, mul_add]
    | single F b =>
      rcases F with q | F
      · simp only [ℓ, permute_single, Finsupp.linearCombination_single, smul_eq_mul,
          show g • (Sum.inl q : Face gen cone) = Sum.inl (g * q) from rfl, Sum.elim_inl,
          charValue_mul]
        ring
      · simp [ℓ, permute_single]
  refine ⟨fun x => ℓ (lift' x), ⟨fun x hx y hy => ?_, fun u x hx => ?_⟩, ?_⟩
  · show ℓ _ = _
    rw [hlift (x * y) (mul_mem hx hy) (lift' x + lift' y) ?_, map_add]
    simp only [lift', dif_pos hx, dif_pos hy, map_add, (hbound x hx).choose_spec,
      (hbound y hy).choose_spec, freeDeriv_mul, show FreeGroup.lift gen x = 1 from hker hx,
      permute_one]
  · show ℓ _ = _
    rw [hlift _ (Subgroup.normalClosure_normal.conj_mem x hx u)
      (permute ℚ (FreeGroup.lift gen u) (lift' x)) ?_, hℓ]
    · rfl
    · have e := freeDeriv_mul (gen := gen) u u⁻¹
      rw [mul_inv_cancel, freeDeriv_one] at e
      rw [← h.permute_faceBoundary]
      simp only [lift', dif_pos hx, (hbound x hx).choose_spec]
      rw [freeDeriv_mul, freeDeriv_mul, map_mul, show FreeGroup.lift gen x = 1 from hker hx,
        mul_one, add_right_comm, ← e, zero_add]
  · have hR : ℓ (lift' (wordValue FreeGroup.of L)) = 1 := by
      rw [hlift _ (Subgroup.subset_normalClosure (Set.mem_insert _ _)) _
        ((faceBoundary_single_inl 1).trans (freeDeriv_wordValue L).symm)]
      simp [ℓ]
    have hc : ∀ i, ℓ (lift' (FreeGroup.of (cone i) ^ orderOf (gen (cone i)))) = 0 := fun i => by
      rw [hlift _ (Subgroup.subset_normalClosure (Or.inr ⟨i, rfl⟩))
        (Finsupp.single (Sum.inr ⟨i, QuotientGroup.mk 1⟩) 1) ((faceBoundary_single_inr
          h.isOfFinOrder i 1).trans (by simp [coneChain, freeDeriv_of_pow]))]
      simp [ℓ]
    simp [eulerNumber, hR, hc]

end NormalSurfaces.SeifertClass
