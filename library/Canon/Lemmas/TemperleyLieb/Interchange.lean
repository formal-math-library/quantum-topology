import Canon.Lemmas.TemperleyLieb.StackLaws
import Canon.Lemmas.TemperleyLieb.Ops

section

/-!
# The interchange law for stacking and juxtaposition

Placing pairings side by side and then stacking is the same as stacking and then placing side by
side, and the closed loops add up. The proof compares colouring matrices: the matrix of a
juxtaposition is the product of the entries of the two halves.
-/

namespace TemperleyLiebB

open Sum

section

variable {m n m' n' : ℕ}

/-- Two pairings without fixed points placed side by side form a pairing without fixed points. -/
theorem isPairing_tensorPartner {f : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    {g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n'} (hf : IsPairing f ∅) (hg : IsPairing g ∅) :
    IsPairing (tensorPartner f g) ∅ := by
  obtain ⟨h1, h2⟩ := isPairing_sumMap hf hg
  refine ⟨fun w => ?_, fun w => ?_⟩
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective w
    rw [tensorPartner_apply, tensorPartner_apply, h1]
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective w
    rw [tensorPartner_apply]
    simp only [Set.mem_empty_iff_false, iff_false]
    intro e
    exact Set.notMem_empty _ ((h2 w).1 ((tensorEquiv m n m' n').injective e))

/-- The colouring matrix of a juxtaposition: each entry is the product of the entries of the two
halves at the restricted colourings. -/
theorem colMatrix_tensorPartner (C : Type*) (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') (X : Fin (m + m') → C) (Y : Fin (n + n') → C) :
    colMatrix C (tensorPartner f g) X Y =
      colMatrix C f (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j)) *
        colMatrix C g (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j)) := by
  classical
  unfold colMatrix wt
  have h : Compat (tensorPartner f g) (Sum.elim X Y) ↔
      Compat f (Sum.elim (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j))) ∧
      Compat g (Sum.elim (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j))) :=
    forall_tensorPartner_elim_iff f g X Y
  by_cases h1 : Compat f (Sum.elim (fun i => X (Fin.castAdd m' i)) (fun j => Y (Fin.castAdd n' j)))
  · by_cases h2 : Compat g (Sum.elim (fun i => X (Fin.natAdd m i)) (fun j => Y (Fin.natAdd n j)))
    · rw [if_pos h1, if_pos h2, if_pos (h.2 ⟨h1, h2⟩)]
    · rw [if_pos h1, if_neg h2, if_neg (fun hc => h2 (h.1 hc).2)]
  · rw [if_neg h1, if_neg (fun hc => h1 (h.1 hc).1), zero_mul]

end

/-- A sum over the colourings of `m + m'` points is a double sum over the colourings of the
first `m` and of the last `m'` points. -/
theorem sum_fin_add_pi {C : Type*} [Fintype C] {m m' : ℕ}
    (F : (Fin m → C) → (Fin m' → C) → ℕ) :
    (∑ Y : Fin (m + m') → C, F (fun i => Y (Fin.castAdd m' i)) (fun i => Y (Fin.natAdd m i))) =
      ∑ Y₁ : Fin m → C, ∑ Y₂ : Fin m' → C, F Y₁ Y₂ := by
  rw [← Fintype.sum_prod_type (f := fun p : (Fin m → C) × (Fin m' → C) => F p.1 p.2)]
  refine (Fintype.sum_equiv (Fin.appendEquiv m m') _ _ fun p => ?_).symm
  simp [Fin.appendEquiv]

section

variable {l m p l' m' p' : ℕ}

/-- **Interchange law.** Stacking two juxtapositions gives the juxtaposition of the two stacks,
and the numbers of closed loops add up. -/
theorem stack_tensorPartner {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {b : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    {a' : Fin l' ⊕ Fin m' → Fin l' ⊕ Fin m'} {b' : Fin m' ⊕ Fin p' → Fin m' ⊕ Fin p'}
    (ha : IsPairing a ∅) (hb : IsPairing b ∅) (ha' : IsPairing a' ∅) (hb' : IsPairing b' ∅) :
    (stack (tensorPartner a a') (tensorPartner b b')).2 = (stack a b).2 + (stack a' b').2 ∧
      (stack (tensorPartner a a') (tensorPartner b b')).1 =
        tensorPartner (stack a b).1 (stack a' b').1 := by
  have hab := isPairing_stack ha hb
  have hab' := isPairing_stack ha' hb'
  have hT := isPairing_tensorPartner ha ha'
  have hT' := isPairing_tensorPartner hb hb'
  have e1 := colMatrix_mul (C := Bool) hT hT'
  have e2 : colMatrix Bool (tensorPartner a a') * colMatrix Bool (tensorPartner b b') =
      2 ^ ((stack a b).2 + (stack a' b').2) •
        colMatrix Bool (tensorPartner (stack a b).1 (stack a' b').1) := by
    ext X Z
    rw [Matrix.mul_apply, Matrix.smul_apply, colMatrix_tensorPartner]
    simp only [colMatrix_tensorPartner]
    have k1 := congrFun (congrFun (colMatrix_mul (C := Bool) ha hb)
      (fun i => X (Fin.castAdd l' i))) (fun j => Z (Fin.castAdd p' j))
    have k2 := congrFun (congrFun (colMatrix_mul (C := Bool) ha' hb')
      (fun i => X (Fin.natAdd l i))) (fun j => Z (Fin.natAdd p j))
    rw [Matrix.mul_apply, Matrix.smul_apply, Fintype.card_bool] at k1 k2
    rw [sum_fin_add_pi (fun Y₁ Y₂ =>
      colMatrix Bool a (fun i => X (Fin.castAdd l' i)) Y₁ *
        colMatrix Bool a' (fun i => X (Fin.natAdd l i)) Y₂ *
        (colMatrix Bool b Y₁ (fun j => Z (Fin.castAdd p' j)) *
          colMatrix Bool b' Y₂ (fun j => Z (Fin.natAdd p j))))]
    have : ∀ (Y₁ : Fin m → Bool) (Y₂ : Fin m' → Bool),
        colMatrix Bool a (fun i => X (Fin.castAdd l' i)) Y₁ *
          colMatrix Bool a' (fun i => X (Fin.natAdd l i)) Y₂ *
          (colMatrix Bool b Y₁ (fun j => Z (Fin.castAdd p' j)) *
            colMatrix Bool b' Y₂ (fun j => Z (Fin.natAdd p j))) =
        (colMatrix Bool a (fun i => X (Fin.castAdd l' i)) Y₁ *
          colMatrix Bool b Y₁ (fun j => Z (Fin.castAdd p' j))) *
        (colMatrix Bool a' (fun i => X (Fin.natAdd l i)) Y₂ *
          colMatrix Bool b' Y₂ (fun j => Z (Fin.natAdd p j))) := by
      intro Y₁ Y₂; ring
    simp only [this]
    rw [← Finset.sum_mul_sum, k1, k2]
    simp only [smul_eq_mul]
    ring
  rw [e1, Fintype.card_bool] at e2
  exact eq_of_pow_smul_colMatrix_eq (isPairing_stack hT hT') (isPairing_tensorPartner hab hab') e2

/-- Identity strands side by side are identity strands. -/
theorem tensorPartner_idPartner (a b : ℕ) :
    tensorPartner (idPartner a) (idPartner b) = idPartner (a + b) := by
  funext w
  obtain ⟨w, rfl⟩ := (tensorEquiv a a b b).surjective w
  rw [tensorPartner_apply]
  rcases w with (i | i) | (i | i) <;> rfl

end

end TemperleyLiebB


end

section

/-!
# Associativity of juxtaposition of pairings

`tensorPartner (tensorPartner f g) h` and `tensorPartner f (tensorPartner g h)` are the same
pairing once `Fin (m + m' + m'')` is identified with `Fin (m + (m' + m''))`.
-/

namespace TemperleyLiebB

open Sum

variable {m n m' n' m'' n'' : ℕ}

/-- The identification of the boundary points of three strips side by side, bracketed to the
left, with those bracketed to the right. -/
def assocCast (m n m' n' m'' n'' : ℕ) :
    Fin (m + m' + m'') ⊕ Fin (n + n' + n'') → Fin (m + (m' + m'')) ⊕ Fin (n + (n' + n'')) :=
  Sum.map (Fin.cast (Nat.add_assoc m m' m'')) (Fin.cast (Nat.add_assoc n n' n''))

/-- The associativity cast keeps the ends of the first diagram in the first place. -/
theorem assocCast_left (u : Fin m ⊕ Fin n) :
    assocCast m n m' n' m'' n''
      (tensorEquiv (m + m') (n + n') m'' n'' (inl (tensorEquiv m n m' n' (inl u)))) =
    tensorEquiv m n (m' + m'') (n' + n'') (inl u) := by
  rcases u with i | j
  · simp only [tensorEquiv_inl_inl, assocCast, Sum.map_inl]
    congr 1
  · simp only [tensorEquiv_inl_inr, assocCast, Sum.map_inr]
    congr 1

/-- The associativity cast keeps the ends of the second diagram in the middle. -/
theorem assocCast_mid (v : Fin m' ⊕ Fin n') :
    assocCast m n m' n' m'' n''
      (tensorEquiv (m + m') (n + n') m'' n'' (inl (tensorEquiv m n m' n' (inr v)))) =
    tensorEquiv m n (m' + m'') (n' + n'')
      (inr (tensorEquiv m' n' m'' n'' (inl v))) := by
  rcases v with i | j
  · simp only [tensorEquiv_inl_inl, tensorEquiv_inr_inl, assocCast, Sum.map_inl]
    congr 1
  · simp only [tensorEquiv_inl_inr, tensorEquiv_inr_inr, assocCast, Sum.map_inr]
    congr 1

/-- The associativity cast keeps the ends of the third diagram in the last place. -/
theorem assocCast_right (t : Fin m'' ⊕ Fin n'') :
    assocCast m n m' n' m'' n'' (tensorEquiv (m + m') (n + n') m'' n'' (inr t)) =
    tensorEquiv m n (m' + m'') (n' + n'')
      (inr (tensorEquiv m' n' m'' n'' (inr t))) := by
  rcases t with i | j
  · simp only [tensorEquiv_inr_inl, assocCast, Sum.map_inl]
    congr 1
    ext
    simp [Nat.add_assoc]
  · simp only [tensorEquiv_inr_inr, assocCast, Sum.map_inr]
    congr 1
    ext
    simp [Nat.add_assoc]

/-- **Juxtaposition is associative**: the identification of the two bracketings carries the
left-bracketed pairing to the right-bracketed one. -/
theorem assocCast_tensorPartner (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n)
    (g : Fin m' ⊕ Fin n' → Fin m' ⊕ Fin n') (h : Fin m'' ⊕ Fin n'' → Fin m'' ⊕ Fin n'')
    (w : Fin (m + m' + m'') ⊕ Fin (n + n' + n'')) :
    assocCast m n m' n' m'' n'' (tensorPartner (tensorPartner f g) h w) =
      tensorPartner f (tensorPartner g h) (assocCast m n m' n' m'' n'' w) := by
  obtain ⟨w, rfl⟩ := (tensorEquiv (m + m') (n + n') m'' n'').surjective w
  rcases w with w | t
  · obtain ⟨w, rfl⟩ := (tensorEquiv m n m' n').surjective w
    rcases w with u | v
    · rw [tensorPartner_apply, Sum.map_inl, tensorPartner_apply, Sum.map_inl, assocCast_left,
        assocCast_left, tensorPartner_apply, Sum.map_inl]
    · rw [tensorPartner_apply, Sum.map_inl, tensorPartner_apply, Sum.map_inr, assocCast_mid,
        assocCast_mid, tensorPartner_apply, Sum.map_inr, tensorPartner_apply, Sum.map_inl]
  · rw [tensorPartner_apply, Sum.map_inr, assocCast_right, assocCast_right, tensorPartner_apply,
      Sum.map_inr, tensorPartner_apply, Sum.map_inr]

end TemperleyLiebB


end
