/-
Laws of stacking, derived from the colouring matrices: associativity with the loop count,
the identity pairing as a two-sided unit, and compatibility with reflection.
-/
import Canon.Lemmas.TemperleyLieb.StackMatrix

namespace TemperleyLiebB

open Sum

/-- The colouring matrix at two constant colourings of one colour is `1`. -/
theorem colMatrix_const {C : Type*} {m n : ℕ} (f : Fin m ⊕ Fin n → Fin m ⊕ Fin n) (a : C) :
    colMatrix C f (fun _ => a) (fun _ => a) = 1 := by
  classical
  unfold colMatrix wt
  rw [if_pos]
  intro w
  rcases w with w | w <;> rcases f _ with v | v <;> rfl

/-- A pairing without fixed points is determined by its colouring matrix with two colours. -/
theorem colMatrix_injective {m n : ℕ} {f g : Fin m ⊕ Fin n → Fin m ⊕ Fin n} (hf : IsPairing f ∅)
    (hg : IsPairing g ∅) (h : colMatrix Bool f = colMatrix Bool g) : f = g := by
  classical
  funext x
  let c : Fin m ⊕ Fin n → Bool := fun w => decide (w = x ∨ w = f x)
  have hc : Compat f c := by
    intro w
    simp only [c, decide_eq_decide]
    constructor
    · rintro (e | e)
      · right; rw [← e, hf.1]
      · left; rw [← hf.1 w, e, hf.1]
    · rintro (e | e)
      · right; rw [e]
      · left; rw [e, hf.1]
  have h1 : colMatrix Bool f (c ∘ inl) (c ∘ inr) = 1 := by
    unfold colMatrix wt
    rw [Sum.elim_comp_inl_inr, if_pos hc]
  rw [h] at h1
  have hc' : Compat g c := by
    unfold colMatrix wt at h1
    rw [Sum.elim_comp_inl_inr] at h1
    by_contra hn
    rw [if_neg hn] at h1
    exact absurd h1 (by decide)
  have h2 := hc' x
  simp only [c, decide_eq_decide, true_or, iff_true] at h2
  rcases h2 with e | e
  · exact absurd ((hg.2 x).1 e) (Set.notMem_empty x)
  · exact e.symm

/-- Two multiples of 0/1 colouring matrices by powers of two agree only if the powers and the
pairings agree. -/
theorem eq_of_pow_smul_colMatrix_eq {m n : ℕ} {f g : Fin m ⊕ Fin n → Fin m ⊕ Fin n}
    (hf : IsPairing f ∅) (hg : IsPairing g ∅) {i j : ℕ}
    (h : (2 : ℕ) ^ i • colMatrix Bool f = 2 ^ j • colMatrix Bool g) : i = j ∧ f = g := by
  have h1 := congrFun (congrFun h (fun _ => true)) (fun _ => true)
  simp only [Matrix.smul_apply, colMatrix_const, smul_eq_mul, mul_one] at h1
  have hij : i = j := Nat.pow_right_injective (le_refl 2) h1
  refine ⟨hij, colMatrix_injective hf hg ?_⟩
  subst hij
  ext c c'
  have h2 := congrFun (congrFun h c) c'
  simp only [Matrix.smul_apply, smul_eq_mul] at h2
  exact Nat.eq_of_mul_eq_mul_left (by positivity) h2

section laws

variable {l m p q : ℕ}

/-- Stacking is associative, and the loop counts of the two ways of stacking three pairings
agree. -/
theorem stack_assoc {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {b : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    {c : Fin p ⊕ Fin q → Fin p ⊕ Fin q} (ha : IsPairing a ∅) (hb : IsPairing b ∅)
    (hc : IsPairing c ∅) :
    (stack a b).2 + (stack (stack a b).1 c).2 = (stack b c).2 + (stack a (stack b c).1).2 ∧
      (stack (stack a b).1 c).1 = (stack a (stack b c).1).1 := by
  have hab := isPairing_stack ha hb
  have hbc := isPairing_stack hb hc
  have e1 : colMatrix Bool a * colMatrix Bool b * colMatrix Bool c =
      2 ^ ((stack a b).2 + (stack (stack a b).1 c).2) •
        colMatrix Bool (stack (stack a b).1 c).1 := by
    rw [colMatrix_mul ha hb, Matrix.smul_mul, colMatrix_mul hab hc, smul_smul, ← pow_add,
      Fintype.card_bool]
  have e2 : colMatrix Bool a * (colMatrix Bool b * colMatrix Bool c) =
      2 ^ ((stack b c).2 + (stack a (stack b c).1).2) •
        colMatrix Bool (stack a (stack b c).1).1 := by
    rw [colMatrix_mul hb hc, Matrix.mul_smul, colMatrix_mul ha hbc, smul_smul, ← pow_add,
      Fintype.card_bool]
  rw [Matrix.mul_assoc, e2] at e1
  exact (eq_of_pow_smul_colMatrix_eq (isPairing_stack ha hbc) (isPairing_stack hab hc) e1).imp
    Eq.symm Eq.symm

/-- The identity pairing is a pairing without fixed points. -/
theorem isPairing_idPartner (n : ℕ) : IsPairing (idPartner n) ∅ := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rcases w with w | w <;> rfl
  · rcases w with w | w <;> simp [idPartner]

/-- The colouring matrix of the identity pairing is the identity matrix. -/
theorem colMatrix_idPartner (C : Type*) [DecidableEq C] (n : ℕ) :
    colMatrix C (idPartner n) = 1 := by
  ext c c'
  unfold colMatrix wt
  rw [Matrix.one_apply]
  have : Compat (idPartner n) (Sum.elim c c') ↔ c = c' := by
    constructor
    · intro h
      funext i
      exact (h (inl i)).symm
    · rintro rfl w
      rcases w with w | w <;> rfl
  by_cases hc : c = c'
  · rw [if_pos (this.2 hc), if_pos hc]
  · rw [if_neg (fun h => hc (this.1 h)), if_neg hc]

/-- Stacking a pairing on the identity pairing changes nothing and closes no loop. -/
theorem stack_idPartner_left {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} (ha : IsPairing a ∅) :
    (stack (idPartner l) a).2 = 0 ∧ (stack (idPartner l) a).1 = a := by
  have e := colMatrix_mul (C := Bool) (isPairing_idPartner l) ha
  rw [colMatrix_idPartner, Matrix.one_mul, Fintype.card_bool] at e
  have e' : (2 : ℕ) ^ 0 • colMatrix Bool a =
      2 ^ (stack (idPartner l) a).2 • colMatrix Bool (stack (idPartner l) a).1 := by
    rw [pow_zero, one_smul]; exact e
  exact (eq_of_pow_smul_colMatrix_eq ha (isPairing_stack (isPairing_idPartner l) ha) e').imp
    Eq.symm Eq.symm

/-- Stacking the identity pairing on a pairing changes nothing and closes no loop. -/
theorem stack_idPartner_right {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} (ha : IsPairing a ∅) :
    (stack a (idPartner m)).2 = 0 ∧ (stack a (idPartner m)).1 = a := by
  have e := colMatrix_mul (C := Bool) ha (isPairing_idPartner m)
  rw [colMatrix_idPartner, Matrix.mul_one, Fintype.card_bool] at e
  have e' : (2 : ℕ) ^ 0 • colMatrix Bool a =
      2 ^ (stack a (idPartner m)).2 • colMatrix Bool (stack a (idPartner m)).1 := by
    rw [pow_zero, one_smul]; exact e
  exact (eq_of_pow_smul_colMatrix_eq ha (isPairing_stack ha (isPairing_idPartner m)) e').imp
    Eq.symm Eq.symm

/-- The reflection of a pairing without fixed points is one. -/
theorem isPairing_flipPartner {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} (ha : IsPairing a ∅) :
    IsPairing (flipPartner a) ∅ := by
  refine ⟨fun w => ?_, fun w => ?_⟩
  · simp [flipPartner, ha.1]
  · simp only [flipPartner, Set.mem_empty_iff_false, iff_false]
    intro e
    have : a w.swap = w.swap := by
      have := congrArg Sum.swap e
      simpa using this
    exact Set.notMem_empty _ ((ha.2 _).1 this)

/-- The colouring matrix of the reflected pairing is the transpose. -/
theorem colMatrix_flipPartner (C : Type*) (a : Fin l ⊕ Fin m → Fin l ⊕ Fin m) :
    colMatrix C (flipPartner a) = (colMatrix C a).transpose := by
  classical
  ext c c'
  rw [Matrix.transpose_apply]
  unfold colMatrix wt
  have hswap : (Sum.elim c c' : Fin m ⊕ Fin l → C) ∘ Sum.swap = Sum.elim c' c := by
    funext w
    rcases w with w | w <;> rfl
  have : Compat (flipPartner a) (Sum.elim c c') ↔ Compat a (Sum.elim c' c) := by
    rw [← hswap]
    unfold Compat flipPartner
    constructor
    · intro h w
      have := h w.swap
      simpa using this
    · intro h w
      have := h w.swap
      simpa using this
  rw [show Compat (flipPartner a) (Sum.elim c c') = Compat a (Sum.elim c' c) from propext this]

/-- Reflection reverses stacking and keeps the number of loops. -/
theorem stack_flipPartner {a : Fin l ⊕ Fin m → Fin l ⊕ Fin m} {b : Fin m ⊕ Fin p → Fin m ⊕ Fin p}
    (ha : IsPairing a ∅) (hb : IsPairing b ∅) :
    (stack (flipPartner b) (flipPartner a)).2 = (stack a b).2 ∧
      (stack (flipPartner b) (flipPartner a)).1 = flipPartner (stack a b).1 := by
  have e := colMatrix_mul (C := Bool) (isPairing_flipPartner hb) (isPairing_flipPartner ha)
  rw [colMatrix_flipPartner, colMatrix_flipPartner, ← Matrix.transpose_mul, colMatrix_mul ha hb,
    Matrix.transpose_smul, ← colMatrix_flipPartner] at e
  exact (eq_of_pow_smul_colMatrix_eq (isPairing_flipPartner (isPairing_stack ha hb))
    (isPairing_stack (isPairing_flipPartner hb) (isPairing_flipPartner ha)) e).imp Eq.symm Eq.symm

end laws

end TemperleyLiebB
