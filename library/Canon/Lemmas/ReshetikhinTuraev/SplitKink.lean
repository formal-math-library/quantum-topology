/-
A braid word with one more crossing on two new strands: components and linking matrix.
-/
import Canon.Lemmas.ReshetikhinTuraev.LinkingMatrix
import Canon.Lemmas.Inertia.Reindex
import Canon.Lemmas.Braid.Geometric

/-!
# A crossing on two new strands

For a braid word `w` on `n` strands and a sign `b`, the word `ReshetikhinTuraev.addKink w b` on
`n + 2` strands consists of the letters of `w` and of one crossing of the two new strands,
positive if `b` is true and negative otherwise.  Its closure has the components of the closure
of `w` and one more component, through the two new strands; the linking matrix is that of `w`
with one more row and column, zero except for the diagonal entry `1` or `-1`.  This is the
first Kirby move on the braid word: a new component with framing `±1` that does not link the
others.
-/

open Equiv

namespace ReshetikhinTuraev

variable {n : ℕ}

/-- The letter of a word on `n` strands as a letter of a word on `n + 2` strands. -/
def liftLetter (l : Fin (n - 1) × Bool) : Fin (n + 2 - 1) × Bool :=
  (Fin.castLE (by omega) l.1, l.2)

/-- The braid word on `n + 2` strands that consists of the letters of the word `w` on the first
`n` strands and of one crossing of the two new strands, positive if `b` is true and negative
otherwise. -/
def addKink (w : List (Fin (n - 1) × Bool)) (b : Bool) : List (Fin (n + 2 - 1) × Bool) :=
  (⟨n, by omega⟩, b) :: w.map liftLetter

/-- A position among `n` strands as a position among `n + 2` strands. -/
def liftPos (x : Fin n) : Fin (n + 2) :=
  Fin.castLE (by omega) x

theorem liftPos_injective : Function.Injective (liftPos : Fin n → Fin (n + 2)) :=
  Fin.castLE_injective (Nat.le_add_right n 2)

/-- The first of the two new positions. -/
def newPos₀ (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩

/-- The second of the two new positions. -/
def newPos₁ (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

/-- Every position among `n + 2` strands is an old position or one of the two new ones. -/
theorem eq_liftPos_or (y : Fin (n + 2)) :
    (∃ x : Fin n, y = liftPos x) ∨ y = newPos₀ n ∨ y = newPos₁ n := by
  by_cases h : y.val < n
  · exact Or.inl ⟨⟨y.val, h⟩, Fin.ext rfl⟩
  · by_cases h' : y.val = n
    · exact Or.inr (Or.inl (Fin.ext h'))
    · exact Or.inr (Or.inr (Fin.ext (by have := y.isLt; simp only [newPos₁]; omega)))

theorem liftPos_ne_newPos₀ (x : Fin n) : liftPos x ≠ newPos₀ n := fun h => by
  have := congrArg Fin.val h
  simp only [liftPos, newPos₀, Fin.val_castLE] at this
  omega

theorem liftPos_ne_newPos₁ (x : Fin n) : liftPos x ≠ newPos₁ n := fun h => by
  have := congrArg Fin.val h
  simp only [liftPos, newPos₁, Fin.val_castLE] at this
  omega

/-- The transposition of a lifted letter acts on the old positions as the transposition of the
letter. -/
theorem adjSwap_liftLetter_liftPos (l : Fin (n - 1) × Bool) (x : Fin n) :
    Braid.BraidGroup.adjSwap (n + 2) (liftLetter l).1 (liftPos x) =
      liftPos (Braid.BraidGroup.adjSwap n l.1 x) := by
  have h1 : (⟨(liftLetter l).1.val, by omega⟩ : Fin (n + 2)) =
      liftPos ⟨l.1.val, by omega⟩ := Fin.ext rfl
  have h2 : (⟨(liftLetter l).1.val + 1, by omega⟩ : Fin (n + 2)) =
      liftPos ⟨l.1.val + 1, by omega⟩ := Fin.ext rfl
  unfold Braid.BraidGroup.adjSwap
  rw [h1, h2]
  exact (liftPos_injective.swap_apply _ _ _)

/-- The transposition of a lifted letter fixes the new positions. -/
theorem adjSwap_liftLetter_of_le (l : Fin (n - 1) × Bool) {y : Fin (n + 2)} (hy : n ≤ y.val) :
    Braid.BraidGroup.adjSwap (n + 2) (liftLetter l).1 y = y := by
  unfold Braid.BraidGroup.adjSwap
  refine Equiv.swap_apply_of_ne_of_ne (fun h => ?_) fun h => ?_
  · have := congrArg Fin.val h
    have h3 := l.1.isLt
    simp only [liftLetter, Fin.val_castLE] at this
    omega
  · have := congrArg Fin.val h
    have h3 := l.1.isLt
    simp only [liftLetter, Fin.val_castLE] at this
    omega

/-- The permutation of the lifted word acts on the old positions as the permutation of the
word. -/
theorem strandPerm_map_liftLetter_liftPos (w : List (Fin (n - 1) × Bool)) (x : Fin n) :
    Braid.strandPerm (w.map liftLetter) (liftPos x) = liftPos (Braid.strandPerm w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, Braid.strandPerm_cons, Braid.strandPerm_cons, Perm.mul_apply,
      Perm.mul_apply, adjSwap_liftLetter_liftPos, ih]

/-- The permutation of the lifted word fixes the new positions. -/
theorem strandPerm_map_liftLetter_of_le (w : List (Fin (n - 1) × Bool)) {y : Fin (n + 2)}
    (hy : n ≤ y.val) : Braid.strandPerm (w.map liftLetter) y = y := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, Braid.strandPerm_cons, Perm.mul_apply, adjSwap_liftLetter_of_le l hy, ih]

/-- The transposition of the two new positions. -/
theorem adjSwap_new :
    Braid.BraidGroup.adjSwap (n + 2) (⟨n, by omega⟩ : Fin (n + 2 - 1)) =
      Equiv.swap (newPos₀ n) (newPos₁ n) := rfl

/-- The permutation of the word with a new crossing acts on the old positions as the
permutation of the word. -/
theorem strandPerm_addKink_liftPos (w : List (Fin (n - 1) × Bool)) (b : Bool) (x : Fin n) :
    Braid.strandPerm (addKink w b) (liftPos x) = liftPos (Braid.strandPerm w x) := by
  rw [addKink, Braid.strandPerm_cons, Perm.mul_apply, adjSwap_new,
    Equiv.swap_apply_of_ne_of_ne (liftPos_ne_newPos₀ x) (liftPos_ne_newPos₁ x),
    strandPerm_map_liftLetter_liftPos]

/-- The permutation of the word with a new crossing exchanges the two new positions. -/
theorem strandPerm_addKink_newPos₀ (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    Braid.strandPerm (addKink w b) (newPos₀ n) = newPos₁ n := by
  rw [addKink, Braid.strandPerm_cons, Perm.mul_apply, adjSwap_new, Equiv.swap_apply_left]
  exact strandPerm_map_liftLetter_of_le w (by simp [newPos₁])

/-- The iterates of the permutation of the word with a new crossing on the old positions. -/
theorem strandPerm_addKink_pow_liftPos (w : List (Fin (n - 1) × Bool)) (b : Bool) (k : ℕ)
    (x : Fin n) :
    (Braid.strandPerm (addKink w b) ^ k) (liftPos x) = liftPos ((Braid.strandPerm w ^ k) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Perm.mul_apply, Perm.mul_apply, strandPerm_addKink_liftPos, ih]

/-- Two old positions lie on one component of the closure of the word with a new crossing
exactly when they lie on one component of the closure of the word. -/
theorem sameCycle_addKink_liftPos_iff (w : List (Fin (n - 1) × Bool)) (b : Bool) (x y : Fin n) :
    (Braid.strandPerm (addKink w b)).SameCycle (liftPos x) (liftPos y) ↔
      (Braid.strandPerm w).SameCycle x y := by
  constructor
  · intro h
    obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
    rw [strandPerm_addKink_pow_liftPos] at hk
    exact ⟨(k : ℤ), by rw [zpow_natCast]; exact liftPos_injective hk⟩
  · intro h
    obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
    exact ⟨(k : ℤ), by rw [zpow_natCast, strandPerm_addKink_pow_liftPos, hk]⟩

/-- An old position and a new position do not lie on one component. -/
theorem not_sameCycle_addKink_liftPos (w : List (Fin (n - 1) × Bool)) (b : Bool) (x : Fin n)
    {y : Fin (n + 2)} (hy : n ≤ y.val) :
    ¬ (Braid.strandPerm (addKink w b)).SameCycle (liftPos x) y := fun h => by
  obtain ⟨k, -, hk⟩ := h.exists_pow_eq'
  rw [strandPerm_addKink_pow_liftPos] at hk
  have := congrArg Fin.val hk
  have h3 := ((Braid.strandPerm w ^ k) x).isLt
  simp only [liftPos, Fin.val_castLE] at this
  omega

/-- The two new positions lie on one component. -/
theorem sameCycle_addKink_new (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    (Braid.strandPerm (addKink w b)).SameCycle (newPos₀ n) (newPos₁ n) :=
  ⟨1, by rw [zpow_one]; exact strandPerm_addKink_newPos₀ w b⟩

/-! ### Crossing numbers -/

/-- The crossing numbers of the lifted word between old positions are those of the word. -/
theorem crossingAux_map_liftLetter (w : List (Fin (n - 1) × Bool)) (P : Perm (Fin (n + 2)))
    (p : Perm (Fin n)) (hP : ∀ x, P (liftPos x) = liftPos (p x)) (a b : Fin n) :
    crossingAux (w.map liftLetter) P (liftPos a) (liftPos b) = crossingAux w p a b := by
  induction w generalizing P p with
  | nil => rfl
  | cons l w ih =>
    have e1 : P ⟨(liftLetter l).1.val, by have := l.1.isLt; simp only [liftLetter]; omega⟩ =
        liftPos (p ⟨l.1.val, by omega⟩) := hP ⟨l.1.val, by omega⟩
    have e2 : P ⟨(liftLetter l).1.val + 1, by have := l.1.isLt; simp only [liftLetter]; omega⟩ =
        liftPos (p ⟨l.1.val + 1, by omega⟩) := hP ⟨l.1.val + 1, by omega⟩
    rw [List.map_cons, crossingAux, crossingAux,
      ih (P * Braid.BraidGroup.adjSwap (n + 2) (liftLetter l).1)
        (p * Braid.BraidGroup.adjSwap n l.1) fun x => by
          rw [Perm.mul_apply, Perm.mul_apply, adjSwap_liftLetter_liftPos, hP]]
    congr 1
    refine if_congr ?_ rfl rfl
    rw [e1, e2, liftPos_injective.eq_iff, liftPos_injective.eq_iff, liftPos_injective.eq_iff,
      liftPos_injective.eq_iff]

/-- A new position does not cross anything in the lifted word. -/
theorem crossingAux_map_liftLetter_of_le (w : List (Fin (n - 1) × Bool))
    (P : Perm (Fin (n + 2))) (hP : ∀ x, (P (liftPos x)).val < n) {a : Fin (n + 2)}
    (ha : n ≤ a.val) (b : Fin (n + 2)) : crossingAux (w.map liftLetter) P a b = 0 := by
  induction w generalizing P with
  | nil => rfl
  | cons l w ih =>
    have e1 := hP ⟨l.1.val, by omega⟩
    have e2 := hP ⟨l.1.val + 1, by omega⟩
    rw [List.map_cons, crossingAux,
      ih (P * Braid.BraidGroup.adjSwap (n + 2) (liftLetter l).1) fun x => by
        rw [Perm.mul_apply, adjSwap_liftLetter_liftPos]
        exact hP _, add_zero, if_neg]
    rintro (⟨h, -⟩ | ⟨h, -⟩)
    · have h3 := congrArg Fin.val h
      have e1' : (P ⟨(liftLetter l).1.val, by
        have := l.1.isLt; simp only [liftLetter]; omega⟩).val < n := e1
      omega
    · have h3 := congrArg Fin.val h
      have e2' : (P ⟨(liftLetter l).1.val + 1, by
        have := l.1.isLt; simp only [liftLetter]; omega⟩).val < n := e2
      omega

/-- The permutation that exchanges the two new positions fixes the old ones. -/
theorem one_mul_adjSwap_new_liftPos (x : Fin n) :
    (1 * Braid.BraidGroup.adjSwap (n + 2) (⟨n, by omega⟩ : Fin (n + 2 - 1))) (liftPos x) =
      liftPos ((1 : Perm (Fin n)) x) := by
  rw [one_mul, adjSwap_new,
    Equiv.swap_apply_of_ne_of_ne (liftPos_ne_newPos₀ x) (liftPos_ne_newPos₁ x)]
  rfl

/-- The crossing numbers of the word with a new crossing, between old positions, are those of
the word. -/
theorem crossing_addKink_liftPos (w : List (Fin (n - 1) × Bool)) (b : Bool) (x y : Fin n) :
    crossing (addKink w b) (liftPos x) (liftPos y) = crossing w x y := by
  rw [crossing, addKink, crossingAux,
    crossingAux_map_liftLetter w _ 1 one_mul_adjSwap_new_liftPos, if_neg, zero_add]
  · rfl
  · rintro (⟨h, -⟩ | ⟨h, -⟩)
    · exact liftPos_ne_newPos₀ x h
    · exact liftPos_ne_newPos₁ x h

/-- A new position and an old position do not cross in the word with a new crossing. -/
theorem crossing_addKink_of_le_liftPos (w : List (Fin (n - 1) × Bool)) (b : Bool)
    {a : Fin (n + 2)} (ha : n ≤ a.val) (y : Fin n) :
    crossing (addKink w b) a (liftPos y) = 0 := by
  rw [crossing, addKink, crossingAux,
    crossingAux_map_liftLetter_of_le w _ (fun x => by
      rw [one_mul_adjSwap_new_liftPos]
      exact ((1 : Perm (Fin n)) x).isLt) ha, add_zero, if_neg]
  rintro (⟨-, h⟩ | ⟨-, h⟩)
  · exact liftPos_ne_newPos₁ y h
  · exact liftPos_ne_newPos₀ y h

/-- The two new positions cross once, with the sign of the new letter. -/
theorem crossing_addKink_new (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    crossing (addKink w b) (newPos₀ n) (newPos₁ n) = if b then 1 else -1 := by
  rw [crossing, addKink, crossingAux,
    crossingAux_map_liftLetter_of_le w _ (fun x => by
      rw [one_mul_adjSwap_new_liftPos]
      exact ((1 : Perm (Fin n)) x).isLt) (by simp [newPos₀]), add_zero, if_pos]
  exact Or.inl ⟨rfl, rfl⟩

/-! ### Components -/

/-- The component of the closure of the word with a new crossing that contains a component of
the closure of the word. -/
def liftComponent (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    Component w → Component (addKink w b) :=
  Quotient.map (sa := Perm.SameCycle.setoid (Braid.strandPerm w))
    (sb := Perm.SameCycle.setoid (Braid.strandPerm (addKink w b))) liftPos
    fun x y h => (sameCycle_addKink_liftPos_iff w b x y).2 h

theorem liftComponent_mk (w : List (Fin (n - 1) × Bool)) (b : Bool) (x : Fin n) :
    liftComponent w b (Component.mk w x) = Component.mk (addKink w b) (liftPos x) :=
  rfl

theorem liftComponent_injective (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    Function.Injective (liftComponent w b) := by
  intro c d h
  obtain ⟨x, rfl⟩ := Component.mk_surjective w c
  obtain ⟨y, rfl⟩ := Component.mk_surjective w d
  rw [liftComponent_mk, liftComponent_mk, Component.mk_eq_mk_iff,
    sameCycle_addKink_liftPos_iff] at h
  exact (Component.mk_eq_mk_iff w x y).2 h

/-- The two new positions lie on one component, the new component. -/
theorem mk_addKink_newPos₁ (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    Component.mk (addKink w b) (newPos₁ n) = Component.mk (addKink w b) (newPos₀ n) :=
  ((Component.mk_eq_mk_iff _ _ _).2 (sameCycle_addKink_new w b)).symm

/-- The new component is not a component of the word. -/
theorem liftComponent_ne_mk_newPos₀ (w : List (Fin (n - 1) × Bool)) (b : Bool)
    (c : Component w) : liftComponent w b c ≠ Component.mk (addKink w b) (newPos₀ n) := by
  obtain ⟨x, rfl⟩ := Component.mk_surjective w c
  rw [liftComponent_mk, Ne, Component.mk_eq_mk_iff]
  exact not_sameCycle_addKink_liftPos w b x (by simp [newPos₀])

/-- The components of the closure of the word with a new crossing: those of the closure of the
word, and the new one. -/
noncomputable def componentEquiv (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    Component w ⊕ Unit ≃ Component (addKink w b) :=
  Equiv.ofBijective
    (Sum.elim (liftComponent w b) fun _ => Component.mk (addKink w b) (newPos₀ n)) <| by
    constructor
    · rintro (c | _) (d | _) h
      · exact congrArg Sum.inl (liftComponent_injective w b h)
      · exact absurd h (liftComponent_ne_mk_newPos₀ w b c)
      · exact absurd h.symm (liftComponent_ne_mk_newPos₀ w b d)
      · rfl
    · intro c
      obtain ⟨y, rfl⟩ := Component.mk_surjective _ c
      rcases eq_liftPos_or y with ⟨x, rfl⟩ | rfl | rfl
      · exact ⟨Sum.inl (Component.mk w x), rfl⟩
      · exact ⟨Sum.inr (), rfl⟩
      · exact ⟨Sum.inr (), (mk_addKink_newPos₁ w b).symm⟩

theorem componentEquiv_inl (w : List (Fin (n - 1) × Bool)) (b : Bool) (c : Component w) :
    componentEquiv w b (Sum.inl c) = liftComponent w b c :=
  rfl

theorem componentEquiv_inr (w : List (Fin (n - 1) × Bool)) (b : Bool) (u : Unit) :
    componentEquiv w b (Sum.inr u) = Component.mk (addKink w b) (newPos₀ n) :=
  rfl

/-! ### The linking matrix -/

/-- A sum over `n + 2` positions: the old positions and the two new ones. -/
theorem sum_fin_add_two {A : Type*} [AddCommMonoid A] (F : Fin (n + 2) → A) :
    ∑ y, F y = ∑ x : Fin n, F (liftPos x) + F (newPos₀ n) + F (newPos₁ n) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  rfl

/-- A sum over the positions of a component of the word. -/
theorem sum_ite_mk_eq_liftComponent {A : Type*} [AddCommMonoid A]
    (w : List (Fin (n - 1) × Bool)) (b : Bool) (c : Component w) (F : Fin (n + 2) → A) :
    (∑ y, if Component.mk (addKink w b) y = liftComponent w b c then F y else 0) =
      ∑ x : Fin n, if Component.mk w x = c then F (liftPos x) else 0 := by
  rw [sum_fin_add_two, mk_addKink_newPos₁,
    if_neg fun h => liftComponent_ne_mk_newPos₀ w b c h.symm,
    if_neg fun h => liftComponent_ne_mk_newPos₀ w b c h.symm, add_zero, add_zero]
  refine Finset.sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  rw [← liftComponent_mk, (liftComponent_injective w b).eq_iff]

/-- A sum over the positions of the new component. -/
theorem sum_ite_mk_eq_mk_newPos₀ {A : Type*} [AddCommMonoid A]
    (w : List (Fin (n - 1) × Bool)) (b : Bool) (F : Fin (n + 2) → A) :
    (∑ y, if Component.mk (addKink w b) y = Component.mk (addKink w b) (newPos₀ n) then F y
      else 0) = F (newPos₀ n) + F (newPos₁ n) := by
  rw [sum_fin_add_two, mk_addKink_newPos₁, if_pos rfl, if_pos rfl,
    Finset.sum_eq_zero fun x _ => if_neg ?_, zero_add]
  rw [← liftComponent_mk]
  exact liftComponent_ne_mk_newPos₀ w b _

/-- Twice an entry of the linking matrix as an iterated sum over the positions of the two
components. -/
theorem two_mul_linkingMatrix_eq_sum_sum (w : List (Fin (n - 1) × Bool)) (c d : Component w) :
    2 * linkingMatrix w c d =
      ∑ a, if Component.mk w a = c then
        ∑ b, (if Component.mk w b = d then crossing w a b else 0) else 0 := by
  rw [two_mul_linkingMatrix]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : Component.mk w a = c
  · rw [if_pos h]
    exact Finset.sum_congr rfl fun b _ => if_congr (and_iff_right h) rfl rfl
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun b _ => if_neg fun h' => h h'.1

/-- **The linking matrix of the word with a new crossing**: the linking matrix of the word,
and one more row and column that are zero except for the diagonal entry, the sign of the new
crossing. -/
theorem linkingMatrix_addKink (w : List (Fin (n - 1) × Bool)) (b : Bool)
    (x y : Component w ⊕ Unit) :
    linkingMatrix (addKink w b) (componentEquiv w b x) (componentEquiv w b y) =
      Matrix.fromBlocks (linkingMatrix w) 0 0
        (Matrix.of fun _ _ : Unit => if b then (1 : ℤ) else -1) x y := by
  have h2 : (2 : ℤ) ≠ 0 := two_ne_zero
  refine mul_left_cancel₀ h2 ?_
  rw [two_mul_linkingMatrix_eq_sum_sum]
  rcases x with c | u <;> rcases y with d | v
  · rw [componentEquiv_inl, componentEquiv_inl, sum_ite_mk_eq_liftComponent,
      Matrix.fromBlocks_apply₁₁, two_mul_linkingMatrix_eq_sum_sum]
    refine Finset.sum_congr rfl fun a _ => if_congr Iff.rfl ?_ rfl
    rw [sum_ite_mk_eq_liftComponent]
    exact Finset.sum_congr rfl fun a' _ => by rw [crossing_addKink_liftPos]
  · rw [componentEquiv_inl, componentEquiv_inr, sum_ite_mk_eq_liftComponent,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [sum_ite_mk_eq_mk_newPos₀, crossing_comm, crossing_addKink_of_le_liftPos w b
      (by simp [newPos₀]), crossing_comm, crossing_addKink_of_le_liftPos w b
      (by simp [newPos₁]), add_zero, ite_self]
  · rw [componentEquiv_inr, componentEquiv_inl, sum_ite_mk_eq_mk_newPos₀,
      sum_ite_mk_eq_liftComponent, sum_ite_mk_eq_liftComponent,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, mul_zero,
      Finset.sum_eq_zero fun a _ => by
        rw [crossing_addKink_of_le_liftPos w b (by simp [newPos₀]), ite_self],
      Finset.sum_eq_zero fun a _ => by
        rw [crossing_addKink_of_le_liftPos w b (by simp [newPos₁]), ite_self], add_zero]
  · rw [componentEquiv_inr, sum_ite_mk_eq_mk_newPos₀,
      sum_ite_mk_eq_mk_newPos₀, sum_ite_mk_eq_mk_newPos₀, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, crossing_self, crossing_self, crossing_comm _ (newPos₁ n),
      crossing_addKink_new]
    ring

/-! ### The inertia of the linking matrix -/

end ReshetikhinTuraev

namespace Matrix

variable {m l : Type*} [Fintype m] [DecidableEq m] [Fintype l] [DecidableEq l]

/-- The number of positive eigenvalues of a block diagonal real matrix is the sum of those of
the blocks. -/
theorem posInertia_fromBlocks_zero (A : Matrix m m ℝ) (D : Matrix l l ℝ) :
    (fromBlocks A 0 0 D).posInertia = A.posInertia + D.posInertia := by
  unfold posInertia
  rw [charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
    (mul_ne_zero (charpoly_monic A).ne_zero (charpoly_monic D).ne_zero), Multiset.filter_add,
    Multiset.card_add]

/-- The number of negative eigenvalues of a block diagonal real matrix is the sum of those of
the blocks. -/
theorem negInertia_fromBlocks_zero (A : Matrix m m ℝ) (D : Matrix l l ℝ) :
    (fromBlocks A 0 0 D).negInertia = A.negInertia + D.negInertia := by
  unfold negInertia
  rw [charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
    (mul_ne_zero (charpoly_monic A).ne_zero (charpoly_monic D).ne_zero), Multiset.filter_add,
    Multiset.card_add]

end Matrix

namespace ReshetikhinTuraev

variable {n : ℕ}

/-- The real matrix of the linking matrix of the word with a new crossing, up to the naming of
the components. -/
theorem map_linkingMatrix_addKink (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    ((linkingMatrix (addKink w b)).map (Int.cast : ℤ → ℝ)).submatrix (componentEquiv w b)
        (componentEquiv w b) =
      Matrix.fromBlocks ((linkingMatrix w).map (Int.cast : ℤ → ℝ)) 0 0
        (Matrix.diagonal fun _ : Unit => if b then (1 : ℝ) else -1) := by
  ext x y
  rw [Matrix.submatrix_apply, Matrix.map_apply, linkingMatrix_addKink]
  rcases x with c | u <;> rcases y with d | v
  · rfl
  · simp
  · simp
  · cases b <;> simp

/-- **The first Kirby move on a braid word and the positive eigenvalues**: a new crossing on
two new strands adds one positive eigenvalue to the linking matrix if it is positive, and none
if it is negative. -/
theorem posInertia_linkingMatrix_addKink (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    ((linkingMatrix (addKink w b)).map (Int.cast : ℤ → ℝ)).posInertia =
      ((linkingMatrix w).map (Int.cast : ℤ → ℝ)).posInertia + if b then 1 else 0 := by
  rw [← Matrix.posInertia_submatrix_equiv (componentEquiv w b), map_linkingMatrix_addKink,
    Matrix.posInertia_fromBlocks_zero, Matrix.posInertia_diagonal, Fintype.card_subtype]
  cases b <;> simp

/-- **The first Kirby move on a braid word and the negative eigenvalues**: a new crossing on
two new strands adds one negative eigenvalue to the linking matrix if it is negative, and none
if it is positive. -/
theorem negInertia_linkingMatrix_addKink (w : List (Fin (n - 1) × Bool)) (b : Bool) :
    ((linkingMatrix (addKink w b)).map (Int.cast : ℤ → ℝ)).negInertia =
      ((linkingMatrix w).map (Int.cast : ℤ → ℝ)).negInertia + if b then 0 else 1 := by
  rw [← Matrix.negInertia_submatrix_equiv (componentEquiv w b), map_linkingMatrix_addKink,
    Matrix.negInertia_fromBlocks_zero, Matrix.negInertia_diagonal, Fintype.card_subtype]
  cases b <;> simp

end ReshetikhinTuraev
