import Canon.Other.Proofs.Lemmas.HigherCategory.Nerve.OrderTotal

/-!
# Posets of tuples built one rank after another

Let a set `P` of tuples in a join semilattice have a rank on its bounded index set. If tuples of
`P` can be spliced at a rank, when the first is below the other under that rank, and joined at a
rank, when they agree under it, then the nerve of `P` is weakly contractible: the forgetful maps
between the initial parts of its tuples have slices which are joined to a point by three natural
transformations.

## Main results

* `Canon.isWeakEquivalence_terminalFrom_nerve_of_splice_of_sup`
-/

open CategoryTheory Limits

namespace Canon

/-- A non-empty set of tuples closed under splicing and joining at each rank has a weakly
contractible nerve. -/
theorem isWeakEquivalence_terminalFrom_nerve_of_splice_of_sup {J B : Type} [SemilatticeSup B]
    (rank : J → ℕ) {N : ℕ} (hN : ∀ j, rank j < N) {P : Set (J → B)} (hP : P.Nonempty)
    (hsplice : ∀ t, ∀ x ∈ P, ∀ y ∈ P, (∀ j, rank j < t → x j ≤ y j) →
      ∃ z ∈ P, (∀ j, rank j < t → z j = x j) ∧ ∀ j, t ≤ rank j → z j = y j)
    (hsup : ∀ t, ∀ x ∈ P, ∀ y ∈ P, (∀ j, rank j < t → x j = y j) →
      ∃ z ∈ P, (∀ j, rank j < t → z j = x j) ∧ ∀ j, rank j = t → z j = x j ⊔ y j) :
    IsWeakEquivalence (terminal.from (nerve P)) := by
  obtain ⟨c, hc⟩ := hP
  let cut : ℕ → (J → B) → J → B := fun t x j ↦ if rank j < t then x j else c j
  suffices h : ∀ t, IsWeakEquivalence (terminal.from (nerve (cut t '' P))) by
    have he : cut N '' P = P := by simp [cut, hN]
    exact he ▸ h N
  intro t
  induction t with
  | zero =>
    refine isWeakEquivalence_terminalFrom_nerve_of_eqvGen ⟨cut 0 c, c, hc, rfl⟩
      (.rel _ _ (hasNatTrans_of_le ?_))
    rintro ⟨_, p, _, rfl⟩
    exact le_of_eq (Subtype.ext rfl)
  | succ t ih =>
    have cut_cut : ∀ p, cut t (cut (t + 1) p) = cut t p := fun p ↦ funext fun j ↦ by
      by_cases h : rank j < t <;> simp [cut, h]
      exact fun h' ↦ absurd h' (not_lt.2 h.le)
    let f : cut (t + 1) '' P →o cut t '' P :=
      { toFun := fun x ↦ ⟨cut t x.1, by
          obtain ⟨p, hp, hx⟩ := x.2
          exact ⟨p, hp, by rw [← hx, cut_cut]⟩⟩
        monotone' := fun x x' h j ↦ by
          by_cases hj : rank j < t
          · simpa [cut, hj] using h j
          · simp [cut, hj] }
    have f_apply : ∀ x j, (f x).1 j = cut t x.1 j := fun _ _ ↦ rfl
    refine isWeakEquivalence_terminalFrom_nerve_of_monotone f (fun y ↦ ?_) ih
    obtain ⟨q, hq, hy⟩ := y.2
    -- the pullback of a tuple over `y`, and its join with the tuple of `q`
    let T := {x // y ≤ f x}
    have hq' : ∀ j, rank j < t → q j = y.1 j := fun j hj ↦ by simp [← hy, cut, hj]
    have spliced : ∀ x : T, ∃ p ∈ P, (∀ j, rank j < t → p j = q j) ∧
        ∀ j, rank j = t → p j = x.1.1 j := fun x ↦ by
      obtain ⟨p, hp, hx⟩ := x.1.2
      have hxp : ∀ j, rank j ≤ t → x.1.1 j = p j := fun j hj ↦ by
        simp [← hx, cut, Nat.lt_succ_of_le hj]
      obtain ⟨z, hz, hz₁, hz₂⟩ := hsplice t q hq p hp fun j hj ↦ by
        rw [hq' j hj, ← hxp j hj.le]
        simpa [f_apply, cut, hj] using x.2 j
      exact ⟨z, hz, hz₁, fun j hj ↦ (hz₂ j hj.ge).trans (hxp j hj.le).symm⟩
    let mkT : ∀ v, v ∈ cut (t + 1) '' P → (∀ j, rank j < t → v j = y.1 j) → T := fun v hv h ↦
      ⟨⟨v, hv⟩, fun j ↦ by
        rw [f_apply]
        by_cases hj : rank j < t
        · simp [cut, hj, h j hj]
        · simp [cut, hj, ← hy]⟩
    let pulled : T →o T :=
      { toFun := fun x ↦ mkT (fun j ↦ if rank j < t then y.1 j else x.1.1 j) (by
            obtain ⟨p, hp, h₁, h₂⟩ := spliced x
            obtain ⟨r, -, hx⟩ := x.1.2
            refine ⟨p, hp, funext fun j ↦ ?_⟩
            rcases lt_trichotomy (rank j) t with hj | hj | hj
            · simp [cut, hj, Nat.lt_succ_of_lt hj, h₁ j hj, hq' j hj]
            · simp [cut, hj, h₂ j hj]
            · simp [← hx, cut, not_lt.2 hj.le, not_lt.2 (Nat.succ_le_of_lt hj)])
          fun j hj ↦ if_pos hj
        monotone' := fun x x' h j ↦ by
          by_cases hj : rank j < t
          · simp [mkT, hj]
          · simpa [mkT, hj] using h j }
    let joined : T →o T :=
      { toFun := fun x ↦ mkT
          (fun j ↦ if rank j < t then y.1 j else if rank j = t then x.1.1 j ⊔ q j else c j) (by
            obtain ⟨p, hp, h₁, h₂⟩ := spliced x
            obtain ⟨w, hw, hw₁, hw₂⟩ := hsup t p hp q hq h₁
            refine ⟨w, hw, funext fun j ↦ ?_⟩
            rcases lt_trichotomy (rank j) t with hj | hj | hj
            · simp [cut, hj, Nat.lt_succ_of_lt hj, hw₁ j hj, h₁ j hj, hq' j hj]
            · simp [cut, hj, hw₂ j hj, h₂ j hj]
            · simp [cut, hj.ne', not_lt.2 hj.le, not_lt.2 (Nat.succ_le_of_lt hj)])
          fun j hj ↦ if_pos hj
        monotone' := fun x x' h j ↦ by
          by_cases hj : rank j < t
          · simp [mkT, hj]
          · by_cases hj' : rank j = t
            · simpa [mkT, hj, hj'] using sup_le_sup_right (h j) (q j)
            · simp [mkT, hj, hj'] }
    have pulled_apply : ∀ x j, (pulled x).1.1 j = if rank j < t then y.1 j else x.1.1 j :=
      fun _ _ ↦ rfl
    have joined_apply : ∀ x j, (joined x).1.1 j =
        if rank j < t then y.1 j else if rank j = t then x.1.1 j ⊔ q j else c j := fun _ _ ↦ rfl
    let start : T := mkT (cut (t + 1) q) ⟨q, hq, rfl⟩ fun j hj ↦ by
      simp [cut, Nat.lt_succ_of_lt hj, hq' j hj]
    refine isWeakEquivalence_terminalFrom_nerve_of_eqvGen start ?_
    refine .trans _ pulled.monotone.functor _ (.symm _ _ (.rel _ _ (hasNatTrans_of_le ?_))) ?_
    · intro x j
      show (pulled x).1.1 j ≤ x.1.1 j
      rw [pulled_apply]
      by_cases hj : rank j < t
      · simpa [f_apply, cut, hj] using x.2 j
      · simp [hj]
    refine .trans _ joined.monotone.functor _ (.rel _ _ (hasNatTrans_of_le ?_))
      (.symm _ _ (.rel _ _ (hasNatTrans_of_le ?_)))
    · intro x j
      obtain ⟨r, -, hx⟩ := x.1.2
      show (pulled x).1.1 j ≤ (joined x).1.1 j
      rw [pulled_apply, joined_apply]
      rcases lt_trichotomy (rank j) t with hj | hj | hj
      · simp [hj]
      · simp [hj]
      · simp [cut, ← hx, hj.ne', not_lt.2 hj.le, not_le.2 hj]
    · intro x j
      show cut (t + 1) q j ≤ (joined x).1.1 j
      rw [joined_apply]
      rcases lt_trichotomy (rank j) t with hj | hj | hj
      · simp [cut, hj, hj.le, hq' j hj]
      · simp [cut, hj]
      · simp [cut, hj.ne', not_lt.2 hj.le, not_le.2 hj]

end Canon
