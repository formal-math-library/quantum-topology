import Canon.Other.Proofs.Lemmas.KnotPolynomial.CutDiagram.Cable

/-!
# The tour of a cut knot diagram

Following the edges of a cut knot diagram and going straight through its crossings from the second
end leads through every crossing twice to the first end. The slots at which this tour enters a
crossing are the opposites of those at which it leaves.
-/

noncomputable section

namespace Canon.CutDiagram

variable (K : CutDiagram)

/-- Going straight through a crossing; the ends stay put. -/
def straight : (Fin K.numCrossings × Fin 4) ⊕ Fin 2 → (Fin K.numCrossings × Fin 4) ⊕ Fin 2 :=
  Sum.map (fun y => (y.1, y.2 + 2)) id

theorem straight_straight (x) : K.straight (K.straight x) = x := by
  rcases x with ⟨c, s⟩ | e
  · have h : s + 2 + 2 = s := by clear * -; revert s; decide
    simp [straight, h]
  · rfl

/-- The `t`-th point at which the tour enters. -/
def tour (t : ℕ) : (Fin K.numCrossings × Fin 4) ⊕ Fin 2 :=
  (fun x => K.edge (K.straight x))^[t] (K.edge (.inr 1))

theorem tour_succ (t : ℕ) : K.tour (t + 1) = K.edge (K.straight (K.tour t)) :=
  Function.iterate_succ_apply' _ _ _

theorem step_injective : Function.Injective fun x => K.edge (K.straight x) :=
  K.edge.injective.comp (Function.Involutive.injective K.straight_straight)

theorem exists_isRight_tour : ∃ t, (K.tour t).isRight := by
  obtain ⟨m, hm, hp⟩ := Function.Injective.mem_periodicPts K.step_injective (.inr (1 : Fin 2))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hm)
  refine ⟨k, ?_⟩
  have : K.tour k = .inr 1 := by
    rw [← hp, Function.iterate_succ_apply]
    rfl
  simp [this]

/-- The number of times that the tour enters a crossing. -/
def tourLength : ℕ := Nat.find K.exists_isRight_tour

theorem tour_eq_inl {t : ℕ} (ht : t < K.tourLength) : ∃ x, K.tour t = .inl x := by
  have := Nat.find_min K.exists_isRight_tour ht
  rcases h : K.tour t with x | x
  · exact ⟨x, rfl⟩
  · simp [h] at this

theorem straight_ne (x : Fin K.numCrossings × Fin 4) : K.straight (.inl x) ≠ .inl x := by
  obtain ⟨c, s⟩ := x
  have h : s + 2 ≠ s := by clear * -; revert s; decide
  simp [straight, h]

theorem tour_ne_end {t : ℕ} (ht : t ≤ K.tourLength) : K.tour t ≠ .inr 1 := by
  intro h
  have key : ∀ i j, i + j + 1 = t → K.tour j = K.straight (K.tour i) := by
    intro i
    induction i with
    | zero =>
      intro j hj
      have h1 : K.edge (K.straight (K.tour j)) = .inr 1 := by
        rw [← K.tour_succ, ← h, ← hj]; congr 1; omega
      have h2 : K.straight (K.tour j) = K.tour 0 := (K.edge_edge _).symm.trans (congrArg K.edge h1)
      rw [← h2, K.straight_straight]
    | succ i ih =>
      intro j hj
      have h1 := ih (j + 1) (by omega)
      rw [K.tour_succ] at h1
      have h2 : K.straight (K.tour j) = K.tour (i + 1) :=
        (K.edge_edge _).symm.trans ((congrArg K.edge h1).trans (K.tour_succ i).symm)
      rw [← h2, K.straight_straight]
  rcases Nat.eq_zero_or_pos t with rfl | ht0
  · exact K.edge_ne _ h
  rcases Nat.even_or_odd t with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h1 := key (k - 1) k (by omega)
    rw [show k = k - 1 + 1 by omega, K.tour_succ, Nat.add_sub_cancel] at h1
    exact K.edge_ne _ h1
  · have h1 := key k k (by omega)
    obtain ⟨x, hx⟩ := K.tour_eq_inl (show k < K.tourLength by omega)
    rw [hx] at h1
    exact K.straight_ne x h1.symm

theorem tour_tourLength : K.tour K.tourLength = .inr 0 := by
  have h := Nat.find_spec K.exists_isRight_tour
  have h1 := K.tour_ne_end le_rfl
  rcases hx : K.tour K.tourLength with x | e
  · change (K.tour K.tourLength).isRight at h
    simp [hx] at h
  · rw [hx] at h1
    match e with
    | 0 => rfl
    | 1 => simp at h1

theorem tour_ne_straight {i : ℕ} (hi : i < K.tourLength) {j : ℕ} (hj : j ≤ K.tourLength) :
    K.tour j ≠ K.straight (K.tour i) := by
  induction i generalizing j with
  | zero =>
    intro h
    rcases hj.lt_or_eq with hlt | rfl
    · refine K.tour_ne_end (t := j + 1) hlt ?_
      rw [K.tour_succ, h, K.straight_straight]
      exact K.edge_edge _
    · obtain ⟨x, hx⟩ := K.tour_eq_inl hi
      simp [K.tour_tourLength, hx, straight] at h
  | succ i ih =>
    intro h
    rcases hj.lt_or_eq with hlt | rfl
    · refine ih (by omega) (j := j + 1) hlt ?_
      rw [K.tour_succ, h, K.straight_straight, K.tour_succ, K.edge_edge]
    · obtain ⟨x, hx⟩ := K.tour_eq_inl hi
      simp [K.tour_tourLength, hx, straight] at h

theorem tour_injective {i j : ℕ} (hi : i ≤ K.tourLength) (hj : j ≤ K.tourLength)
    (h : K.tour i = K.tour j) : i = j := by
  wlog hij : i < j generalizing i j
  · rcases lt_trichotomy i j with hlt | rfl | hgt
    exacts [absurd hlt hij, rfl, (this hj hi h.symm hgt).symm]
  obtain ⟨d, rfl⟩ : ∃ d, j = i + (d + 1) := ⟨j - i - 1, by omega⟩
  have h1 : K.tour 0 = K.tour (d + 1) :=
    (K.step_injective.iterate i) (h.trans (Function.iterate_add_apply _ i (d + 1) _))
  refine absurd ?_ (K.tour_ne_end (t := d) (by omega))
  exact K.step_injective ((K.tour_succ d).symm.trans h1.symm)

/-- Whether the tour enters at a point. -/
def side (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) : Prop :=
  ∃ t ≤ K.tourLength, K.tour t = x

theorem tour_cases (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) :
    K.side x ∨ x = .inr 1 ∨ ∃ t < K.tourLength, x = K.straight (K.tour t) := by
  let A : (Fin K.numCrossings × Fin 4) ⊕ Fin 2 → Prop := fun x =>
    K.side x ∨ x = .inr 1 ∨ ∃ t < K.tourLength, x = K.straight (K.tour t)
  have hA0 : A (.inr 0) := .inl ⟨_, le_rfl, K.tour_tourLength⟩
  have he : ∀ x, A x → A (K.edge x) := by
    rintro x (⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩)
    · match t with
      | 0 => exact .inr (.inl (K.edge_edge _))
      | t + 1 => exact .inr (.inr ⟨t, by omega, by rw [K.tour_succ, K.edge_edge]⟩)
    · exact .inl ⟨0, Nat.zero_le _, rfl⟩
    · exact .inl ⟨t + 1, ht, K.tour_succ t⟩
  have hs : ∀ x, A x → A (K.straight x) := by
    rintro x (⟨t, ht, rfl⟩ | rfl | ⟨t, ht, rfl⟩)
    · rcases ht.lt_or_eq with hlt | rfl
      · exact .inr (.inr ⟨t, hlt, rfl⟩)
      · exact .inl ⟨_, le_rfl, by rw [K.tour_tourLength]; rfl⟩
    · exact .inr (.inl rfl)
    · exact .inl ⟨t, ht.le, (K.straight_straight _).symm⟩
  have hle : ∀ a b, generatedSetoid K.edge K.straight a b → (A a ↔ A b) := by
    intro a b hab
    induction hab with
    | rel a b r =>
      rcases r with rfl | rfl
      · exact ⟨he a, fun hb => K.edge_edge a ▸ he _ hb⟩
      · exact ⟨hs a, fun hb => K.straight_straight a ▸ hs _ hb⟩
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  rcases K.connected x with h | h
  exacts [(hle _ _ h).1 hA0, (hle _ _ h).1 (.inr (.inl rfl))]

theorem side_inr_zero : K.side (.inr 0) := ⟨_, le_rfl, K.tour_tourLength⟩

theorem not_side_inr_one : ¬K.side (.inr 1) := fun ⟨_, ht, h⟩ => K.tour_ne_end ht h

theorem not_side_straight {t : ℕ} (ht : t < K.tourLength) : ¬K.side (K.straight (K.tour t)) :=
  fun ⟨_, hj, h⟩ => K.tour_ne_straight ht hj h

theorem side_edge (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) :
    K.side (K.edge x) ↔ ¬K.side x := by
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨t, ht, h⟩
    match t with
    | 0 => rw [← K.edge.injective h]; exact K.not_side_inr_one
    | t + 1 =>
      rw [K.tour_succ] at h
      rw [← K.edge.injective h]
      exact K.not_side_straight ht
  · rcases K.tour_cases x with h | rfl | ⟨t, ht, rfl⟩
    · exact absurd h hx
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · exact ⟨t + 1, ht, K.tour_succ t⟩

theorem side_straight (x : Fin K.numCrossings × Fin 4) :
    K.side (.inl (x.1, x.2 + 2)) ↔ ¬K.side (.inl x) := by
  change K.side (K.straight (.inl x)) ↔ _
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨t, ht, h⟩
    rcases ht.lt_or_eq with hlt | rfl
    · have h2 : K.straight (K.tour t) = .inl x := by rw [h, K.straight_straight]
      rw [← h2]
      exact K.not_side_straight hlt
    · simp [K.tour_tourLength, straight] at h
  · rcases K.tour_cases (.inl x) with h | h | ⟨t, ht, h⟩
    · exact absurd h hx
    · simp at h
    · exact ⟨t, ht.le, by rw [h, K.straight_straight]⟩

end Canon.CutDiagram
