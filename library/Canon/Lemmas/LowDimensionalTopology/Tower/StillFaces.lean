/-
Faces that stand still, and maps by walks that go both ways.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkShortcuts

/-!
# Standing faces and reversible walks

The lemmas on split maps ask for a face at every vertex taken three times.  Adding these faces to a
marked face relation changes neither the moves, nor the slides, nor the moves off the surface.  A
map by walks is also changed to one whose walk on an edge backwards is the walk reversed.

## Main definitions

* `LowDimensionalTopology.Tower.stillFaces`: the faces with every vertex taken three times added.

## Main results

* `LowDimensionalTopology.Tower.movesWithin_stillFaces_iff`: the moves are the same.
* `LowDimensionalTopology.Tower.IsMarking.fill_stillFaces`: so is a bound on fillings of slide walks.
* `LowDimensionalTopology.Tower.IsWalkMap.exists_reverse`: reversible walks.
-/

namespace LowDimensionalTopology.Tower

variable {U V : Type*} {F : V → V → V → Prop} {X : V → V → Prop}

/-- The faces and every vertex taken three times. -/
def stillFaces (F : V → V → V → Prop) (a b c : V) : Prop :=
  F a b c ∨ a = b ∧ b = c

/-- Every vertex taken three times is a face. -/
theorem stillFaces_self (F : V → V → V → Prop) (a : V) : stillFaces F a a a :=
  Or.inr ⟨rfl, rfl⟩

/-- Standing faces keep a marking. -/
theorem IsMarking.stillFaces (hX : IsMarking F X) : IsMarking (stillFaces F) X where
  swap := by
    rintro a b c (h | ⟨rfl, rfl⟩)
    exacts [Or.inl (hX.swap h), stillFaces_self F _]
  rot := by
    rintro a b c (h | ⟨rfl, rfl⟩)
    exacts [Or.inl (hX.rot h), stillFaces_self F _]
  dup := by
    rintro a b c (h | ⟨rfl, rfl⟩)
    exacts [Or.inl (hX.dup h), stillFaces_self F _]
  symm := hX.symm
  irrefl := hX.irrefl
  even := by
    rintro a b c (h | ⟨rfl, rfl⟩)
    · exact hX.even h
    · simp [hX.irrefl a]

/-- Standing faces make no new move. -/
theorem pathMove_stillFaces_iff {w w' : List V} :
    PathMove (stillFaces F) w w' ↔ PathMove F w w' := by
  constructor
  · rintro (⟨u, v, a, b, c, h | ⟨rfl, rfl⟩⟩ | ⟨u, v, a⟩)
    · exact .face u v a b c h
    · exact .repeated u (a :: v) a
    · exact .repeated u v a
  · rintro (⟨u, v, a, b, c, h⟩ | ⟨u, v, a⟩)
    exacts [.face u v a b c (Or.inl h), .repeated u v a]

/-- **The moves are the same.** -/
theorem movesWithin_stillFaces_iff {n : ℕ} {w w' : List V} :
    MovesWithin (stillFaces F) n w w' ↔ MovesWithin F n w w' := by
  constructor <;> intro h <;> induction h with
  | refl => exact .refl _ _
  | head h _ ih => exact .head (by simpa [pathMove_stillFaces_iff] using h) ih

/-- Nor any off the surface. -/
theorem movesWithin_offFaces_stillFaces_iff (hX : IsMarking F X) {n : ℕ} {w w' : List V} :
    MovesWithin (offFaces (stillFaces F) X) n w w' ↔ MovesWithin (offFaces F X) n w w' := by
  have e : offFaces (stillFaces F) X = stillFaces (offFaces F X) := by
    ext a b c
    constructor
    · rintro ⟨h | h, h'⟩
      exacts [Or.inl ⟨h, h'⟩, Or.inr h]
    · rintro (⟨h, h'⟩ | ⟨rfl, rfl⟩)
      exacts [⟨Or.inl h, h'⟩, ⟨stillFaces_self F _, hX.irrefl _, hX.irrefl _⟩]
  rw [e, movesWithin_stillFaces_iff]

/-- Standing faces make no new slide. -/
theorem isSlide_stillFaces_iff (hX : IsMarking F X) {p q : V × V} :
    IsSlide (stillFaces F) X p q ↔ IsSlide F X p q := by
  refine ⟨fun ⟨h₁, h₂, h⟩ => ⟨h₁, h₂, h.imp ?_ ?_⟩,
    fun ⟨h₁, h₂, h⟩ => ⟨h₁, h₂, h.imp (And.imp_right Or.inl) (And.imp_right Or.inl)⟩⟩
  · rintro ⟨e, h | ⟨e', -⟩⟩
    exacts [⟨e, h⟩, absurd (e' ▸ h₁) (hX.irrefl _)]
  · rintro ⟨e, h | ⟨e', e''⟩⟩
    exacts [⟨e, h⟩, absurd ((e'.trans e'') ▸ h₁) (hX.irrefl _)]

/-- Nor any new walk in the surface. -/
theorem slideWalk_stillFaces_iff (hX : IsMarking F X) {p q : V × V} {k : ℕ} {L R : List V} :
    SlideWalk (stillFaces F) X p q k L R ↔ SlideWalk F X p q k L R := by
  constructor <;> intro h <;> induction h with
  | single a b h => exact .single a b h
  | cons h _ ih => exact .cons (by simpa [isSlide_stillFaces_iff hX] using h) ih

/-- **A bound on fillings of slide walks stays.** -/
theorem IsMarking.fill_stillFaces (hX : IsMarking F X) {Φ : ℕ → ℕ}
    (hfill : ∀ {p q : V × V} {k k' : ℕ} {L R L' R' : List V}, SlideWalk F X p q k L R →
      SlideWalk F X p q k' L' R' → (∃ i, MovesWithin F i R R') →
      MovesWithin (offFaces F X) (Φ (k + k')) L L')
    {p q : V × V} {k k' : ℕ} {L R L' R' : List V}
    (h : SlideWalk (LowDimensionalTopology.Tower.stillFaces F) X p q k L R)
    (h' : SlideWalk (LowDimensionalTopology.Tower.stillFaces F) X p q k' L' R')
    (hi : ∃ i, MovesWithin (LowDimensionalTopology.Tower.stillFaces F) i R R') :
    MovesWithin (offFaces (LowDimensionalTopology.Tower.stillFaces F) X) (Φ (k + k')) L L' :=
  (movesWithin_offFaces_stillFaces_iff hX).2 <| hfill ((slideWalk_stillFaces_iff hX).1 h)
    ((slideWalk_stillFaces_iff hX).1 h') (hi.imp fun _ => movesWithin_stillFaces_iff.1)

variable {G : U → U → U → Prop} {L A : ℕ} {f : U → V} {π : U → U → List V}

/-- A map by walks is one to the faces with standing ones. -/
theorem IsWalkMap.stillFaces (h : IsWalkMap G F L A f π) :
    IsWalkMap G (stillFaces F) L A f π :=
  ⟨h.self, h.ends, fun a b hab => ⟨(h.walk a b hab).1.imp fun _ _ e => Or.inl e,
    (h.walk a b hab).2⟩, fun a b c e => movesWithin_stillFaces_iff.2 (h.face a b c e)⟩

/-- A step backwards reversed is the step, up to moves. -/
theorem IsWalkMap.moves_reverse (h : IsWalkMap G F L A f π) (hG : IsFaceRel G) (hF : IsFaceRel F)
    {a b : U} (hab : G a a b) :
    MovesWithin F (A + 2 * (L + 1) + 1) (π b a).reverse (π a b) := by
  obtain ⟨h₁, h₂⟩ := IsWalkMap.track_step hG hab
  have hba : G b b a := hG.dup h₂
  have hW : IsTrack F (L + 1) (π b a) (f b) (f a) :=
    ⟨(h.ends b a).1, (h.ends b a).2,
      (h.walk b a hba).1.imp fun _ _ e => IsWalkMap.track_step hF e, (h.walk b a hba).2⟩
  obtain ⟨r, hr⟩ := exists_eq_cons (h.ends a b).1
  obtain ⟨W₀, hW₀⟩ := exists_eq_cons hW.head
  have hface := h.face b a b h₂
  rw [hr, List.tail_cons, h.self] at hface
  have e₁ : MovesWithin F 1 (π b a).reverse ((π b a).reverse ++ [f b]) := by
    simpa [hW₀] using (MovesWithin.of_move (PathMove.repeated (F := F) W₀.reverse [] (f b))).symm
  have e₂ := hface.symm.append_left (π b a).reverse
  have e₃ := hW.moves_reverse_append.append_right r
  rw [List.append_assoc] at e₃
  rw [hr]
  exact ((e₁.trans e₂).trans e₃).mono (by omega)

/-- **Reversible walks.**  A map by walks may be taken to be the same backwards. -/
theorem IsWalkMap.exists_reverse [LinearOrder U] (h : IsWalkMap G F L A f π) (hG : IsFaceRel G)
    (hF : IsFaceRel F) :
    ∃ π' : U → U → List V, IsWalkMap G F L (4 * (A + 2 * (L + 1) + 1)) f π' ∧
      (∀ a b, π' b a = (π' a b).reverse) ∧
      (∀ a b, π' a b = π a b ∨ π' a b = (π b a).reverse) ∧
      ∀ a b, G a a b → MovesWithin F (A + 2 * (L + 1) + 1) (π' a b) (π a b) := by
  let π' : U → U → List V := fun a b =>
    if a < b then π a b else if b < a then (π b a).reverse else [f a]
  have hor : ∀ a b, π' a b = π a b ∨ π' a b = (π b a).reverse := fun a b => by
    simp only [π']
    rcases lt_trichotomy a b with e | rfl | e
    · simp [e]
    · simp [h.self]
    · simp [e, not_lt.2 e.le]
  have hnear : ∀ a b, G a a b → MovesWithin F (A + 2 * (L + 1) + 1) (π' a b) (π a b) :=
    fun a b hab => (hor a b).elim (fun e => e ▸ .refl _ _)
      fun e => e ▸ h.moves_reverse hG hF hab
  have hends : ∀ a b, (π' a b).head? = some (f a) ∧ (π' a b).getLast? = some (f b) := fun a b => by
    rcases hor a b with e | e <;> rw [e]
    exacts [h.ends a b, ⟨by simpa using (h.ends b a).2, by simpa using (h.ends b a).1⟩]
  refine ⟨π', ⟨fun a => by simp [π'], hends, fun a b hab => ?_, fun a b c habc => ?_⟩,
    fun a b => ?_, hor, hnear⟩
  · rcases hor a b with e | e <;> rw [e]
    · exact h.walk a b hab
    · obtain ⟨hc, hl⟩ := h.walk b a (hG.dup (IsWalkMap.track_step hG hab).2)
      exact ⟨List.isChain_reverse.2 (hc.imp fun x y e => hF.dup (IsWalkMap.track_step hF e).2),
        by simpa using hl⟩
  · have hbc := hnear b c (hG.dup (hG.rot (hG.swap habc)))
    obtain ⟨u, hu⟩ := exists_eq_concat (h.ends a b).2
    obtain ⟨r, hr⟩ := exists_eq_cons (hends b c).1
    obtain ⟨r₀, hr₀⟩ := exists_eq_cons (h.ends b c).1
    have e₁ := (hnear a b (hG.dup habc)).append_right (π' b c).tail
    have e₂ := (hbc.append_left u)
    have e₃ := (h.face a b c habc).trans (hnear a c (hG.dup (hG.rot habc))).symm
    rw [hu, hr, List.tail_cons, List.append_assoc, List.singleton_append] at e₁
    rw [hu, hr₀, List.tail_cons, List.append_assoc, List.singleton_append] at e₃
    rw [hr, hr₀] at e₂
    rw [hr, List.tail_cons]
    exact ((e₁.trans e₂).trans e₃).mono (by omega)
  · simp only [π']
    rcases lt_trichotomy a b with e | rfl | e
    · simp [e, not_lt.2 e.le]
    · simp
    · simp [e, not_lt.2 e.le]

end LowDimensionalTopology.Tower
