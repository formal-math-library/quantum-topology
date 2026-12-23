import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Insertion
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Union

/-!
# Grafting at numbered legs

A new leg is attached next to a given one and numbered just before it. Grafts at different legs
commute, grafts do not see disjoint components, and the IHX relation says that a double graft
satisfies STU.
-/

namespace Canon.FiniteType.LeggedGraph

variable {V W L L' M : Type}

section Graphs

variable [DecidableEq V] [DecidableEq W] [DecidableEq L] [DecidableEq M]

omit [DecidableEq V] [DecidableEq L] in
/-- The old ends stay apart. -/
theorem oldEnd_injective : Function.Injective (oldEnd (W := V) (L := L)) :=
  fun _ _ h => Sum.inl_injective (unionPorts.injective h)

omit [DecidableEq V] [DecidableEq L] in
/-- Old ends are not new ends. -/
theorem oldEnd_ne_newEnd (p : LeggedPort V L) (i : Fin 3) : oldEnd p ≠ newEnd i := by
  rcases p with ⟨x, j⟩ | l <;> simp [oldEnd, newEnd, unionPorts]

/-- The other end of every old end after attaching at a leg. -/
theorem attach_mate_oldEnd (P : LeggedGraph V L) (l : L) (p : LeggedPort V L) :
    (attach P (.inr l)).mate (oldEnd p) =
      if p = .inr l then newEnd 1 else if P.mate p = .inr l then newEnd 0 else
        oldEnd (P.mate p) := by
  obtain ⟨h0, h1, -⟩ := attach_mate_neighbour P l
  split_ifs with hp hp'
  · subst hp
    rw [← h1, mate_mate]
  · rw [← h0]
    congr 2
    rw [← hp', P.mate_mate]
  · exact attach_mate_old P l p hp hp'

/-- The other ends of the new ends after attaching at a leg. -/
theorem attach_mate_newEnd (P : LeggedGraph V L) (l : L) :
    (attach P (.inr l)).mate (newEnd 0) = oldEnd (P.mate (.inr l)) ∧
      (attach P (.inr l)).mate (newEnd 1) = oldEnd (.inr l) ∧
      (attach P (.inr l)).mate (newEnd 2) = .inr (.inr 0) ∧
      (attach P (.inr l)).mate (.inr (.inr 0)) = newEnd 2 := by
  obtain ⟨h0, h1, h2⟩ := attach_mate_neighbour P l
  exact ⟨by rw [← h0, mate_mate], h1, h2, by rw [← h2, mate_mate]⟩

omit [DecidableEq V] [DecidableEq L] in
/-- An end after attaching is an old end, a new end or the new leg. -/
theorem oldEnd_cases {motive : LeggedPort (V ⊕ Fin 1) (L ⊕ Fin 1) → Prop}
    (old : ∀ p, motive (oldEnd p)) (new : ∀ i, motive (newEnd i))
    (leg : motive (.inr (.inr 0))) :
    ∀ x, motive x := by
  rintro (⟨v | v, i⟩ | l | l)
  · exact old (.inl (v, i))
  · rw [Subsingleton.elim v 0]
    exact new i
  · exact old (.inr l)
  · rw [Subsingleton.elim l 0]
    exact leg

/-- The exchange of two attached vertices. -/
def swapNew (A : Type) : (A ⊕ Fin 1) ⊕ Fin 1 ≃ (A ⊕ Fin 1) ⊕ Fin 1 :=
  (Equiv.sumAssoc A _ _).trans
    (((Equiv.refl A).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc A _ _).symm)

/-- Attaching at two different legs can be done in either order. -/
theorem attach_attach_comm (P : LeggedGraph V L) {a b : L} (hab : a ≠ b) :
    attach (attach P (.inr b)) (.inr (.inl a)) =
      (attach (attach P (.inr a)) (.inr (.inl b))).map
        (((swapNew V).prodCongr (Equiv.refl _)).sumCongr (swapNew L)) := by
  obtain ⟨a0, a1, a2, a3⟩ := attach_mate_newEnd P a
  obtain ⟨b0, b1, b2, b3⟩ := attach_mate_newEnd P b
  obtain ⟨A0, A1, A2, A3⟩ := attach_mate_newEnd (attach P (.inr a)) (.inl b)
  obtain ⟨B0, B1, B2, B3⟩ := attach_mate_newEnd (attach P (.inr b)) (.inl a)
  set g := ((swapNew V).prodCongr (Equiv.refl (Fin 3))).sumCongr (swapNew L) with hg
  have hold : ∀ p, g (oldEnd (oldEnd p)) = oldEnd (oldEnd p) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have hmid : ∀ i, g (oldEnd (newEnd i)) = newEnd i := fun i => rfl
  have hnew : ∀ i, g (newEnd i) = oldEnd (newEnd i) := fun i => rfl
  have hl : g (oldEnd (.inr (.inr 0))) = .inr (.inr 0) := rfl
  have hl' : g (.inr (.inr 0)) = oldEnd (.inr (.inr 0)) := rfl
  have inj := fun {A B : Type} => oldEnd_injective (V := A) (L := B)
  have hne := fun {A B : Type} => oldEnd_ne_newEnd (V := A) (L := B)
  have hiff : ∀ q (l : L),
      oldEnd q = (.inr (.inl l) : LeggedPort (V ⊕ Fin 1) (L ⊕ Fin 1)) ↔ q = .inr l :=
    fun q l => ⟨fun h => oldEnd_injective (h.trans rfl), fun h => h ▸ rfl⟩
  have hn : ∀ i (y : L ⊕ Fin 1), newEnd (W := V) i ≠ .inr y := fun i y => Sum.inl_ne_inr
  have hba := hab.symm
  have hA : (attach P (.inr a)).mate (.inr (.inl b)) =
      if P.mate (.inr b) = .inr a then newEnd 0 else oldEnd (P.mate (.inr b)) :=
    (attach_mate_oldEnd P a (.inr b)).trans (if_neg (by simp [hab.symm]))
  have hB : (attach P (.inr b)).mate (.inr (.inl a)) =
      if P.mate (.inr a) = .inr b then newEnd 0 else oldEnd (P.mate (.inr a)) :=
    (attach_mate_oldEnd P b (.inr a)).trans (if_neg (by simp [hab]))
  have hll : ∀ l : L, g (oldEnd (.inr (.inl l))) = oldEnd (.inr (.inl l)) := fun l => rfl
  refine (eq_of_mate fun x => ?_)
  obtain ⟨x, rfl⟩ := g.surjective x
  rw [map_mate]
  induction x using oldEnd_cases with
  | old q =>
    induction q using oldEnd_cases with
    | old p =>
      simp only [hold, attach_mate_oldEnd, hiff]
      by_cases ha : p = .inr a
      · subst ha
        simp [hn, hmid, hab]
      by_cases hb : p = .inr b
      · subst hb
        simp [hn, hnew, hba]
      by_cases ha' : P.mate p = .inr a
      · simp [ha, hb, ha', hiff, hn, hmid, hab]
      by_cases hb' : P.mate p = .inr b
      · simp [ha, hb, hb', hiff, hn, hnew, hba]
      · simp [ha, hb, ha', hb', hiff, hold]
    | new i => fin_cases i <;> simp [hmid, attach_mate_oldEnd, hn, a0, a1, a2, B0, B1, B2,
        hiff, hB,
        hab, hold, apply_ite] <;> grind
    | leg => simp [hl, attach_mate_oldEnd, a3, B3, hn, hmid]
  | new i => fin_cases i <;> simp [hnew, attach_mate_oldEnd, hn, b0, b1, b2, A0, A1, A2,
      hiff, hA, hll,
      hba, hold, apply_ite] <;> grind
  | leg => simp [hl', attach_mate_oldEnd, b3, A3, hn, hnew]

/-- The new vertex and leg next to those of the first of two components. -/
def newLast (A B : Type) : (A ⊕ Fin 1) ⊕ B ≃ (A ⊕ B) ⊕ Fin 1 :=
  (Equiv.sumAssoc A _ B).trans
    (((Equiv.refl A).sumCongr (Equiv.sumComm _ B)).trans (Equiv.sumAssoc A B _).symm)

/-- Attaching to a component of a disjoint union leaves the other component. -/
theorem attach_union (P : LeggedGraph V L) (Q : LeggedGraph W M) (a : L) :
    attach (P.union Q) (.inr (.inl a)) =
      ((attach P (.inr a)).union Q).map
        (((newLast V W).prodCongr (Equiv.refl _)).sumCongr (newLast L M)) := by
  obtain ⟨a0, a1, a2, a3⟩ := attach_mate_newEnd P a
  obtain ⟨A0, A1, A2, A3⟩ := attach_mate_newEnd (P.union Q) (.inl a)
  set g := ((newLast V W).prodCongr (Equiv.refl (Fin 3))).sumCongr (newLast L M)
  have hold : ∀ p, g (unionPorts (.inl (oldEnd p))) = oldEnd (unionPorts (.inl p)) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have hright : ∀ p, g (unionPorts (.inr p)) = oldEnd (unionPorts (.inr p)) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have hnew : ∀ i, g (unionPorts (.inl (newEnd i))) = newEnd i := fun i => rfl
  have hleg : g (unionPorts (.inl (.inr (.inr 0)))) = .inr (.inr 0) := rfl
  have hi : ∀ x, unionPorts x = (.inr (.inl a) : LeggedPort (V ⊕ W) (L ⊕ M)) ↔
      x = .inl (.inr a) :=
    fun x => ⟨fun h => unionPorts.injective (h.trans rfl), fun h => h ▸ rfl⟩
  have hm : (P.union Q).mate (.inr (.inl a)) = unionPorts (.inl (P.mate (.inr a))) :=
    union_mate_inl P Q (.inr a)
  refine eq_of_mate fun x => ?_
  obtain ⟨x, rfl⟩ := g.surjective x
  obtain ⟨x | q, rfl⟩ := unionPorts.surjective x
  · rw [map_mate, union_mate_inl]
    induction x using oldEnd_cases with
    | old p =>
      simp only [hold, attach_mate_oldEnd, union_mate_inl, hi, Sum.inl.injEq]
      split_ifs <;> simp [hold, hnew]
    | new i =>
      fin_cases i <;> simp [hnew, a0, a1, a2, A0, A1, A2, hm, hold, hleg]
      rfl
    | leg => simp [hleg, a3, A3, hnew]
  · rw [map_mate, union_mate_inr, hright, hright, attach_mate_oldEnd, union_mate_inr,
      if_neg (by simp [hi]), if_neg (by simp [hi])]

/-- A symmetry of a graph identifies two transports. -/
theorem map_eq_map_of_commute {V' L' : Type} (G : LeggedGraph V L)
    (φ : Equiv.Perm (LeggedPort V L)) (g g' : LeggedPort V L ≃ LeggedPort V' L')
    (hφ : ∀ y, G.mate (φ y) = φ (G.mate y)) (h : ∀ y, g' (φ y) = g y) :
    G.map g = G.map g' := by
  refine eq_of_mate fun x => ?_
  obtain ⟨y, rfl⟩ := g.surjective x
  rw [map_mate g G y, ← h y, map_mate g' G, hφ, h]

/-- The other ends in a double attachment at a leg. -/
theorem attach_attach_mate (P : LeggedGraph V L) (l : L) :
    let G := attach (attach P (.inr l)) (.inr (.inl l))
    (∀ p, G.mate (oldEnd (oldEnd p)) = if p = .inr l then newEnd 1
      else if P.mate p = .inr l then oldEnd (newEnd 0) else oldEnd (oldEnd (P.mate p))) ∧
    G.mate (oldEnd (newEnd 0)) = oldEnd (oldEnd (P.mate (.inr l))) ∧
    G.mate (oldEnd (newEnd 1)) = newEnd 0 ∧ G.mate (newEnd 0) = oldEnd (newEnd 1) ∧
    G.mate (newEnd 1) = oldEnd (oldEnd (.inr l)) ∧
    G.mate (oldEnd (newEnd 2)) = oldEnd (.inr (.inr 0)) ∧
    G.mate (oldEnd (.inr (.inr 0))) = oldEnd (newEnd 2) ∧
    G.mate (newEnd 2) = .inr (.inr 0) ∧ G.mate (.inr (.inr 0)) = newEnd 2 := by
  obtain ⟨a0, a1, a2, a3⟩ := attach_mate_newEnd P l
  obtain ⟨A0, A1, A2, A3⟩ := attach_mate_newEnd (attach P (.inr l)) (.inl l)
  have hn : ∀ i (y : L ⊕ Fin 1), newEnd (W := V) i ≠ .inr y := fun i y => Sum.inl_ne_inr
  have hiff : ∀ q (m : L),
      oldEnd q = (.inr (.inl m) : LeggedPort (V ⊕ Fin 1) (L ⊕ Fin 1)) ↔ q = .inr m :=
    fun q m => ⟨fun h => oldEnd_injective (h.trans rfl), fun h => h ▸ rfl⟩
  have hl : (attach P (.inr l)).mate (.inr (.inl l)) = newEnd 1 :=
    (attach_mate_oldEnd P l (.inr l)).trans (if_pos rfl)
  refine ⟨fun p => ?_, ?_, ?_, ?_, ?_, ?_, ?_, A2, A3⟩
  · have h' : P.mate p = .inr l → p ≠ .inr l := fun e e' => P.mate_ne p (e.trans e'.symm)
    by_cases c₁ : p = .inr l
    · simp [attach_mate_oldEnd, hiff, c₁]
    by_cases c₂ : P.mate p = .inr l
    · simp [attach_mate_oldEnd, hiff, hn, c₁, c₂]
    · simp [attach_mate_oldEnd, hiff, c₁, c₂]
  · simp [attach_mate_oldEnd, hn, a0, hiff, P.mate_ne]
  · have : oldEnd (.inr l) = (.inr (.inl l) : LeggedPort (V ⊕ Fin 1) (L ⊕ Fin 1)) := rfl
    simp [attach_mate_oldEnd, hn, a1, this]
  · rw [A0, hl]
  · exact A1.trans rfl
  · simp [attach_mate_oldEnd, hn, a2]
  · simp [attach_mate_oldEnd, hn, a3]

/-- The other ends in a double attachment at the new leg. -/
theorem attach_attach_mate' (P : LeggedGraph V L) (l : L) :
    let C := attach (attach P (.inr l)) (.inr (.inr 0))
    (∀ p, C.mate (oldEnd (oldEnd p)) = if p = .inr l then oldEnd (newEnd 1)
      else if P.mate p = .inr l then oldEnd (newEnd 0) else oldEnd (oldEnd (P.mate p))) ∧
    C.mate (oldEnd (newEnd 0)) = oldEnd (oldEnd (P.mate (.inr l))) ∧
    C.mate (oldEnd (newEnd 1)) = oldEnd (oldEnd (.inr l)) ∧
    C.mate (oldEnd (newEnd 2)) = newEnd 0 ∧ C.mate (newEnd 0) = oldEnd (newEnd 2) ∧
    C.mate (newEnd 1) = oldEnd (.inr (.inr 0)) ∧
    C.mate (oldEnd (.inr (.inr 0))) = newEnd 1 ∧
    C.mate (newEnd 2) = .inr (.inr 0) ∧ C.mate (.inr (.inr 0)) = newEnd 2 := by
  obtain ⟨a0, a1, a2, a3⟩ := attach_mate_newEnd P l
  obtain ⟨A0, A1, A2, A3⟩ := attach_mate_newEnd (attach P (.inr l)) (.inr 0)
  have hn : ∀ i (y : L ⊕ Fin 1), newEnd (W := V) i ≠ .inr y := fun i y => Sum.inl_ne_inr
  have ho : ∀ q, oldEnd q ≠ (.inr (.inr 0) : LeggedPort (V ⊕ Fin 1) (L ⊕ Fin 1)) := by
    rintro (⟨v, i⟩ | m) <;> simp [oldEnd, unionPorts]
  refine ⟨fun p => ?_, ?_, ?_, ?_, ?_, ?_, ?_, A2, A3⟩
  · by_cases c₁ : p = .inr l
    · simp [attach_mate_oldEnd, ho, hn, c₁]
    by_cases c₂ : P.mate p = .inr l
    · simp [attach_mate_oldEnd, ho, hn, c₁, c₂]
    · simp [attach_mate_oldEnd, ho, c₁, c₂]
  · simp [attach_mate_oldEnd, hn, a0, ho]
  · simp [attach_mate_oldEnd, hn, a1, ho]
  · simp [attach_mate_oldEnd, hn, a2]
  · rw [A0, a3]
  · exact A1.trans rfl
  · simp [attach_mate_oldEnd]

/-- The edge between the two vertices of a double attachment at a leg. -/
theorem attach_attach_mate_middle (P : LeggedGraph V L) (l : L) :
    (attach (attach P (.inr l)) (.inr (.inl l))).mate (.inl (.inl (.inr 0), 1)) =
      .inl (.inr 0, 0) := by
  obtain ⟨-, -, h, -⟩ := attach_attach_mate P l
  exact h

/-- The cyclic permutation of the IHX relation at the edge of a double attachment. -/
def doubleCycle (V : Type) [DecidableEq V] : Equiv.Perm (((V ⊕ Fin 1) ⊕ Fin 1) × Fin 3) :=
  Equiv.swap (.inl (.inr 0), 2) (.inl (.inr 0), 0) *
    Equiv.swap (.inl (.inr 0), 0) (.inr 0, 1)

/-- The exchange of the two new legs of a double attachment. -/
def swapNewLegs (L : Type) [DecidableEq L] : Equiv.Perm ((L ⊕ Fin 1) ⊕ Fin 1) :=
  Equiv.swap (.inl (.inr 0)) (.inr 0)

/-- The second term of the IHX relation. -/
theorem attach_attach_rewire (P : LeggedGraph V L) (l : L) :
    (attach (attach P (.inr l)) (.inr (.inl l))).rewire (doubleCycle V) =
      ((((attach (attach P (.inr l)) (.inr (.inl l))).mapLegs (swapNewLegs L)).rewire
        (atVertex (.inl (.inr 0)) (Equiv.swap 0 1))).rewire
          (atVertex (.inr 0) (Equiv.addRight 1))).mapVertices (swapNew V) := by
  obtain ⟨hold, h0, h1, h2, h3, h4, h5, h6, h7⟩ := attach_attach_mate P l
  rw [mapVertices, rewire_rewire, rewire_rewire, mapLegs, rewire, rewire, map_map]
  let φ : Equiv.Perm (LeggedPort ((V ⊕ Fin 1) ⊕ Fin 1) ((L ⊕ Fin 1) ⊕ Fin 1)) :=
    (Equiv.swap ((Sum.inl (Sum.inr 0) : (V ⊕ Fin 1) ⊕ Fin 1), (2 : Fin 3)) (Sum.inr 0, 2) *
      Equiv.swap ((Sum.inl (Sum.inr 0) : (V ⊕ Fin 1) ⊕ Fin 1), (1 : Fin 3))
        (Sum.inr 0, 0)).sumCongr (swapNewLegs L)
  have hfix : ∀ p, φ (oldEnd (oldEnd p)) = oldEnd (oldEnd p) := by
    rintro (⟨v, i⟩ | m) <;>
      simp [φ, oldEnd, unionPorts, swapNewLegs, Equiv.swap_apply_of_ne_of_ne]
  have f0 : φ (oldEnd (newEnd 0)) = oldEnd (newEnd 0) := by
    simp [φ, oldEnd, newEnd, unionPorts, Equiv.swap_apply_def]
  have f1 : φ (oldEnd (newEnd 1)) = newEnd 0 := by
    simp [φ, oldEnd, newEnd, unionPorts, Equiv.swap_apply_def]
  have f2 : φ (oldEnd (newEnd 2)) = newEnd 2 := by
    simp [φ, oldEnd, newEnd, unionPorts, Equiv.swap_apply_def]
  have f3 : φ (newEnd 0) = oldEnd (newEnd 1) := by
    simp [φ, oldEnd, newEnd, unionPorts, Equiv.swap_apply_def]
  have f4 : φ (newEnd 1) = newEnd 1 := by
    simp [φ, newEnd, Equiv.swap_apply_def]
  have f5 : φ (newEnd 2) = oldEnd (newEnd 2) := by
    simp [φ, oldEnd, newEnd, unionPorts, Equiv.swap_apply_def]
  have f6 : φ (oldEnd (.inr (.inr 0))) = .inr (.inr 0) := by
    simp [φ, oldEnd, unionPorts, swapNewLegs]
  have f7 : φ (.inr (.inr 0)) = oldEnd (.inr (.inr 0)) := by
    simp [φ, oldEnd, unionPorts, swapNewLegs]
  refine map_eq_map_of_commute _ φ _ _ ?_ ?_
  · intro y
    induction y using oldEnd_cases with
    | old q =>
      induction q using oldEnd_cases with
      | old p =>
        rw [hfix, hold]
        split_ifs
        · rw [f4]
        · rw [f0]
        · rw [hfix]
      | new i =>
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, f0, h0, hfix]
        · simp only [Fin.mk_one, Fin.isValue, f1, h1, h2, f3]
        · simp only [Fin.reduceFinMk, Fin.isValue, f2, h4, h6, f6]
      | leg => simp only [Fin.isValue, f6, h5, h7, f2]
    | new i =>
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, f3, h2, h1, f1]
      · simp only [Fin.mk_one, Fin.isValue, f4, h3, hfix]
      · simp only [Fin.reduceFinMk, Fin.isValue, f5, h6, h4, f7]
    | leg => simp only [Fin.isValue, f7, h7, h5, f5]
  · intro y
    rcases y with ⟨((v | v) | v), i⟩ | ((m | m) | m) <;>
      try obtain rfl : v = 0 := Subsingleton.elim _ _
    all_goals try obtain rfl : m = 0 := Subsingleton.elim _ _
    all_goals try fin_cases i
    all_goals simp [φ, doubleCycle, swapNewLegs, swapNew, atVertex, Equiv.swap_apply_def]

/-- The third term of the IHX relation. -/
theorem attach_attach_rewire_twice (P : LeggedGraph V L) (l : L) :
    ((attach (attach P (.inr l)) (.inr (.inl l))).rewire (doubleCycle V)).rewire (doubleCycle V) =
      (attach (attach P (.inr l)) (.inr (.inr 0))).rewire
        (atVertex (.inl (.inr 0)) (Equiv.addRight 2)) := by
  obtain ⟨hold, h0, h1, h2, h3, h4, h5, h6, h7⟩ := attach_attach_mate P l
  obtain ⟨hold', k0, k1, k2, k3, k4, k5, k6, k7⟩ := attach_attach_mate' P l
  let ψ : Equiv.Perm (((V ⊕ Fin 1) ⊕ Fin 1) × Fin 3) :=
    Equiv.swap (.inl (.inr 0), 1) (.inr 0, 1) * Equiv.swap (.inl (.inr 0), 1) (.inl (.inr 0), 2)
  have h : attach (attach P (.inr l)) (.inr (.inr 0)) =
      (attach (attach P (.inr l)) (.inr (.inl l))).rewire ψ := by
    refine eq_of_mate fun x => ?_
    obtain ⟨x, rfl⟩ := (ψ.sumCongr (Equiv.refl _)).surjective x
    rw [rewire, map_mate]
    have hfix : ∀ p, ψ.sumCongr (Equiv.refl ((L ⊕ Fin 1) ⊕ Fin 1)) (oldEnd (oldEnd p)) =
        oldEnd (oldEnd p) := by
      rintro (⟨v, i⟩ | m) <;> simp [ψ, oldEnd, unionPorts, Equiv.swap_apply_of_ne_of_ne]
    have g0 : ψ.sumCongr (Equiv.refl ((L ⊕ Fin 1) ⊕ Fin 1)) (oldEnd (newEnd 0)) =
        oldEnd (newEnd 0) := by
      simp [ψ, oldEnd, newEnd, unionPorts, Equiv.swap_apply_def]
    have g1 : ψ.sumCongr (Equiv.refl ((L ⊕ Fin 1) ⊕ Fin 1)) (oldEnd (newEnd 1)) =
        oldEnd (newEnd 2) := by
      simp [ψ, oldEnd, newEnd, unionPorts, Equiv.swap_apply_def]
    have g2 : ψ.sumCongr (Equiv.refl ((L ⊕ Fin 1) ⊕ Fin 1)) (oldEnd (newEnd 2)) =
        newEnd 1 := by
      simp [ψ, oldEnd, newEnd, unionPorts]
    have g3 : ψ.sumCongr (Equiv.refl ((L ⊕ Fin 1) ⊕ Fin 1)) (newEnd 0) =
        newEnd 0 := by
      simp [ψ, newEnd, Equiv.swap_apply_def]
    have g4 : ψ.sumCongr (Equiv.refl ((L ⊕ Fin 1) ⊕ Fin 1)) (newEnd 1) =
        oldEnd (newEnd 1) := by
      simp [ψ, oldEnd, newEnd, unionPorts, Equiv.swap_apply_def]
    have g5 : ψ.sumCongr (Equiv.refl ((L ⊕ Fin 1) ⊕ Fin 1)) (newEnd 2) =
        newEnd 2 := by
      simp [ψ, newEnd, Equiv.swap_apply_def]
    have g6 : ψ.sumCongr (Equiv.refl ((L ⊕ Fin 1) ⊕ Fin 1)) (oldEnd (.inr (.inr 0))) =
        oldEnd (.inr (.inr 0)) := rfl
    have g7 : ψ.sumCongr (Equiv.refl ((L ⊕ Fin 1) ⊕ Fin 1)) (.inr (.inr 0)) =
        .inr (.inr 0) := rfl
    induction x using oldEnd_cases with
    | old q =>
      induction q using oldEnd_cases with
      | old p =>
        rw [hfix, hold, hold']
        split_ifs
        · rw [g4]
        · rw [g0]
        · rw [hfix]
      | new i =>
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, g0, h0, k0, hfix]
        · simp only [Fin.mk_one, Fin.isValue, g1, h1, k2, g3]
        · simp only [Fin.reduceFinMk, Fin.isValue, g2, h4, k4, g6]
      | leg => simp only [Fin.isValue, g6, h5, k5, g2]
    | new i =>
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, g3, h2, k3, g1]
      · simp only [Fin.mk_one, Fin.isValue, g4, h3, k1, hfix]
      · simp only [Fin.reduceFinMk, Fin.isValue, g5, h6, k6, g7]
    | leg => simp only [Fin.isValue, g7, h7, k7, g5]
  rw [h, rewire_rewire, rewire_rewire]
  congr 1
  refine Equiv.ext fun ⟨v, i⟩ => ?_
  rcases v with (v | v) | v <;> try obtain rfl : v = 0 := Subsingleton.elim _ _
  all_goals fin_cases i <;> simp [ψ, doubleCycle, atVertex, Equiv.swap_apply_def]

end Graphs

section Classes

variable {R : Type*} [CommRing R] [Fintype L] [Fintype M] [DecidableEq L] [DecidableEq M]

omit [Fintype M] [DecidableEq M] in
/-- Attaching at two different legs can be done in either order, on classes. -/
theorem attachCls_comm {a b : L} (hab : a ≠ b) (u : LeggedSpace R L) :
    attachCls R (.inl a) (attachCls R b u) =
      mapLegsCls R (swapNew L) (attachCls R (.inl b) (attachCls R a u)) := by
  suffices h : attachCls R (Sum.inl a) ∘ₗ attachCls R b =
      mapLegsCls R (swapNew L) ∘ₗ attachCls R (Sum.inl b) ∘ₗ attachCls R a from
    LinearMap.congr_fun h u
  refine hom_ext fun n P => ?_
  simp only [LinearMap.comp_apply, attachCls_cls, attachValue]
  rw [attach_attach_comm P hab, cls_map, mapLegsCls_cls]

omit [Fintype M] [DecidableEq M] in
/-- The IHX relation: a double attachment at a leg, minus the same with the new legs exchanged,
plus the attachment at the first new leg, vanishes. -/
theorem attachCls_ihx (l : L) (u : LeggedSpace R L) :
    attachCls R (.inl l) (attachCls R l u) -
      mapLegsCls R (swapNewLegs L) (attachCls R (.inl l) (attachCls R l u)) +
      attachCls R (.inr 0) (attachCls R l u) = 0 := by
  suffices h : attachCls R (Sum.inl l) ∘ₗ attachCls R l -
      mapLegsCls R (swapNewLegs L) ∘ₗ attachCls R (Sum.inl l) ∘ₗ attachCls R l +
      attachCls R (Sum.inr 0) ∘ₗ attachCls R l = 0 from
    LinearMap.congr_fun h u
  refine hom_ext fun n P => ?_
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, attachCls_cls,
    attachValue, mapLegsCls_cls, LinearMap.zero_apply]
  have h := cls_ihx_at (R := R) (V := (Fin n ⊕ Fin 1) ⊕ Fin 1)
    (L := (L ⊕ Fin 1) ⊕ Fin 1) (attach (attach P (.inr l)) (.inr (.inl l))) (.inl (.inr 0)) 1
    (.inr 0) 0 Sum.inl_ne_inr (attach_attach_mate_middle P l)
  simp only at h
  rw [show Equiv.swap ((Sum.inl (Sum.inr 0) : (Fin n ⊕ Fin 1) ⊕ Fin 1), (1 + 1 : Fin 3))
      (Sum.inl (Sum.inr 0), 1 + 2) * Equiv.swap (Sum.inl (Sum.inr 0), 1 + 2) (Sum.inr 0, 0 + 1) =
      doubleCycle (Fin n) from rfl, attach_attach_rewire_twice, attach_attach_rewire,
    cls_mapVertices, cls_atVertex, cls_atVertex, cls_atVertex, sign_addRight, sign_addRight,
    show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide] at h
  simp only [Units.val_one, Int.cast_one, one_smul, Units.val_neg, Int.cast_neg, neg_smul] at h
  rw [← h]
  abel

/-- Attaching to a component of a disjoint union leaves the other component, on classes. -/
theorem attachCls_union (a : L) (u : LeggedSpace R L) (v : LeggedSpace R M) :
    attachCls R (.inl a) (unionCls R u v) =
      mapLegsCls R (newLast L M) (unionCls R (attachCls R a u) v) := by
  refine LinearMap.congr_fun₂ (f := (unionCls R).compr₂ (attachCls R (.inl a)))
    (g := ((unionCls R).comp (attachCls R a)).compr₂ (mapLegsCls R (newLast L M)))
    (hom_ext fun n P => hom_ext fun k Q => ?_) u v
  simp only [LinearMap.compr₂_apply, LinearMap.comp_apply, attachCls_cls, attachValue,
    unionCls_cls]
  rw [attach_union, cls_map, mapLegsCls_cls]

end Classes

/-! ### Numbered legs -/

section Numbered

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The numbering after a graft at `p`: the new leg gets the number `p`, the others keep their
order. -/
def graftEquiv (p : Fin (m + 1)) : Fin (m + 1) ⊕ Fin 1 ≃ Fin (m + 2) where
  toFun := Sum.elim p.castSucc.succAbove fun _ => p.castSucc
  invFun i := (finSuccEquiv' p.castSucc i).elim (.inr 0) .inl
  left_inv := by
    rintro (j | j)
    · simp [finSuccEquiv'_succAbove]
    · simp [finSuccEquiv'_at, Subsingleton.elim j 0]
  right_inv i := by
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p.castSucc i
    · simp [finSuccEquiv'_at]
    · simp [finSuccEquiv'_succAbove]

/-- The old legs keep their order. -/
@[simp] theorem graftEquiv_inl (p j : Fin (m + 1)) :
    graftEquiv p (.inl j) = p.castSucc.succAbove j := rfl

/-- The new leg gets the number of the place of the graft. -/
@[simp] theorem graftEquiv_inr (p : Fin (m + 1)) (i : Fin 1) :
    graftEquiv p (.inr i) = p.castSucc := rfl

variable (R) in
/-- Grafting at the leg `p`: the leg becomes a trivalent vertex with two legs, numbered `p` and
`p + 1`, the following numbers moving up by one. -/
noncomputable def graftCls (p : Fin (m + 1)) :
    LeggedSpace R (Fin (m + 1)) →ₗ[R] LeggedSpace R (Fin (m + 2)) :=
  mapLegsCls R (graftEquiv p) ∘ₗ attachCls R p

/-- A graft is an attachment, renumbered. -/
theorem graftCls_apply (p : Fin (m + 1)) (u : LeggedSpace R (Fin (m + 1))) :
    graftCls R p u = mapLegsCls R (graftEquiv p) (attachCls R p u) := rfl

/-- A renumbering carries a graft to a graft. -/
theorem mapLegsCls_graftCls {p : Fin (m + 1)} {π : Equiv.Perm (Fin (m + 1))}
    {π' : Equiv.Perm (Fin (m + 2))}
    (h : ∀ j, π' (p.castSucc.succAbove j) = (π p).castSucc.succAbove (π j))
    (h' : π' p.castSucc = (π p).castSucc) (u : LeggedSpace R (Fin (m + 1))) :
    mapLegsCls R π' (graftCls R p u) = graftCls R (π p) (mapLegsCls R π u) := by
  rw [graftCls_apply, graftCls_apply, mapLegsCls_trans, attachCls_mapLegs, mapLegsCls_trans]
  congr 2
  refine Equiv.ext ?_
  rintro (j | j)
  · exact h j
  · exact h'

/-- A graft is antisymmetric in its two legs. -/
theorem swap_graftCls (p : Fin (m + 1)) (u : LeggedSpace R (Fin (m + 1))) :
    mapLegsCls R (Equiv.swap p.castSucc p.succ) (graftCls R p u) = -graftCls R p u := by
  rw [graftCls_apply, mapLegsCls_trans,
    show (graftEquiv p).trans (Equiv.swap p.castSucc p.succ) =
      (Equiv.swap (.inl p) (.inr 0)).trans (graftEquiv p) from ?_,
    ← mapLegsCls_trans, mapLegs_swap_attachCls, map_neg]
  refine Equiv.ext fun x => ?_
  rw [Equiv.trans_apply, Equiv.trans_apply, show p.succ = graftEquiv p (.inl p) from
      (Fin.succAbove_castSucc_self p).symm, show p.castSucc = graftEquiv p (.inr 0) from rfl,
    (graftEquiv p).injective.swap_apply, Equiv.swap_comm]

/-- Grafts at different legs commute. -/
theorem graftCls_comm {p q : Fin (m + 1)} (hqp : q < p) (u : LeggedSpace R (Fin (m + 1))) :
    graftCls R p.succ (graftCls R q u) = graftCls R q.castSucc (graftCls R p u) := by
  have hp : p.succ = graftEquiv q (.inl p) := by
    simp [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.2 hqp.le)]
  have hq : q.castSucc = graftEquiv p (.inl q) := by
    simp [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.2 hqp)]
  rw [graftCls_apply, graftCls_apply, graftCls_apply, graftCls_apply, hp, attachCls_mapLegs,
    mapLegsCls_trans, attachCls_comm hqp.ne', mapLegsCls_trans, ← hp, hq, attachCls_mapLegs,
    mapLegsCls_trans, ← hq]
  congr 2
  refine Equiv.ext ?_
  rintro ((j | j) | j) <;> apply Fin.ext <;>
    simp only [swapNew, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
      Equiv.sumAssoc_apply_inl_inl, Equiv.sumAssoc_apply_inl_inr, Equiv.sumAssoc_apply_inr,
      Equiv.sumAssoc_symm_apply_inl, Equiv.sumAssoc_symm_apply_inr_inl,
      Equiv.sumAssoc_symm_apply_inr_inr, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr,
      Equiv.refl_apply, graftEquiv_inl, graftEquiv_inr] <;>
    grind [Fin.succAbove]

/-- The IHX relation in numbered form: a double graft satisfies STU. -/
theorem graftCls_stu (p : Fin (m + 1)) (u : LeggedSpace R (Fin (m + 1))) :
    graftCls R p.succ (graftCls R p u) -
      mapLegsCls R (Equiv.swap p.castSucc.castSucc p.succ.castSucc)
        (graftCls R p.succ (graftCls R p u)) =
      graftCls R p.castSucc (graftCls R p u) := by
  set X := attachCls R (.inl p) (attachCls R p u)
  set Y := attachCls R (.inr 0) (attachCls R p u)
  have hA : graftCls R p.succ (graftCls R p u) = mapLegsCls R
      (((graftEquiv p).sumCongr (Equiv.refl _)).trans (graftEquiv p.succ)) X := by
    rw [graftCls_apply, graftCls_apply,
      show p.succ = graftEquiv p (.inl p) from (Fin.succAbove_castSucc_self p).symm,
      attachCls_mapLegs, mapLegsCls_trans]
  have hC : graftCls R p.castSucc (graftCls R p u) = mapLegsCls R
      (((graftEquiv p).sumCongr (Equiv.refl _)).trans (graftEquiv p.castSucc)) Y := by
    rw [graftCls_apply, graftCls_apply,
      show p.castSucc = graftEquiv p (.inr 0) from rfl,
      attachCls_mapLegs, mapLegsCls_trans]
  set E := ((graftEquiv p).sumCongr (Equiv.refl (Fin 1))).trans (graftEquiv p.succ)
  set s := Equiv.swap p.castSucc.castSucc p.succ.castSucc
  have h₁ : (swapNewLegs (Fin (m + 1))).trans E = E.trans s := by
    refine Equiv.ext ?_
    rintro ((j | j) | j) <;> apply Fin.ext
    · rw [Equiv.trans_apply, swapNewLegs, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
      simp only [E, s, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, graftEquiv_inl,
        Equiv.swap_apply_def]
      grind [Fin.succAbove]
    · rw [Subsingleton.elim j 0, Equiv.trans_apply, swapNewLegs, Equiv.swap_apply_left]
      simp only [E, s, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Equiv.refl_apply, graftEquiv_inl, graftEquiv_inr, Equiv.swap_apply_def]
      grind [Fin.succAbove]
    · rw [Subsingleton.elim j 0, Equiv.trans_apply, swapNewLegs, Equiv.swap_apply_right]
      simp only [E, s, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Equiv.refl_apply, graftEquiv_inl, graftEquiv_inr, Equiv.swap_apply_def]
      grind [Fin.succAbove]
  have h₂ : ((graftEquiv p).sumCongr (Equiv.refl (Fin 1))).trans (graftEquiv p.castSucc) =
      E.trans s := by
    refine Equiv.ext ?_
    rintro ((j | j) | j) <;> apply Fin.ext <;> simp only [E, s, Equiv.trans_apply,
      Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.refl_apply, graftEquiv_inl,
      graftEquiv_inr] <;> grind [Fin.succAbove]
  have h := congrArg (mapLegsCls R E) (attachCls_ihx p u)
  rw [map_add, map_sub, map_zero, mapLegsCls_trans (swapNewLegs _) E, h₁,
    ← mapLegsCls_trans E s X, ← hA] at h
  have hs := swap_graftCls p.castSucc (graftCls R p u)
  rw [Fin.succ_castSucc] at hs
  have hY : mapLegsCls R E Y = -graftCls R p.castSucc (graftCls R p u) := by
    rw [← hs, hC, h₂, mapLegsCls_trans (E.trans s) _ Y]
    congr 2
    exact Equiv.ext fun x => (Equiv.swap_apply_self _ _ _).symm
  rw [hY] at h
  rw [← sub_eq_zero, ← h]
  abel

end Numbered

end Canon.FiniteType.LeggedGraph
