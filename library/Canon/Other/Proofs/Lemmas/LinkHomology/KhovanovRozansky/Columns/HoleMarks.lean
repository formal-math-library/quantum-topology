import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Columns.OuterReading

/-!
# The marks at the holes of a cut diagram

A mark at a point where an arc meets a hole is on the edge at a slot to which the point is joined,
and joined points have marks on the same places. Where two cuts along one arc diagram differ in
one hole only, points on one free circle with a changed point there stay joined to a changed
point.

## Main results

* `FilledMarking.markLiesOn_hole_of_joined`, `FilledMarking.markLiesOn_hole_congr`;
* `exists_changed_of_joined`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky

open BarNatan CutMarking ArcCode Sum

variable {d : ℕ} {k : Fin d → ℕ} {A : ArcCode k 0} {T T' : ∀ i, VirtualTangleDiagram (k i)}

/-- Points at holes joined, with no slot among them, to a changed point of one piece of the first
cut are joined in the second to a changed one as well. -/
theorem exists_changed_of_joined {x : Σ i, Fin (k i)} {i₀ : Fin d} (C : Fin (k i₀) → Prop)
    (hslot : ∀ a, ¬ joinedSetoid A T (inr (inl x)) (remainingIncl k a))
    (hpiece : ∀ i, i ≠ i₀ → ∀ o o', (T i).edge (inr o) = inr o' → (T' i).edge (inr o) = inr o')
    (hsame : ∀ o o', ¬ C o → (T i₀).edge (inr o) = inr o' → (T' i₀).edge (inr o) = inr o')
    {a : Fin (k i₀)} (h : joinedSetoid A T (inr (inl x)) (inr (inl ⟨i₀, a⟩))) (ha : C a) :
    ∃ o, C o ∧ joinedSetoid A T' (inr (inl x)) (inr (inl ⟨i₀, o⟩)) := by
  by_contra! hno
  let Q : PiecePlace T 0 → Prop := fun g => joinedSetoid A T (inr (inl x)) g ∧
    ∃ y : Σ i, Fin (k i), (g = inr (inl y) ∨ g = inl ⟨y.1, inr y.2⟩) ∧
      joinedSetoid A T' (inr (inl x)) (inr (inl y))
  have hswap : ∀ g, Q g → Q (glueSwap g) := by
    rintro g ⟨hg, y, rfl | rfl, hy⟩
    · exact ⟨.trans _ _ _ hg (.rel _ _ (.inr rfl)), y, .inr rfl, hy⟩
    · exact ⟨.trans _ _ _ hg (.rel _ _ (.inr rfl)), y, .inl rfl, hy⟩
  have hjoin : ∀ g, Q g → Q (joined A T g) := by
    rintro g ⟨hg, y, rfl | rfl, hy⟩
    all_goals have hg' := Setoid.trans' (joinedSetoid A T) hg (.rel _ _ (.inl rfl))
    · rcases he : A.arc (inl y) with y' | o
      · have e : joined A T (inr (inl y)) = inr (inl y') := congrArg inr he
        refine ⟨hg', y', .inl e, .trans _ _ _ hy ?_⟩
        exact .rel _ _ (.inl (congrArg inr he))
      · exact o.elim0
    · obtain ⟨i, o⟩ := y
      rcases he : (T i).edge (inr o) with z | o'
      · exact absurd (.trans _ (inl ⟨i, inr o⟩) _ hg
          (.rel (inl ⟨i, inr o⟩ : PiecePlace T 0) (inl ⟨i, inl z⟩)
            (.inl (congrArg (fun p => (inl ⟨i, p⟩ : PiecePlace T 0)) he)))) (hslot (inl ⟨i, z⟩))
      · have e : joined A T (inl ⟨i, inr o⟩) = inl ⟨i, inr o'⟩ :=
          congrArg (fun p => (inl ⟨i, p⟩ : PiecePlace T 0)) he
        refine ⟨hg', ⟨i, o'⟩, .inr e, ?_⟩
        have he' : (T' i).edge (inr o) = inr o' := by
          by_cases hi : i = i₀
          · subst hi
            exact hsame o o' (fun hC => hno o hC hy) he
          · exact hpiece i hi o o' he
        exact .trans _ _ _ hy (.trans _ (inl ⟨i, inr o⟩) _ (.symm _ _ (.rel _ _ (.inr rfl)))
          (.trans _ (inl ⟨i, inr o'⟩) _
            (.rel (inl ⟨i, inr o⟩ : PiecePlace T' 0) _
              (.inl (congrArg (fun p => (inl ⟨i, p⟩ : PiecePlace T' 0)) he')))
            (.rel _ _ (.inr rfl))))
  have key : joinedSetoid A T ≤ Setoid.ker Q := by
    refine Setoid.eqvGen_le ?_
    rintro u v (rfl | rfl)
    · exact propext ⟨hjoin u, fun hu => by
        have := hjoin _ hu
        rwa [show joined A T (joined A T u) = u from
          A.glueArc_involutive (fun i => (T i).edge_edge) u] at this⟩
    · exact propext ⟨hswap u, fun hu => by
        have := hswap _ hu
        rwa [glueSwap_involutive u] at this⟩
  obtain ⟨-, y, e | e, hy⟩ :=
    (iff_of_eq (Setoid.ker_def.1 (key h))).1 ⟨.refl _, x, .inl rfl, .refl _⟩
  · obtain rfl := inl_injective (inr_injective e)
    exact hno a ha hy
  · exact absurd e inr_ne_inl

namespace FilledMarking

variable {D : LinkDiagram} {c : Cut A T (VirtualTangleDiagram.ofLinkDiagram D)}
  {hdir : A.IsDirected (fun i => (T i).isInward) (VirtualTangleDiagram.ofLinkDiagram D).isInward}
  {ν : ∀ i, Marking (T i)} (F : FilledMarking c hdir ν)

/-- No slot is joined to a point at a hole with its mark on a free circle. -/
lemma not_joined_slot_of_circle {n : Σ i, Fin (k i)} {p : Σ f, Fin (F.marking.circleMarks f)}
    (hn : F.mark (.inl n) = .inr p) (a : OuterPlace T 0) :
    ¬ joinedSetoid A T (inr (inl n)) (remainingIncl k a) := fun h => by
  obtain ⟨S, -, hS⟩ := F.mem_loop_of_circle hn
  have hmem : remainingIncl k a ∈ S.1 :=
    (A.mem_loop_iff (fun i => (T i).edge_edge) S.2 hS).2 h
  have hS' := S.2
  simp only [ArcCode.loops, Finset.mem_filter] at hS'
  exact hS'.2 a hmem

/-- A point at a hole has its mark on the edge at a slot joined to it. -/
theorem markLiesOn_hole_of_joined {n : Σ i, Fin (k i)} {i : Fin d}
    {y : Fin (T i).numCrossings × Fin 4}
    (h : joinedSetoid A T (inr (inl n)) (inl ⟨i, inl y⟩)) :
    LinkMarking.MarkLiesOn F.marking (F.mark (.inl n)) (inl (c.crossing ⟨i, y.1⟩, y.2)) := by
  rcases hn : F.mark (.inl n) with ⟨X, j⟩ | p
  swap
  · exact absurd h (F.not_joined_slot_of_circle hn (inl ⟨i, y⟩))
  have hX : joinedSetoid A T (inr (inl n)) (remainingIncl k ((place c).symm X.1)) :=
    Quotient.exact (inl_injective (F.lineOf_eq_of_edge hn))
  rcases eq_or_ne (inl ⟨i, y⟩ : OuterPlace T 0) ((place c).symm X.1) with e | e
  · exact .inl (((place c).eq_symm_apply).1 e).symm
  · refine .inr (Eq.trans ?_ (edge_place c (inl ⟨i, y⟩)).symm)
    rw [(A.pathPartner_eq_iff (fun i => (T i).edge_edge) fun i => (T i).edge_ne).2
      ⟨e, (A.mem_glueClass_iff fun i => (T i).edge_edge).2
        (.trans _ _ _ (.symm _ _ h) hX)⟩, Equiv.apply_symm_apply]

/-- Joined points at holes have their marks on the same places. -/
theorem markLiesOn_hole_congr {n n' : Σ i, Fin (k i)}
    (h : joinedSetoid A T (inr (inl n)) (inr (inl n')))
    {z : (Fin D.numCrossings × Fin 4) ⊕ Fin D.numFreeCircles}
    (hz : LinkMarking.MarkLiesOn F.marking (F.mark (.inl n)) z) :
    LinkMarking.MarkLiesOn F.marking (F.mark (.inl n')) z := by
  rcases hn : F.mark (.inl n) with ⟨X, j⟩ | p <;> rw [hn] at hz
  · rcases z with y | f
    swap
    · exact hz.elim
    have hX : joinedSetoid A T (inr (inl n')) (remainingIncl k ((place c).symm X.1)) :=
      .trans _ _ _ (.symm _ _ h) (Quotient.exact (inl_injective (F.lineOf_eq_of_edge hn)))
    generalize ha : (place c).symm X.1 = a at hX
    rcases a with ⟨i, w⟩ | o
    swap
    · exact o.elim0
    have hXw : X.1 = inl (c.crossing ⟨i, w.1⟩, w.2) := by
      rw [← (place c).apply_symm_apply X.1, ha]
      rfl
    have hw := F.markLiesOn_hole_of_joined hX
    rcases hn' : F.mark (.inl n') with ⟨X', j'⟩ | p' <;> rw [hn'] at hw
    swap
    · exact hw.elim
    rcases hz with e | e <;> have e := hXw.symm.trans e
    · obtain rfl := inl_injective e
      exact hw
    · obtain rfl : y = D.edge (c.crossing ⟨i, w.1⟩, w.2) :=
        (D.edge_edge y).symm.trans (congrArg D.edge (inl_injective e).symm)
      rcases hw with e' | e'
      exacts [.inr (e'.trans (congrArg inl (D.edge_edge _).symm)), .inl e']
  · rcases z with y | f
    · exact hz.elim
    rcases hn' : F.mark (.inl n') with ⟨X', j'⟩ | p'
    · exact absurd (.trans _ _ _ h (Quotient.exact (inl_injective (F.lineOf_eq_of_edge hn'))))
        (F.not_joined_slot_of_circle hn ((place c).symm X'.1))
    obtain ⟨S, hS, hmem⟩ := F.mem_loop_of_circle hn
    obtain ⟨S', hS', hmem'⟩ := F.mem_loop_of_circle hn'
    have he : ∀ i x, (T i).edge ((T i).edge x) = x := fun i => (T i).edge_edge
    obtain rfl : S = S' := Subtype.ext (Finset.ext fun g =>
      (A.mem_loop_iff he S.2 hmem).trans (Iff.trans
        ⟨fun hg => Setoid.trans' _ (Setoid.symm' _ h) hg, fun hg => Setoid.trans' _ h hg⟩
        (A.mem_loop_iff he S'.2 hmem').symm))
    exact (hS'.symm.trans hS).trans hz

end FilledMarking

end Canon.LinkHomology.KhovanovRozansky
