/-
Split maps that take the points on the boundary straight.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Basic
import Canon.Lemmas.LowDimensionalTopology.Tower.LoopTracks

/-!
# Straight points on the boundary

Let a split map be taken relative to a first map that takes every edge of the boundary to an edge
of the target, and let the surface have at most one point on each of them.  The two segments at
such a point and the edge make a null closed walk with at most two crossings.  So there is a point
exactly when the edge is marked, and then a short walk in the marked surface leads from the marked
edge of the point to that edge, along which the point is moved to it.

## Main definitions

* `LowDimensionalTopology.Tower.straightBound`.

## Main results

* `PatternedComplex.Pattern.IsSplitMap.move_points`: points move along walks in the surface.
* `PatternedComplex.Pattern.IsRelativeSplitMap.exists_straight_lakes`: **straight points**.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*} {F : V → V → V → Prop} {X : V → V → Prop}

/-- The bound for moving the points on the boundary. -/
def straightBound (Φ : ℕ → ℕ) (B : ℕ) : ℕ :=
  20 * ((8 * B + 16) * (Φ (8 * B + 16) + 5 * (8 * B + 16) + 8))

/-- A walk off the surface and one crossing after it. -/
theorem length_cuts_concat {l : List V} {b a : V} (hl : IsFlat X l) (hb : l.getLast? = some b)
    (hba : X b a) : (cuts X (l ++ [a])).length = 1 := by
  obtain ⟨u, rfl⟩ := exists_eq_concat hb
  rw [show (u ++ [b]) ++ [a] = u ++ b :: [a] by simp, cuts_append, cuts_of_isFlat hl]
  simp [cuts, hba]

variable (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b) {Φ : ℕ → ℕ} (hmono : Monotone Φ)
  (hfill : ∀ {p q : V × V} {k k' : ℕ} {L R L' R' : List V}, SlideWalk F X p q k L R →
    SlideWalk F X p q k' L' R' → (∃ i, MovesWithin F i R R') →
    MovesWithin (offFaces F X) (Φ (k + k')) L L')
include hX hedge hmono hfill

/-- **A null path does not cross the surface once.** -/
theorem length_cuts_ne_one {A : ℕ} {w : List V} {a : V} (h : MovesWithin F A w [a]) :
    (cuts X w).length ≠ 1 := fun e => by
  obtain ⟨σ, hσ⟩ := ((reducible_of_movesWithin hX hmono hfill (List.isChain_singleton a)
    h).paired hX hedge).exists_chords hX hedge
  obtain ⟨h₁, -, h₂, -⟩ := hσ 0 (by omega)
  omega

/-- **The two crossings of a null path are joined in the surface.** -/
theorem exists_slideWalk_of_two {A : ℕ} {l l' : List V} {x y b a : V} (hl : IsFlat X l)
    (hl' : IsFlat X l') (hx : l.getLast? = some x) (hy : l'.head? = some y)
    (hb : l'.getLast? = some b) (hxy : X x y) (hba : X b a)
    (hw : MovesWithin F A (l ++ l' ++ [a]) [a]) :
    ∃ k L R, k ≤ A ∧ SlideWalk F X (x, y) (a, b) k L R ∧
      MovesWithin F (A * (Φ A + 5 * A + 6) + 5 * A + 7) (l ++ L) [a] := by
  obtain ⟨u, rfl⟩ := exists_eq_concat hx
  have e : (u ++ [x]) ++ l' ++ [a] = u ++ x :: l' ++ a :: [] := by simp
  rw [e] at hw
  have hcuts : cuts X (u ++ x :: l' ++ a :: []) = [(u ++ [x], y), (u ++ x :: l', a)] := by
    rw [cuts_node hl hxy hba hy hb, cuts_of_isFlat hl', cuts_of_isFlat (List.isChain_singleton a)]
    rfl
  obtain ⟨σ, hσ⟩ := ((reducible_of_movesWithin hX hmono hfill (List.isChain_singleton a)
    hw).paired hX hedge).exists_chords hX hedge
  rw [hcuts] at hσ
  obtain ⟨h₁, -, h₂, -, h₃⟩ := hσ 0 (by simp)
  have hs : σ 0 = 1 := by simp only [List.length_cons, List.length_nil] at h₁; omega
  rw [hs] at h₃
  obtain ⟨u', z, a', c, k, L, R, e₁, e₂, hk, hq, hj⟩ :=
    h₃ Nat.one_pos (u ++ [x], y) (u ++ x :: l', a) rfl rfl
  obtain ⟨rfl, rfl⟩ : u = u' ∧ x = a' := by simpa using List.append_inj' e₁ rfl
  obtain rfl : c = b := by
    obtain ⟨l₀, rfl⟩ := exists_eq_concat hb
    have e' : (u ++ x :: l₀) ++ [b] = z ++ [c] := by simpa using e₂
    simpa using (List.append_inj' e' rfl).2.symm
  obtain ⟨L₀, rfl⟩ := exists_eq_cons hq.ends.1
  refine ⟨k, _, R, hk, hq, ?_⟩
  have h₀ : MovesWithin F 1 (u ++ [x] ++ x :: L₀) (u ++ x :: L₀) :=
    MovesWithin.of_move (by simpa using PathMove.repeated (F := F) u L₀ x)
  have h := (h₀.trans hj).trans hw
  refine h.mono ?_
  simp only [List.length_cons, List.length_nil] at *
  omega

end LowDimensionalTopology.Tower

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {V : Type*} {F : V → V → V → Prop}
  {X : V → V → Prop} {pos : V → V → Prop} {B : ℕ}

/-- Tracks changed at both ends of a shortcut. -/
private theorem moves_retracked {B : ℕ} {S T S' T' m : List V} {a b c d : V}
    (hS : IsTrack F B S a c) (hT : IsTrack F B T b d) (hS' : S'.getLast? = some c)
    (hm : m.getLast? = some d) :
    MovesWithin F (4 * B + 2)
      ((S' ++ S.reverse) ++ (S ++ (m ++ T.reverse)) ++ (T ++ T'.reverse))
      (S' ++ (m ++ T'.reverse)) := by
  have h₁ := hS.moves_reverse_append.congr S' (m ++ T.reverse ++ (T ++ T'.reverse))
  have h₂ := (MovesWithin.repeat_join (F := F) hS' (m ++ T.reverse ++ (T ++ T'.reverse))).symm
  have h₃ := hT.moves_reverse_append.congr (S' ++ m) T'.reverse
  have h₄ := ((MovesWithin.repeat_join (F := F) hm T'.reverse).symm).append_left S'
  simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ h₂ h₃ h₄ ⊢
  exact (((h₁.trans h₂).trans h₃).trans h₄).mono (by omega)

/-- A point moved along the surface moves both its sides off it. -/
private theorem isShortcut_side {K : ℕ} (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b)
    (hrefl : ∀ a, F a a a) {f : C.Vertex → V} {r r' : Point P.count → V × V}
    {τ τ' : Point P.count → List V} (hr : ∀ p, X (r p).1 (r p).2)
    (hpt : ∀ p, IsShortcut F (IsSlide F X) Prod.fst K (τ p ++ (τ' p).reverse) (r p) (r' p))
    (u : P.SplitNode) :
    IsShortcut F (FlatStep F X) id (3 * K + 2)
      (sideTrack f r τ u ++ (sideTrack f r' τ' u).reverse) (sideValue f r u)
      (sideValue f r' u) := by
  rcases u with ⟨p, b⟩ | v
  · cases b
    · simpa [sideTrack, sideValue] using
        ((hpt p).first_side hX hrefl).mono (show K ≤ 3 * K + 2 by omega)
    · simpa [sideTrack, sideValue, List.append_assoc] using
        (hpt p).second_side hX hedge hrefl (hr p)
  · exact ⟨[f v], rfl, rfl, List.isChain_singleton _, by simp,
      (MovesWithin.of_move (show PathMove F [f v, f v] [f v] from .repeated [] [] _)).symm.mono
        (by omega)⟩

/-- **Points move along walks in the surface.** -/
theorem IsSplitMap.move_points {f : C.Vertex → V} {π : C.Vertex → C.Vertex → List V}
    {s : Point P.count → Bool} {r r' : Point P.count → V × V}
    {τ τ' : Point P.count → List V} {K : ℕ} (h : IsSplitMap F X pos f π B s r τ)
    (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b) (hrefl : ∀ a, F a a a)
    (hπ : ∀ a b, (π a b).getLast? = some (f b))
    (hcross : ∀ p, X (r' p).1 (r' p).2 ∧ pos (r' p).1 (r' p).2)
    (htrack : ∀ p, IsTrack F K (τ' p) (r' p).1 (f (pointVertex p)))
    (hpt : ∀ p, IsShortcut F (IsSlide F X) Prod.fst K (τ p ++ (τ' p).reverse) (r p) (r' p)) :
    IsSplitMap F X pos f π (6 * B + 6 * K + 14) s r' τ' := by
  refine ⟨hcross, fun p => (htrack p).mono (by omega), fun p q e => ?_, fun x => ?_⟩
  · have hp := (hpt p).reverse (fun _ _ e => hX.slide_symm e) hX.face_rev
    simp only [List.reverse_append, List.reverse_reverse] at hp
    exact (((hp.trans (h.surface p q e)).trans (hpt q)).moves
      (moves_retracked (h.track p) (h.track q) (htrack p).last (hπ _ _))).mono (by omega)
  · have hside := isShortcut_side (f := f) hX hedge hrefl (fun p => (h.cross p).1) hpt
    have hu := (hside (segTail s x)).reverse (fun _ _ e => hX.flatStep_symm e) hX.face_rev
    simp only [List.reverse_append, List.reverse_reverse] at hu
    have hlast : (sideTrack f r' τ' (segTail s x)).getLast? =
        some (f (P.nodeVertex (segTail s x))) := by
      rcases segTail s x with ⟨p, _ | _⟩ | v
      · exact (htrack p).last
      · show ((r' p).2 :: τ' p).getLast? = _
        rw [List.getLast?_cons, (htrack p).last]
        rfl
      · rfl
    exact (((hu.trans (h.segment x)).trans (hside (segHead s x))).moves
      (moves_retracked (h.isTrack_node hX hedge _) (h.isTrack_node hX hedge _) hlast (hπ _ _))).mono
        (by omega)

variable {f₀ f : C.Vertex → V} {π₀ π : C.Vertex → C.Vertex → List V} {θ : C.Vertex → List V}
  {s : Point P.count → Bool} {r : Point P.count → V × V} {τ : Point P.count → List V}
  (h : P.IsRelativeSplitMap F X pos f₀ π₀ B f π θ s r τ)
include h

/-- On the boundary the map is the first one. -/
theorem IsRelativeSplitMap.eq_base_of_lake {d : Fin C.size} (hd : C.kind d ≠ .glued)
    (hπ₀ : π₀ (C.vertexOf d) (C.vertexOf (C.flip d)) =
      [f₀ (C.vertexOf d), f₀ (C.vertexOf (C.flip d))]) :
    f (C.vertexOf d) = f₀ (C.vertexOf d) ∧
      f (C.vertexOf (C.flip d)) = f₀ (C.vertexOf (C.flip d)) ∧
      π (C.vertexOf d) (C.vertexOf (C.flip d)) =
        [f₀ (C.vertexOf d), f₀ (C.vertexOf (C.flip d))] := by
  have hπd := (h.boundary d hd).2.trans hπ₀
  have he := h.walkMap.ends (C.vertexOf d) (C.vertexOf (C.flip d))
  rw [hπd] at he
  exact ⟨by simpa using he.1.symm, by simpa using he.2.symm, hπd⟩

variable (hX : IsMarking F X) (hedge : ∀ a b, X a b → F a a b) (hrefl : ∀ a, F a a a)
include hX hedge hrefl

omit hX hedge hrefl in
/-- Without a point the edge of the boundary is a walk off the surface. -/
private theorem IsRelativeSplitMap.exists_walk_of_empty {d : Fin C.size}
    (hd : C.kind d ≠ .glued) (h₀ : P.count d = 0) {a b : V} (ha : f₀ (C.vertexOf d) = a)
    (hb : f₀ (C.vertexOf (C.flip d)) = b)
    (hπ₀ : π₀ (C.vertexOf d) (C.vertexOf (C.flip d)) = [a, b]) (hab : F a b a) :
    ∃ l, IsFlat X l ∧ l.getLast? = some b ∧ MovesWithin F (B + 4) (l ++ [a]) [a] := by
  obtain ⟨ha', hb', hπd⟩ := h.eq_base_of_lake hd (by rw [ha, hb]; exact hπ₀)
  obtain ⟨l, -, hl₁, hl, -, hmove⟩ := h.segment ⟨d, 0, Nat.succ_pos _⟩
  simp only [segTail, segHead, h₀, dif_pos, lt_irrefl, dite_false, sideTrack, sideValue, nodeVertex,
    Sum.elim_inr, id_eq, List.map_id_fun, hπd, ha, hb, ha', hb'] at hl₁ hmove
  refine ⟨l, hl.imp fun _ _ e => e.2, hl₁, ?_⟩
  have h₁ : MovesWithin F 1 [a, a, b, b, a] [a, b, b, a] :=
    MovesWithin.of_move (PathMove.repeated [] [b, b, a] a)
  have h₂ : MovesWithin F 1 [a, b, b, a] [a, b, a] :=
    MovesWithin.of_move (PathMove.repeated [a] [a] b)
  have h₃ : MovesWithin F 1 [a, b, a] [a, a] := MovesWithin.of_move (PathMove.face [] [] a b a hab)
  have h₄ : MovesWithin F 1 [a, a] [a] := MovesWithin.of_move (PathMove.repeated [] [] a)
  have := hmove.append_right [a]
  simp only [List.cons_append, List.nil_append, List.reverse_cons, List.reverse_nil] at this
  exact ((((this.trans h₁).trans h₂).trans h₃).trans h₄).mono (by omega)

omit hrefl in
/-- A point cuts the edge of the boundary in two walks off the surface. -/
private theorem IsRelativeSplitMap.exists_walks_of_point {p : Point P.count}
    (hp : C.kind p.1 ≠ .glued) (h₁ : P.count p.1 = 1) {a b : V}
    (ha : f₀ (C.vertexOf p.1) = a) (hb : f₀ (C.vertexOf (C.flip p.1)) = b)
    (hπ₀ : π₀ (C.vertexOf p.1) (C.vertexOf (C.flip p.1)) = [a, b]) (hab : F a b a) :
    ∃ l l', IsFlat X l ∧ IsFlat X l' ∧
      l.getLast? = some (if s p then (r p).1 else (r p).2) ∧
      l'.head? = some (if s p then (r p).2 else (r p).1) ∧ l'.getLast? = some b ∧
      MovesWithin F (8 * B + 16) (l ++ l' ++ [a]) [a] ∧
      MovesWithin F B l ([a, a] ++ (if s p then τ p else (r p).2 :: τ p).reverse) := by
  obtain ⟨ha', hb', hπd⟩ := h.eq_base_of_lake hp (by rw [ha, hb]; exact hπ₀)
  have htau := h.track p
  rw [show pointVertex p = C.vertexOf p.1 from rfl, ha', ha] at htau
  obtain ⟨d, i, hi⟩ := p
  simp only at hp h₁ ha hb hπd ha' hb' htau ⊢
  obtain rfl : i = 0 := by omega
  set p : Point P.count := ⟨d, 0, hi⟩
  obtain ⟨l, -, hl₁, hl, -, hmove⟩ := h.segment ⟨d, 0, Nat.succ_pos _⟩
  obtain ⟨l', hl₀', hl₁', hl', -, hmove'⟩ := h.segment ⟨d, 1, by omega⟩
  have e₀ : segTail s (⟨d, 0, Nat.succ_pos _⟩ : Place P.count) = .inr (C.vertexOf d) := dif_pos rfl
  have e₁ : segHead s (⟨d, 0, Nat.succ_pos _⟩ : Place P.count) = .inl (p, !s p) :=
    dif_pos (show 0 < P.count d by omega)
  have e₂ : segTail s (⟨d, 1, by omega⟩ : Place P.count) = .inl (p, s p) := dif_neg one_ne_zero
  have e₃ : segHead s (⟨d, 1, by omega⟩ : Place P.count) = .inr (C.vertexOf (C.flip d)) :=
    dif_neg (show ¬ 1 < P.count d by omega)
  have hnode : ∀ c, P.nodeVertex (.inl (p, c)) = C.vertexOf d := fun _ => rfl
  have hnode' : ∀ v, P.nodeVertex (.inr v) = v := fun _ => rfl
  simp only [e₀, e₁, hnode, hnode', h.walkMap.self] at hl₁ hmove
  simp only [e₂, e₃, hnode, hnode'] at hl₀' hl₁' hmove'
  simp only [List.map_id_fun, id_eq, sideTrack, sideValue, Sum.elim_inr, Sum.elim_inl, hπd, ha,
    hb, ha', hb'] at hl₁ hl₀' hl₁' hmove hmove'
  have hback : MovesWithin F (2 * B + 2) ((τ p).reverse ++ (r p).2 :: τ p) [a] := by
    obtain ⟨t, ht⟩ := exists_eq_cons htau.head
    have hstep := (IsWalkMap.track_step hX.isFaceRel (hedge _ _ (h.cross p).1)).1
    have g₁ : MovesWithin F 1 ((τ p).reverse ++ (r p).2 :: τ p)
        ((τ p).reverse ++ τ p) := by
      rw [ht]
      exact MovesWithin.of_move (by
        simpa using PathMove.face (F := F) t.reverse t _ _ _ hstep)
    exact (g₁.trans htau.moves_reverse_append).mono (by omega)
  refine ⟨l, l', hl.imp fun _ _ e => e.2, hl'.imp fun _ _ e => e.2, ?_, ?_, hl₁', ?_, ?_⟩
  · cases hs : s p <;> simpa [hs] using hl₁
  · cases hs : s p <;> simpa [hs] using hl₀'
  · have g₁ := (hmove.append_right l').trans (hmove'.append_left _)
    have g₂ : MovesWithin F 7 ([a, a, a] ++ [a, b, b, a]) [a] := by
      have r₁ : MovesWithin F 1 [a, a, a, a, b, b, a] [a, a, a, b, b, a] :=
        MovesWithin.of_move (PathMove.repeated [] [a, a, b, b, a] a)
      have r₂ : MovesWithin F 1 [a, a, a, b, b, a] [a, a, b, b, a] :=
        MovesWithin.of_move (PathMove.repeated [] [a, b, b, a] a)
      have r₃ : MovesWithin F 1 [a, a, b, b, a] [a, b, b, a] :=
        MovesWithin.of_move (PathMove.repeated [] [b, b, a] a)
      have r₄ : MovesWithin F 1 [a, b, b, a] [a, b, a] :=
        MovesWithin.of_move (PathMove.repeated [a] [a] b)
      have r₅ : MovesWithin F 1 [a, b, a] [a, a] :=
        MovesWithin.of_move (PathMove.face [] [] a b a hab)
      have r₆ : MovesWithin F 1 [a, a] [a] := MovesWithin.of_move (PathMove.repeated [] [] a)
      exact (((((r₁.trans r₂).trans r₃).trans r₄).trans r₅).trans r₆).mono (by omega)
    have g₃ := hback.congr [a, a] [a, b, b, a]
    have g := g₁.append_right [a]
    cases hs : s p <;> simp [hs] at g g₂ g₃ ⊢ <;>
      exact ((g.trans g₃).trans g₂).mono (by omega)
  · cases hs : s p <;> simpa [hs] using hmove

variable {Φ : ℕ → ℕ} (hmono : Monotone Φ)
  (hfill : ∀ {p q : V × V} {k k' : ℕ} {L R L' R' : List V}, SlideWalk F X p q k L R →
    SlideWalk F X p q k' L' R' → (∃ i, MovesWithin F i R R') →
    MovesWithin (offFaces F X) (Φ (k + k')) L L')
include hmono hfill

omit hrefl in
/-- **The edges of the boundary with a point are the marked ones.** -/
theorem IsRelativeSplitMap.count_eq_one_iff {d : Fin C.size} (hd : C.kind d ≠ .glued)
    (hcount : P.count d ≤ 1)
    (hπ₀ : π₀ (C.vertexOf d) (C.vertexOf (C.flip d)) =
      [f₀ (C.vertexOf d), f₀ (C.vertexOf (C.flip d))])
    (hab : F (f₀ (C.vertexOf d)) (f₀ (C.vertexOf (C.flip d))) (f₀ (C.vertexOf d))) :
    P.count d = 1 ↔ X (f₀ (C.vertexOf d)) (f₀ (C.vertexOf (C.flip d))) := by
  constructor
  · intro h₁
    by_contra hnot
    obtain ⟨l, l', hl, hl', hx, hy, hb, hw, -⟩ := h.exists_walks_of_point hX hedge
      (p := ⟨d, 0, by omega⟩) hd h₁ rfl rfl hπ₀ hab
    refine length_cuts_ne_one hX hedge hmono hfill hw ?_
    obtain ⟨u, rfl⟩ := exists_eq_concat hx
    obtain ⟨t, rfl⟩ := exists_eq_cons hy
    set x := if s ⟨d, 0, _⟩ then _ else _
    set y := if s ⟨d, 0, _⟩ then _ else _
    have hxy : X x y := by
      have := (h.cross ⟨d, 0, by omega⟩).1
      simp only [x, y]
      split_ifs
      exacts [this, hX.symm this]
    have hflat : IsFlat X ((y :: t) ++ [f₀ (C.vertexOf d)]) := by
      refine hl'.append (List.isChain_singleton _) fun c hc c' hc' => ?_
      rw [hb, Option.mem_def, Option.some.injEq] at hc
      rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hc'
      exact hc ▸ hc' ▸ fun e => hnot (hX.symm e)
    rw [show (u ++ [x]) ++ (y :: t) ++ [f₀ (C.vertexOf d)] =
        u ++ x :: y :: (t ++ [f₀ (C.vertexOf d)]) by simp, cuts_append, cuts_of_isFlat hl,
      cuts, if_pos hxy, cuts_of_isFlat (by simpa using hflat)]
    rfl
  · intro hXab
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hcount with h₀ | h₁
    · obtain ⟨l, hl, hb, hw⟩ := h.exists_walk_of_empty hd h₀ rfl rfl hπ₀ hab
      exact absurd (length_cuts_concat hl hb (hX.symm hXab))
        (length_cuts_ne_one hX hedge hmono hfill hw)
    · exact h₁

omit hrefl in
/-- **A point on the boundary moves to its edge along the surface.** -/
theorem IsRelativeSplitMap.exists_straight_point {p : Point P.count} (hp : C.kind p.1 ≠ .glued)
    (h₁ : P.count p.1 = 1) {a b : V} (ha : f₀ (C.vertexOf p.1) = a)
    (hb : f₀ (C.vertexOf (C.flip p.1)) = b)
    (hπ₀ : π₀ (C.vertexOf p.1) (C.vertexOf (C.flip p.1)) = [a, b]) (hab : X a b)
    (hside : ∀ p q, IsSlide F X p q → (pos p.1 p.2 ↔ pos q.1 q.2)) :
    X (if s p then (a, b) else (b, a)).1 (if s p then (a, b) else (b, a)).2 ∧
      pos (if s p then (a, b) else (b, a)).1 (if s p then (a, b) else (b, a)).2 ∧
      IsShortcut F (IsSlide F X) Prod.fst
        ((8 * B + 16) * (Φ (8 * B + 16) + 5 * (8 * B + 16) + 8) + 8 * (8 * B + 16))
        (τ p ++ [(if s p then (a, b) else (b, a)).1, a].reverse) (r p)
        (if s p then (a, b) else (b, a)) := by
  have haba := (IsWalkMap.track_step hX.isFaceRel (hedge a b hab)).1
  obtain ⟨l, l', hl, hl', hx, hy, hlb, hw, hlmove⟩ :=
    h.exists_walks_of_point hX hedge hp h₁ ha hb hπ₀ haba
  obtain ⟨hXr, hpr⟩ := h.cross p
  have htau := h.track p
  rw [show pointVertex p = C.vertexOf p.1 from rfl,
    (h.eq_base_of_lake hp (by rw [ha, hb]; exact hπ₀)).1, ha] at htau
  set A := 8 * B + 16 with hA
  have hT : A * (Φ A + 5 * A + 8) = A * (Φ A + 5 * A + 6) + 2 * A := by ring
  -- the left side of the walk is the track of the first end
  have key : ∀ {T : List V} {x : V} {L : List V}, IsTrack F (B + 1) T x a →
      MovesWithin F B l ([a, a] ++ T.reverse) → L.head? = some x →
      MovesWithin F (A * (Φ A + 5 * A + 6) + 5 * A + 7) (l ++ L) [a] →
      MovesWithin F (A * (Φ A + 5 * A + 6) + 6 * A + 4) L T := by
    intro T x L hT' hl hLx hj
    obtain ⟨L₀, rfl⟩ := exists_eq_cons hLx
    obtain ⟨t, ht⟩ := exists_eq_cons hT'.reverse.head
    have g₁ : MovesWithin F 2 (T.reverse ++ x :: L₀) ([a, a] ++ T.reverse ++ x :: L₀) := by
      rw [ht]
      have r₁ : MovesWithin F 1 (a :: (t ++ x :: L₀)) (a :: a :: (t ++ x :: L₀)) :=
        (MovesWithin.of_move (PathMove.repeated [] _ a)).symm
      have r₂ : MovesWithin F 1 (a :: a :: (t ++ x :: L₀)) (a :: a :: a :: (t ++ x :: L₀)) :=
        (MovesWithin.of_move (PathMove.repeated [] _ a)).symm
      simpa using r₁.trans r₂
    have g₂ := ((g₁.trans (hl.symm.append_right (x :: L₀))).trans hj).append_left T
    have g₃ : MovesWithin F (2 * (B + 1) + 1) (x :: L₀) (T ++ (T.reverse ++ x :: L₀)) := by
      have r₁ := hT'.moves_append_reverse.symm.append_right (x :: L₀)
      have r₂ : MovesWithin F 1 (x :: L₀) (x :: x :: L₀) :=
        (MovesWithin.of_move (PathMove.repeated [] L₀ x)).symm
      exact ((r₂.trans (by simpa using r₁)).mono (by omega))
    have g₄ := (MovesWithin.repeat_last (F := F) hT'.last).symm
    exact ((g₃.trans g₂).trans g₄).mono (by omega)
  cases hs : s p
  · simp only [hs, Bool.false_eq_true, if_false] at hx hy hlmove ⊢
    obtain ⟨k, L, R, hk, hq, hj⟩ := exists_slideWalk_of_two hX hedge hmono hfill hl hl' hx hy
      hlb (hX.symm hXr) (hX.symm hab) hw
    have hq' := hq.swap hX
    obtain ⟨m, hm₀, hm₁, hm, hmlen, hmL, -⟩ := hq'.exists_chain
    simp only [Prod.swap_prod_mk] at hq' hm₀ hm₁
    refine ⟨hX.symm hab, ((hq'.side_iff hside).1 hpr), m, hm₀, hm₁, hm, by omega, ?_⟩
    rw [hmL]
    obtain ⟨t, ht⟩ := exists_eq_cons htau.head
    have hstep := (IsWalkMap.track_step hX.isFaceRel (hedge _ _ hXr)).1
    have htr : IsTrack F (B + 1) ((r p).2 :: τ p) (r p).2 a := by
      refine ⟨rfl, by rw [List.getLast?_cons, htau.last]; rfl, List.isChain_cons.2
        ⟨fun z hz => ?_, htau.chain⟩, Nat.succ_le_succ htau.length_le⟩
      rw [htau.head, Option.mem_def, Option.some.injEq] at hz
      exact hz ▸ (IsWalkMap.track_step hX.isFaceRel (hedge _ _ hXr)).symm
    have g₁ := hq'.moves_left hX hedge
    have g₂ := (key htr hlmove hq.ends.1 hj).congr [(r p).1] [b]
    have g₃ : MovesWithin F 3 ((r p).1 :: (r p).2 :: τ p ++ [b]) (τ p ++ [b, a].reverse) := by
      rw [ht]
      have r₁ : MovesWithin F 1 ((r p).1 :: (r p).2 :: (r p).1 :: t ++ [b])
          ((r p).1 :: (r p).1 :: t ++ [b]) :=
        MovesWithin.of_move (PathMove.face [] (t ++ [b]) _ _ _ hstep)
      have r₂ : MovesWithin F 1 ((r p).1 :: (r p).1 :: t ++ [b]) ((r p).1 :: t ++ [b]) :=
        MovesWithin.of_move (PathMove.repeated [] (t ++ [b]) _)
      have r₃ : MovesWithin F 1 ((r p).1 :: t ++ [b]) ((r p).1 :: t ++ [a, b]) :=
        MovesWithin.repeat_join (by rw [← ht]; exact htau.last) [b]
      simpa using (r₁.trans r₂).trans r₃
    simp only [List.cons_append, List.nil_append] at g₁ g₂ g₃ ⊢
    exact ((g₁.trans g₂).trans g₃).mono (by omega)
  · simp only [hs, if_true] at hx hy hlmove ⊢
    obtain ⟨k, L, R, hk, hq, hj⟩ := exists_slideWalk_of_two hX hedge hmono hfill hl hl' hx hy
      hlb hXr (hX.symm hab) hw
    obtain ⟨m, hm₀, hm₁, hm, hmlen, hmL, -⟩ := hq.exists_chain
    refine ⟨hab, ((hq.side_iff hside).1 hpr), m, hm₀, hm₁, hm, by omega, ?_⟩
    rw [hmL]
    have g₁ := key (htau.mono (Nat.le_succ B)) hlmove hq.ends.1 hj
    have g₂ := MovesWithin.repeat_last (F := F) htau.last
    have g₃ : MovesWithin F 1 (τ p ++ [a]) (τ p ++ [a, a]) :=
      MovesWithin.repeat_join htau.last [a]
    exact ((g₁.trans g₂).trans g₃).mono (by omega)

/-- **Straight points on the boundary.**  With at most one point on every edge of the boundary
there is one exactly when the edge is marked, and the points may be taken to their edges. -/
theorem IsRelativeSplitMap.exists_straight_lakes
    (hside : ∀ p q, IsSlide F X p q → (pos p.1 p.2 ↔ pos q.1 q.2))
    (hlake : ∀ d, C.kind d ≠ .glued → P.count d ≤ 1 ∧
      π₀ (C.vertexOf d) (C.vertexOf (C.flip d)) =
        [f₀ (C.vertexOf d), f₀ (C.vertexOf (C.flip d))]) :
    ∃ r' τ', P.IsRelativeSplitMap F X pos f₀ π₀ (straightBound Φ B) f π θ s r' τ' ∧
      (∀ d, C.kind d ≠ .glued →
        (P.count d = 1 ↔ X (f₀ (C.vertexOf d)) (f₀ (C.vertexOf (C.flip d))))) ∧
      ∀ p : Point P.count, C.kind p.1 ≠ .glued →
        let a := f₀ (C.vertexOf p.1)
        let b := f₀ (C.vertexOf (C.flip p.1))
        r' p = (if s p then (a, b) else (b, a)) ∧ τ' p = [(r' p).1, a] := by
  classical
  have hiff : ∀ d, C.kind d ≠ .glued →
      (P.count d = 1 ↔ X (f₀ (C.vertexOf d)) (f₀ (C.vertexOf (C.flip d)))) := by
    intro d hd
    obtain ⟨hle, hπd⟩ := hlake d hd
    obtain ⟨ha', hb', hπ'⟩ := h.eq_base_of_lake hd hπd
    refine h.count_eq_one_iff hX hedge hmono hfill hd hle hπd ?_
    have hc := (h.walkMap.walk _ _ ⟨d, vertexOf_mem_cellVertices (Setoid.refl' C.cellSetoid d),
      vertexOf_mem_cellVertices (Setoid.refl' C.cellSetoid d),
      vertexOf_flip_mem_cellVertices (Setoid.refl' C.cellSetoid d)⟩).1
    rw [hπ', List.isChain_pair] at hc
    exact (IsWalkMap.track_step hX.isFaceRel hc).1
  let edge : Point P.count → V × V := fun p =>
    if s p then (f₀ (C.vertexOf p.1), f₀ (C.vertexOf (C.flip p.1)))
    else (f₀ (C.vertexOf (C.flip p.1)), f₀ (C.vertexOf p.1))
  let r' : Point P.count → V × V := fun p => if C.kind p.1 ≠ .glued then edge p else r p
  let τ' : Point P.count → List V := fun p =>
    if C.kind p.1 ≠ .glued then [(edge p).1, f₀ (C.vertexOf p.1)] else τ p
  set A := 8 * B + 16 with hA
  set K := A * (Φ A + 5 * A + 8) + 8 * A with hK
  have hone : ∀ p : Point P.count, C.kind p.1 ≠ .glued → P.count p.1 = 1 := fun p hp =>
    le_antisymm (hlake _ hp).1 (by have := p.2.2; omega)
  have hBK : 2 * B + 2 ≤ K := by omega
  have hpt : ∀ p, (X (r' p).1 (r' p).2 ∧ pos (r' p).1 (r' p).2) ∧
      IsTrack F K (τ' p) (r' p).1 (f (pointVertex p)) ∧
      IsShortcut F (IsSlide F X) Prod.fst K (τ p ++ (τ' p).reverse) (r p) (r' p) := by
    intro p
    by_cases hp : C.kind p.1 ≠ .glued
    · obtain ⟨-, hπd⟩ := hlake _ hp
      have hXab := (hiff _ hp).1 (hone p hp)
      obtain ⟨h₁, h₂, h₃⟩ := h.exists_straight_point hX hedge hmono hfill hp (hone p hp)
        rfl rfl hπd hXab hside
      have e₁ : r' p = edge p := if_pos hp
      have e₂ : τ' p = [(edge p).1, f₀ (C.vertexOf p.1)] := if_pos hp
      rw [e₁, e₂, show pointVertex p = C.vertexOf p.1 from rfl,
        (h.eq_base_of_lake hp hπd).1]
      refine ⟨⟨h₁, h₂⟩, ⟨rfl, rfl, List.isChain_pair.2 ?_, by simp; omega⟩, h₃⟩
      have hstep := IsWalkMap.track_step hX.isFaceRel (hedge _ _ hXab)
      cases hs : s p
      · simpa [edge, hs] using hstep.symm
      · simpa [edge, hs] using hrefl (f₀ (C.vertexOf p.1))
    · rw [show r' p = r p from if_neg hp, show τ' p = τ p from if_neg hp]
      refine ⟨h.cross p, (h.track p).mono (by omega), [r p], rfl, rfl, List.isChain_singleton _,
        by simp; omega, ?_⟩
      exact (h.track p).moves_append_reverse.symm.mono (by omega)
  have hb : 6 * B + 6 * K + 14 ≤ straightBound Φ B := by
    have : 8 * A ≤ A * (Φ A + 5 * A + 8) :=
      (Nat.mul_comm 8 A).trans_le (Nat.mul_le_mul_left _ (by omega))
    simp only [straightBound, ← hA]
    omega
  have hm := IsSplitMap.move_points h.toIsSplitMap hX hedge hrefl
    (fun a b => (h.walkMap.ends a b).2) (fun p => (hpt p).1) (fun p => (hpt p).2.1)
    fun p => (hpt p).2.2
  refine ⟨r', τ', ⟨hm.mono hb, ?_, h.reverse, fun a => (h.track_base a).mono (by omega),
    h.homotopic, h.boundary⟩, hiff, fun p hp => ?_⟩
  · exact ⟨h.walkMap.self, h.walkMap.ends,
      fun a b e => ⟨(h.walkMap.walk a b e).1, (h.walkMap.walk a b e).2.trans (by omega)⟩,
      fun a b c e => (h.walkMap.face a b c e).mono (by omega)⟩
  · exact ⟨if_pos hp, (if_pos hp).trans (by rw [show r' p = edge p from if_pos hp])⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
