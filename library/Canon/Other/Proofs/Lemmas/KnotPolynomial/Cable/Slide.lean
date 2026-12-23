import Canon.Other.Proofs.Lemmas.KnotPolynomial.TangleStateSum.BoxStraighten
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Cable.StrandPair

/-!
# Sliding a cup along the cable of a cut knot diagram

A cup at the top of the box in the cable of a cut knot diagram doubles two parallels back. The
crossings on them can be made straight two at a time along the tour, and what remains is the cable
with two parallels fewer, with the cup at the bottom of the box.
-/

noncomputable section

namespace Canon

open Finset CategoryTheory PlanarMatching

attribute [local instance] Classical.propDecidable

namespace PlanarMatching

variable {n m : ℕ}

/-- A cup on top of a matching closes no loop. -/
theorem comp_cupAt (D : PlanarMatching m n) (p : Fin (n + 1)) :
    D.comp (cupAt p) = (insertCap p D.reflect).reflect ∧ D.loopCount (cupAt p) = 0 := by
  obtain ⟨h₁, h₂⟩ := capAt_comp p D.reflect
  constructor
  · rw [← h₁, reflect_comp, reflect_reflect, cupAt]
  · have := loopCount_reflect (capAt p) D.reflect
    rw [h₂, reflect_reflect] at this
    exact this

theorem comp_cupAt_partner_pair (D : PlanarMatching m n) (p : Fin (n + 1)) (e : Fin 2) :
    (D.comp (cupAt p)).partner (.inr (skipEquiv p (.inl e))) =
      .inr (skipEquiv p (.inl e.rev)) := by
  simp [(comp_cupAt D p).1, insertCap_partner_inl]

theorem comp_cupAt_partner_map (D : PlanarMatching m n) (p : Fin (n + 1)) (x : Fin m ⊕ Fin n) :
    (D.comp (cupAt p)).partner (x.map id fun j => skipEquiv p (.inr j)) =
      (D.partner x).map id fun j => skipEquiv p (.inr j) := by
  have e : ∀ z : Fin m ⊕ Fin n, insertCapEquiv p (.inr z.swap) =
      (z.map id fun j => skipEquiv p (.inr j)).swap := by
    rintro (z | z) <;> rfl
  rw [(comp_cupAt D p).1, reflect_partner, ← e, insertCap_partner]
  simp [e]

end PlanarMatching

namespace CutDiagram

variable (K : CutDiagram) {n : ℕ} (p : Fin (n + 1)) {R : Type*} [CommRing R] {a b d : R}

/-- The crossings on the pair up to a time of the tour. -/
def visited (t : ℕ) : Finset (Fin K.numCrossings × Fin (n + 2) × Fin (n + 2)) :=
  univ.filter fun x => ∃ t' < t, ∃ r, K.tour t' = .inl (x.1, r) ∧
    IsPairPos p ((gridPos r).symm x.2).1

/-- The crossings on the pair at one visit before a given depth. -/
def visitPart (c : Fin K.numCrossings) (r : Fin 4) (j : ℕ) :
    Finset (Fin K.numCrossings × Fin (n + 2) × Fin (n + 2)) :=
  univ.filter fun x =>
    x.1 = c ∧ IsPairPos p ((gridPos r).symm x.2).1 ∧ (((gridPos r).symm x.2).2 : ℕ) < j

theorem mem_visited {t : ℕ} {c : Fin K.numCrossings} {ab : Fin (n + 2) × Fin (n + 2)} :
    (c, ab) ∈ K.visited p t ↔
      ∃ t' < t, ∃ r, K.tour t' = .inl (c, r) ∧ IsPairPos p ((gridPos r).symm ab).1 := by
  simp [visited]

theorem visited_succ {t : ℕ} {c : Fin K.numCrossings} {r : Fin 4}
    (hx : K.tour t = .inl (c, r)) :
    K.visited p (t + 1) = K.visited p t ∪ K.visitPart p c r (n + 2) := by
  ext ⟨c', ab⟩
  simp only [mem_union, mem_visited, visitPart, mem_filter, mem_univ, true_and, Fin.is_lt, and_true]
  constructor
  · rintro ⟨t', ht', r', h, hp⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht' with h' | rfl
    · exact .inl ⟨t', h', r', h, hp⟩
    · rw [hx] at h
      cases h
      exact .inr ⟨rfl, hp⟩
  · rintro (⟨t', ht', r', h, hp⟩ | ⟨rfl, hp⟩)
    · exact ⟨t', by omega, r', h, hp⟩
    · exact ⟨t, by omega, r, hx, hp⟩

theorem visitPart_succ (c : Fin K.numCrossings) (r : Fin 4) (j : Fin (n + 2)) :
    K.visitPart p c r (j + 1) = insert (c, gridPos r (p.castSucc, j))
      (insert (c, gridPos r (p.succ, j)) (K.visitPart p c r j)) := by
  ext ⟨c', ab⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := (gridPos r).surjective ab
  simp only [visitPart, mem_insert, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply,
    Prod.mk.injEq]
  constructor
  · rintro ⟨rfl, hp, hk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
    · exact .inr (.inr ⟨rfl, hp, h⟩)
    · rcases hp with hp | hp
      · exact .inl ⟨rfl, by rw [show i = p.castSucc from Fin.ext hp, Fin.ext h]⟩
      · exact .inr (.inl ⟨rfl, by rw [show i = p.succ from Fin.ext hp, Fin.ext h]⟩)
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, hp, h⟩)
    · cases (gridPos r).injective h
      exact ⟨rfl, .inl rfl, by omega⟩
    · cases (gridPos r).injective h
      exact ⟨rfl, .inr rfl, by omega⟩
    · exact ⟨rfl, hp, by omega⟩

/-- Whether a crossing of the pair at one visit was met before does not depend on the parallel. -/
theorem visited_congr {t : ℕ} (ht : t < K.tourLength) {c : Fin K.numCrossings} {r : Fin 4}
    (hx : K.tour t = .inl (c, r)) (i i' j : Fin (n + 2))
    (h : (c, gridPos r (i, j)) ∈ K.visited p t) : (c, gridPos r (i', j)) ∈ K.visited p t := by
  obtain ⟨t', ht', r', hr', hp⟩ := (K.mem_visited p).1 h
  refine (K.mem_visited p).2 ⟨t', ht', r', hr', ?_⟩
  rcases BoxSum.four_slots r r' with rfl | rfl | rfl | rfl
  · exact absurd (K.tour_injective (by omega) ht.le (hr'.trans hx.symm)) (by omega)
  · have e : ∀ i : Fin (n + 2), gridPos r (i, j) = gridPos (r + 1) (j, i.rev) := fun i => by
      rw [gridPos_add_one, Fin.rev_rev]
    rw [e, Equiv.symm_apply_apply] at hp ⊢
    exact hp
  · exact absurd (hr'.trans (by rw [hx]; rfl)) (K.tour_ne_straight ht (by omega))
  · have e : ∀ i : Fin (n + 2), gridPos r (i, j) = gridPos (r + 3) (j.rev, i) := fun i => by
      rw [gridPos_add_three, Fin.rev_rev]
    rw [e, Equiv.symm_apply_apply] at hp ⊢
    exact hp

theorem visited_eq : K.visited p K.tourLength = K.pairCrossings p := by
  ext ⟨c, ab⟩
  rw [mem_visited]
  constructor
  · rintro ⟨t, ht, r, hr, hp⟩
    obtain ⟨⟨i, k⟩, rfl⟩ := (gridPos r).surjective ab
    rw [Equiv.symm_apply_apply] at hp
    rw [mem_pairCrossings, ← hr, K.pairAt_tour p ht.le]
    exact .inl hp
  · intro h
    have line : ∀ r i k, gridPos r (i, k) = ab → IsPairPos (K.pairAt p (.inl (c, r))) i →
        ∃ t < K.tourLength, ∃ r, K.tour t = .inl (c, r) ∧ IsPairPos p ((gridPos r).symm ab).1 := by
      intro r i k hab hp
      by_cases hs : K.side (.inl (c, r))
      · obtain ⟨t, ht, hr⟩ := hs
        have htl : t < K.tourLength := ht.lt_of_ne fun e => by simp [e, K.tour_tourLength] at hr
        refine ⟨t, htl, r, hr, ?_⟩
        rw [← hr, K.pairAt_tour p ht] at hp
        rwa [← hab, Equiv.symm_apply_apply]
      · obtain ⟨t, ht, hr⟩ := (K.side_straight (c, r)).2 hs
        have htl : t < K.tourLength := ht.lt_of_ne fun e => by simp [e, K.tour_tourLength] at hr
        have hq : K.pairAt p (.inl (c, r)) = p.rev := by simp [pairAt, hs]
        refine ⟨t, htl, r + 2, hr, ?_⟩
        rw [hq] at hp
        rw [← hab, show gridPos r (i, k) = gridPos (r + 2) (i.rev, k.rev) by
          rw [gridPos_add_two, Fin.rev_rev, Fin.rev_rev], Equiv.symm_apply_apply]
        rwa [← Fin.rev_rev i, isPairPos_rev] at hp
    obtain ⟨⟨i, k⟩, rfl⟩ := (gridPos (0 : Fin 4)).surjective ab
    rcases (K.mem_pairCrossings p c 0 i k).1 h with h | h
    · exact line 0 i k rfl h
    · exact line (0 + 1) k i.rev (by rw [gridPos_add_one, Fin.rev_rev]) h

/-- A cup at the top of the box makes the crossings on its two parallels straight. -/
theorem boxSum_pairCrossings (hab : a * b = 1) (hd : d + a ^ 2 + b ^ 2 = 0)
    (D : PlanarMatching (n + 2) n) :
    BoxSum.boxSum a b d (K.cableEdge (n + 2)) ∅ id (D.comp (cupAt p)).partner =
      BoxSum.boxSum a b d (K.cableEdge (n + 2)) (K.pairCrossings p) id
        (D.comp (cupAt p)).partner := by
  set π := (D.comp (cupAt p)).partner
  set f := K.cableEdge (n + 2)
  have hπp : π (.inr p.castSucc) = .inr p.succ := by
    have := comp_cupAt_partner_pair D p 0
    rwa [show skipEquiv p (.inl 0) = p.castSucc from Fin.ext (by simp),
      show skipEquiv p (.inl (Fin.rev 0)) = p.succ from Fin.ext (by simp)] at this
  suffices h : ∀ t ≤ K.tourLength,
      BoxSum.boxSum a b d f (K.visited p t) id π = BoxSum.boxSum a b d f ∅ id π by
    rw [← h _ le_rfl, K.visited_eq p]
  intro t ht
  induction t with
  | zero => congr 1; simp [visited]
  | succ t ih =>
    obtain ⟨⟨c, r⟩, hx⟩ := K.tour_eq_inl (t := t) ht
    have key : ∀ j ≤ n + 2, BoxSum.boxSum a b d f (K.visited p t ∪ K.visitPart p c r j) id π =
        BoxSum.boxSum a b d f ∅ id π := by
      intro j hj
      induction j with
      | zero => rw [← ih (by omega)]; congr 1; simp [visitPart]
      | succ j ihj =>
        rw [← ihj (by omega)]
        let j' : Fin (n + 2) := ⟨j, by omega⟩
        set S := K.visited p t ∪ K.visitPart p c r j with hS
        set x := (c, gridPos r (p.castSucc, j'))
        set x' := (c, gridPos r (p.succ, j'))
        have hnew : K.visited p t ∪ K.visitPart p c r (j + 1) = insert x (insert x' S) := by
          rw [show j = (j' : ℕ) from rfl, visitPart_succ]
          simp [S, x, x', union_insert]
          rfl
        rw [hnew]
        have hnotPart : ∀ i, (c, gridPos r (i, j')) ∉ K.visitPart p c r j := fun i => by
          simp [visitPart, j']
        by_cases hmem : x ∈ K.visited p t
        · have hmem' : x' ∈ S := mem_union_left _ (K.visited_congr p ht hx _ _ _ hmem)
          rw [insert_eq_of_mem hmem', insert_eq_of_mem (mem_union_left _ hmem)]
        have hx0 : x ∉ S := by simp [S, hmem, x, hnotPart]
        have hx1 : x' ∉ S := by
          simp only [S, mem_union, x', hnotPart, or_false]
          exact fun h => hmem (K.visited_congr p ht hx _ _ _ h)
        have hstart : ∀ i, IsPairPos p i → BoxSum.through f S id π (.inr (.inr i))
            (.inl (.inl ((c, gridPos r (i, j')), r))) := by
          intro i hi
          refine .trans _ _ _ (K.through_tour i (t := t) (by omega) fun t' ht' c' r' h k => ?_) ?_
          · exact mem_union_left _ ((K.mem_visited p).2 ⟨t', ht', r', h, by simp [hi]⟩)
          · rw [hx]
            refine K.through_slot c r i j' fun k hk => mem_union_right _ ?_
            simp only [visitPart, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply]
            exact ⟨hi, hk⟩
        refine (BoxSum.boxSum_straighten hab hd K.cableStep_involutive K.cableStep_ne
          (fun _ => rfl) (fun e => e.elim) (D.comp (cupAt p)).partner_involutive
          (D.comp (cupAt p)).partner_ne (fun e => ?_) hx0 hx1 r ?_ ?_).symm
        · have := congrArg Prod.fst ((gridPos r).injective (congrArg Prod.snd e))
          simp [Fin.ext_iff] at this
        · refine .trans _ _ _ (.symm _ _ (hstart _ (.inl rfl)))
            (.trans _ _ _ (.rel _ _ (.inr ?_)) (hstart _ (.inr rfl)))
          simp [π, hπp]
        · refine .rel _ _ (.inl ?_)
          have h1 := K.cableStep_inner (N := n + 2) c (r + 1) j' p.succ.rev p.castSucc.rev
            (by simp [Fin.val_rev]; omega)
          simp only [gridPos_add_one, Fin.rev_rev,
            show r + 1 + 2 = r + 3 by rw [add_assoc]; rfl] at h1
          exact h1
    rw [K.visited_succ p hx]
    exact key _ le_rfl

/-- The slots of the smaller cable among those of the larger, with all ends of the larger box. -/
def keepPoint : (((Fin K.numCrossings × Fin n × Fin n) × Fin 4) ⊕ Empty) ⊕
    (Fin (n + 2) ⊕ Fin (n + 2)) → K.CablePoint (n + 2) :=
  Sum.map (Sum.map (Prod.map (K.keep p) id) id) id

/-- The points of the smaller cable, the ends of the box skipping the pair. -/
def liftPoint : K.CablePoint n →
    (((Fin K.numCrossings × Fin n × Fin n) × Fin 4) ⊕ Empty) ⊕ (Fin (n + 2) ⊕ Fin (n + 2)) :=
  Sum.map id (Sum.map (fun k => skipEquiv p (.inr k)) fun k => skipEquiv p (.inr k))

theorem keepPoint_injective : Function.Injective (K.keepPoint (n := n) p) :=
  (((K.keep_injective p).prodMap Function.injective_id).sumMap Function.injective_id).sumMap
    Function.injective_id

theorem liftPoint_injective : Function.Injective (K.liftPoint (n := n) p) :=
  Function.injective_id.sumMap
    ((skipEquiv_inr_injective p).sumMap (skipEquiv_inr_injective p))

/-- Points of the cable joined by edges and by passing straight through the crossings on the
pair. -/
abbrev pairThrough : Setoid (K.CablePoint (n + 2)) :=
  K.cableThrough (K.pairCrossings p) id

theorem through_end {i : Fin (n + 2)} (hi : IsPairPos p i) {t : ℕ} (ht : t ≤ K.tourLength) :
    K.pairThrough p (.inr (.inr i)) (K.port (K.tour t) i) :=
  K.through_tour i ht fun t' ht' c r h k => (K.mem_pairCrossings p c r i k).2 (.inl (by
    rw [← h, K.pairAt_tour p (by omega)]; exact hi))

theorem through_port_keep (x : (Fin K.numCrossings × Fin 4) ⊕ Fin 2) (P : Fin n) :
    K.pairThrough p (K.port x (skipEquiv (K.pairAt p x) (.inr P)))
      (K.keepPoint p (K.liftPoint p (K.port x P))) := by
  rcases x with ⟨c, s⟩ | e
  · simp only [port, liftPoint, keepPoint, Sum.map_inl, Prod.map_apply, id_eq, keep_gridPos]
    refine K.through_segment c s _ _ _ (by simp) fun k _ hk => ?_
    refine (K.mem_pairCrossings p c s _ k).2 (.inr ?_)
    simp only [Fin.lt_def, skipEquiv_inr] at hk
    simp only [IsPairPos]
    split_ifs at hk <;> omega
  · match e with
    | 0 =>
      simp only [port, K.pairAt_inr_zero, liftPoint, keepPoint]
      exact .refl _
    | 1 =>
      simp only [port, K.pairAt_inr_one, liftPoint, keepPoint,
        show (1 : Fin 2) ≠ 0 from Fin.one_pos'.ne',
        if_false, Sum.map_inr, id_eq]
      rw [← skipEquiv_rev_inr, Fin.rev_rev]

theorem through_step (z : K.CablePoint n) :
    K.pairThrough p (K.keepPoint p (K.liftPoint p z))
      (K.keepPoint p (K.liftPoint p (K.cableStep n z))) := by
  rcases K.cases_cablePoint z with ⟨x, P, rfl⟩ | ⟨c, s, P, J, J', h, rfl⟩
  · rw [K.cableStep_port]
    refine .trans _ _ _ (.symm _ _ (K.through_port_keep p x P))
      (.trans _ _ _ (.rel _ _ (.inl ?_)) (K.through_port_keep p (K.edge x) P.rev))
    rw [cableEdge_apply, K.cableStep_port, K.pairAt_edge, skipEquiv_rev_inr]
  · rw [K.cableStep_inner c s P J J' h]
    simp only [liftPoint, keepPoint, Sum.map_inl, Prod.map_apply, id_eq, keep_gridPos]
    set q := K.pairAt p (.inl (c, s + 1))
    set a := skipEquiv (K.pairAt p (.inl (c, s))) (.inr P)
    set k₀ := skipEquiv q (.inr J) with hk₀
    set k₁ := skipEquiv q (.inr J') with hk₁
    have hv₀ : (k₀ : ℕ) = if (J : ℕ) < q then (J : ℕ) else J + 2 := skipEquiv_inr q J
    have hv₁ : (k₁ : ℕ) = if (J' : ℕ) < q then (J' : ℕ) else J' + 2 := skipEquiv_inr q J'
    have hlt : (k₀ : ℕ) + 1 ≤ k₁ := by rw [hv₀, hv₁]; split_ifs <;> omega
    let b₀ : Fin (n + 2) := ⟨k₀ + 1, by omega⟩
    refine .symm _ _ (.trans _ _ _ (.rel _ _ (.inl ?_)) (K.through_segment c s a b₀ k₁
      (by simp only [Fin.le_def, b₀]; omega) fun k hk hk' => ?_))
    · rw [cableEdge_apply, K.cableStep_inner' c s a k₀ b₀ rfl]
    · refine (K.mem_pairCrossings p c s a k).2 (.inr ?_)
      simp only [Fin.le_def, Fin.lt_def, b₀] at hk hk'
      simp only [IsPairPos]
      split_ifs at hv₀ hv₁ <;> omega

theorem exists_through_keepPoint (x : K.CablePoint (n + 2)) :
    ∃ y, K.pairThrough p x (K.keepPoint p y) := by
  rcases x with (⟨⟨c, ab⟩, s⟩ | e) | v
  · by_cases hT : (c, ab) ∈ K.pairCrossings p
    swap
    · obtain ⟨y, hy⟩ := (K.notMem_pairCrossings_iff p _).1 hT
      exact ⟨.inl (.inl (y, s)), by
        simp only [keepPoint, Sum.map_inl, Prod.map_apply, id_eq, hy]; exact .refl _⟩
    obtain ⟨⟨i, k⟩, rfl⟩ := (gridPos s).surjective ab
    by_cases hi : IsPairPos (K.pairAt p (.inl (c, s))) i
    · -- on the pair, along the tour
      have line : ∀ r i k, K.side (.inl (c, r)) → IsPairPos (K.pairAt p (.inl (c, r))) i →
          ∃ y, K.pairThrough p (.inl (.inl ((c, gridPos r (i, k)), r))) (K.keepPoint p y) := by
        intro r i k hs hi
        obtain ⟨t, ht, hr⟩ := hs
        rw [← hr, K.pairAt_tour p ht] at hi
        refine ⟨.inr (.inr i), .symm _ _ (.trans _ _ _ (K.through_end p hi ht) ?_)⟩
        rw [hr]
        exact K.through_slot c r i k fun k' _ => (K.mem_pairCrossings p c r i k').2 (.inl (by
          rwa [← hr, K.pairAt_tour p ht]))
      by_cases hs : K.side (.inl (c, s))
      · exact line s i k hs hi
      · obtain ⟨y, hy⟩ := line (s + 2) i.rev k.rev ((K.side_straight (c, s)).2 hs)
          (by rw [K.pairAt_add_two, isPairPos_rev]; exact hi)
        refine ⟨y, .trans _ _ _ (.rel _ _ (.inr ?_)) hy⟩
        rw [Sum.map_inl, Sum.map_inl, if_pos hT, gridPos_add_two, Fin.rev_rev, Fin.rev_rev]
    · -- across the pair, to the next kept crossing
      have hk := ((K.mem_pairCrossings p c s i k).1 hT).resolve_left hi
      obtain ⟨P, rfl⟩ := exists_skipEquiv_inr hi
      set q := K.pairAt p (.inl (c, s + 1))
      have hPlt := P.isLt
      have hmem : ∀ m, IsPairPos q m →
          (c, gridPos s (skipEquiv (K.pairAt p (.inl (c, s))) (.inr P), m)) ∈ K.pairCrossings p :=
        fun m hm => (K.mem_pairCrossings p c s _ m).2 (.inr hm)
      have hq := q.isLt
      simp only [IsPairPos] at hk hmem
      by_cases hq0 : (q : ℕ) = 0
      · refine ⟨.inl (.inl ((c, gridPos s (P, ⟨0, by omega⟩)), s)), ?_⟩
        simp only [keepPoint, Sum.map_inl, Prod.map_apply, id_eq, keep_gridPos]
        refine K.through_segment c s _ k _ ?_ fun m hm hm' => hmem m ?_
        · simp only [Fin.le_def, skipEquiv_inr]; split_ifs <;> omega
        · simp only [Fin.le_def, Fin.lt_def, skipEquiv_inr, q] at hm hm' ⊢
          split_ifs at hm' <;> omega
      · refine ⟨.inl (.inl ((c, gridPos s (P, ⟨q - 1, by omega⟩)), s + 2)), .symm _ _ ?_⟩
        simp only [keepPoint, Sum.map_inl, Prod.map_apply, id_eq, keep_gridPos]
        let b₀ : Fin (n + 2) := ⟨q, by omega⟩
        refine .trans _ _ _ (.rel _ _ (.inl ?_))
          (K.through_segment c s _ b₀ k (by simp only [Fin.le_def, b₀]; omega) fun m hm hm' =>
            hmem m (by simp only [Fin.le_def, Fin.lt_def, b₀] at hm hm' ⊢; omega))
        rw [cableEdge_apply]
        exact K.cableStep_inner' c s _ (skipEquiv q (.inr ⟨q - 1, by omega⟩)) b₀ (by
          simp only [skipEquiv_inr, b₀]; split_ifs <;> omega)
  · exact e.elim
  · exact ⟨.inr v, .refl _⟩

/-- The runs through straight crossings between the points that are kept. -/
def contractStep :
    (((Fin K.numCrossings × Fin n × Fin n) × Fin 4) ⊕ Empty) ⊕ (Fin (n + 2) ⊕ Fin (n + 2)) →
    (((Fin K.numCrossings × Fin n × Fin n) × Fin 4) ⊕ Empty) ⊕ (Fin (n + 2) ⊕ Fin (n + 2)) :=
  Sum.elim (fun v => K.liftPoint p (K.cableStep n (.inl v))) (Sum.elim
    (fun i => Sum.elim (fun _ => .inr (.inr i))
      (fun k => K.liftPoint p (K.cableStep n (.inr (.inl k)))) ((skipEquiv p).symm i))
    fun i => Sum.elim (fun _ => .inr (.inl i))
      (fun k => K.liftPoint p (K.cableStep n (.inr (.inr k)))) ((skipEquiv p).symm i))

theorem contractStep_liftPoint (z : K.CablePoint n) :
    K.contractStep p (K.liftPoint p z) = K.liftPoint p (K.cableStep n z) := by
  rcases z with v | (k | k) <;> simp [contractStep, liftPoint]

/-- The circles when the pair is straight are those through the smaller cable and the stack of
the cup under the matching. -/
theorem circles_pair (D : PlanarMatching (n + 2) n)
    (σ : Fin K.numCrossings × Fin n × Fin n → Fin 3)
    (σ' : Fin K.numCrossings × Fin (n + 2) × Fin (n + 2) → Fin 3)
    (h₁ : ∀ y, σ' (K.keep p y) = σ y) (h₂ : ∀ x ∈ K.pairCrossings p, σ' x = 2) :
    BoxSum.circles (K.cableEdge (n + 2)) σ' id (D.comp (cupAt p)).partner =
      BoxSum.circles (K.cableEdge n) σ id ((cupAt p).comp D).partner +
        (cupAt p).loopCount D := by
  set π := (D.comp (cupAt p)).partner
  have hp : ∀ (j : Fin 3) q,
      UnorientedDiagram.pairing j (UnorientedDiagram.pairing j q) = q := by decide
  set g := BoxSum.pairs σ' (id : Empty → Empty) π
  have hg : Function.Involutive g := by
    rintro ((x | e) | x) <;> simp [g, BoxSum.slotPairing, hp, π]
  have hg₀ : ∀ x, g x ≠ x := by
    rintro ((⟨x, q⟩ | e) | x)
    · simp [g, BoxSum.slotPairing, UnorientedDiagram.pairing_ne]
    · exact e.elim
    · simpa [g, π] using (D.comp (cupAt p)).partner_ne x
  have hmem : ∀ (y : Fin K.numCrossings × Fin n × Fin n), K.keep p y ∉ K.pairCrossings p :=
    fun y => (K.notMem_pairCrossings_iff p _).2 ⟨y, rfl⟩
  set h : K.CablePoint (n + 2) → K.CablePoint (n + 2) := Sum.map
    (Sum.map (fun x => if x.1 ∈ K.pairCrossings p then (x.1, x.2 + 2) else x) id) id
  set g' : (((Fin K.numCrossings × Fin n × Fin n) × Fin 4) ⊕ Empty) ⊕
      (Fin (n + 2) ⊕ Fin (n + 2)) → _ := BoxSum.pairs σ id π
  have hg' : ∀ y, K.keepPoint p (g' y) = g (K.keepPoint p y) := by
    rintro ((⟨y, q⟩ | e) | y)
    · simp [g, g', keepPoint, BoxSum.slotPairing, h₁]
    · exact e.elim
    · rfl
  have H : IsStopAt g h (K.keepPoint p) :=
    { kept := by
        rintro ((⟨y, q⟩ | e) | y)
        · simp [h, keepPoint, hmem y]
        · rfl
        · rfl
      other := by
        rintro ((⟨x, q⟩ | e) | v) hx
        · have hT : x ∈ K.pairCrossings p := by
            by_contra hT
            obtain ⟨y, hy⟩ := (K.notMem_pairCrossings_iff p x).1 hT
            exact hx ⟨.inl (.inl (y, q)), by simp [keepPoint, hy]⟩
          simp [h, g, hT, BoxSum.slotPairing, h₂ x hT, BoxSum.pairing_two]
        · exact e.elim
        · exact absurd ⟨.inr v, rfl⟩ hx
      map_kept := fun y => ⟨g' y, hg' y⟩ }
  have hlost : H.numLost (K.cableEdge (n + 2)) = 0 := by
    have : IsEmpty {q : Quotient (generatedSetoid (K.cableEdge (n + 2)) h) //
        ∀ y, q ≠ Quotient.mk _ (K.keepPoint p y)} := ⟨fun q => by
      obtain ⟨q, hq⟩ := q
      induction q using Quotient.inductionOn with | _ x => ?_
      obtain ⟨y, hy⟩ := K.exists_through_keepPoint p x
      exact hq y (Quotient.sound hy)⟩
    exact Nat.card_of_isEmpty
  have hpair : ∀ e : Fin 2, K.pairThrough p (.inr (.inr (skipEquiv p (.inl e))))
      (.inr (.inl (skipEquiv p (.inl e)))) := fun e => by
    have := K.through_end p (isPairPos_inl p e) le_rfl
    rwa [K.tour_tourLength] at this
  have hcontract : ∀ y, generatedSetoid (K.cableEdge (n + 2)) h (K.keepPoint p y)
      (K.keepPoint p (K.contractStep p y)) := by
    rintro (v | (i | i))
    · exact K.through_step p (.inl v)
    all_goals obtain ⟨e | k, rfl⟩ := (skipEquiv p).surjective i
    · simp only [contractStep, Sum.elim_inr, Sum.elim_inl, Equiv.symm_apply_apply]
      exact .symm _ _ (hpair e)
    · show K.pairThrough p (K.keepPoint p (K.liftPoint p (.inr (.inl k))))
        (K.keepPoint p (K.contractStep p (K.liftPoint p (.inr (.inl k)))))
      rw [contractStep_liftPoint]
      exact K.through_step p _
    · simp only [contractStep, Sum.elim_inr, Sum.elim_inl, Equiv.symm_apply_apply]
      exact hpair e
    · show K.pairThrough p (K.keepPoint p (K.liftPoint p (.inr (.inr k))))
        (K.keepPoint p (K.contractStep p (K.liftPoint p (.inr (.inr k)))))
      rw [contractStep_liftPoint]
      exact K.through_step p _
  have hne : ∀ y, K.contractStep p y ≠ y := by
    rintro (v | (i | i))
    · exact fun e => K.cableStep_ne (.inl v) (K.liftPoint_injective p e)
    all_goals obtain ⟨e | k, rfl⟩ := (skipEquiv p).surjective i
    · simp [contractStep]
    · exact fun e => K.cableStep_ne (.inr (.inl k)) (K.liftPoint_injective p
        ((K.contractStep_liftPoint p (.inr (.inl k))).symm.trans e))
    · simp [contractStep]
    · exact fun e => K.cableStep_ne (.inr (.inr k)) (K.liftPoint_injective p
        ((K.contractStep_liftPoint p (.inr (.inr k))).symm.trans e))
  have hf : Function.Involutive (K.cableEdge (n + 2)) := K.cableStep_involutive
  rw [BoxSum.circles, BoxSum.circles, ← StackedBox.card_quotient_eq,
    H.card_quotient_eq (K.keepPoint_injective p) hf K.cableStep_ne hg hg₀
      hcontract hne hg', hlost, Nat.add_zero]
  -- from the stacked picture
  let F : (((Fin K.numCrossings × Fin n × Fin n) × Fin 4) ⊕ Empty) ⊕
      (Fin n ⊕ (Fin (n + 2) ⊕ Fin n)) →
      (((Fin K.numCrossings × Fin n × Fin n) × Fin 4) ⊕ Empty) ⊕
        (Fin (n + 2) ⊕ Fin (n + 2)) :=
    Sum.map id (Sum.elim (fun k => .inl (skipEquiv p (.inr k)))
      (Sum.map id fun k => skipEquiv p (.inr k)))
  let G : (((Fin K.numCrossings × Fin n × Fin n) × Fin 4) ⊕ Empty) ⊕
        (Fin (n + 2) ⊕ Fin (n + 2)) →
      (((Fin K.numCrossings × Fin n × Fin n) × Fin 4) ⊕ Empty) ⊕
        (Fin n ⊕ (Fin (n + 2) ⊕ Fin n)) :=
    Sum.map id (fun v => .inr (v.elim .inl fun i =>
      Sum.elim (fun e => .inl (skipEquiv p (.inl e))) .inr ((skipEquiv p).symm i)))
  set hn := Sum.map (BoxSum.slotPairing σ) (id : Empty → Empty)
  set A := generatedSetoid (K.contractStep p) g'
  set B := StackedBox.setoid (⇑(K.cableEdge n)) hn (cupAt p) D
  have lowStep : ∀ u, B (.inr u) (.inr ((cupAt p).lowerStep u)) := fun u =>
    .rel _ _ (.inr (.inr ⟨u, rfl, .inl rfl⟩))
  have uppStep : ∀ u, B (.inr u) (.inr (D.upperStep u)) := fun u =>
    .rel _ _ (.inr (.inr ⟨u, rfl, .inr rfl⟩))
  have hπD : ∀ x : Fin (n + 2) ⊕ Fin n, π (x.map id fun k => skipEquiv p (.inr k)) =
      (D.partner x).map id fun k => skipEquiv p (.inr k) := comp_cupAt_partner_map D p
  have hAD : ∀ x : Fin (n + 2) ⊕ Fin n, A (.inr (x.map id fun k => skipEquiv p (.inr k)))
      (.inr ((D.partner x).map id fun k => skipEquiv p (.inr k))) := fun x =>
    .rel _ _ (.inr (by simp [g', hπD]))
  have hF_outer : ∀ z, F (StackedBox.outerPoint z) = K.liftPoint p z := by
    rintro (v | (k | k)) <;> rfl
  have hG_lift : ∀ z, B (G (K.liftPoint p z)) (StackedBox.outerPoint z) := by
    rintro (v | (k | k))
    · exact .refl _
    · refine B.symm' ?_
      simpa [G, liftPoint, StackedBox.outerPoint, PlanarMatching.lowerStep, PlanarMatching.outer,
        cupAt_partner_inl] using lowStep (.inl k)
    · simp [G, liftPoint, StackedBox.outerPoint, PlanarMatching.outer]
  have hpairG : ∀ i : Fin (n + 2), B (G (.inr (.inr i))) (G (.inr (π (.inr i)))) := by
    intro i
    obtain ⟨e | k, rfl⟩ := (skipEquiv p).surjective i
    · simp only [π, comp_cupAt_partner_pair]
      simpa [G, PlanarMatching.lowerStep, cupAt_partner_inr] using
        lowStep (.inr (.inl (skipEquiv p (.inl e))))
    · have h1 := hπD (.inr k)
      rw [Sum.map_inr] at h1
      rw [h1]
      have h2 := uppStep (.inr (.inr k))
      rcases hD : D.partner (.inr k) with j | j <;>
        simpa [G, PlanarMatching.upperStep, hD] using h2
  refine card_quotient_eq_of_inverse G F (Setoid.eqvGen_le ?_) (StackedBox.le_of_steps
    (fun z => ?_) (fun v => ?_) (fun u => ?_) fun u => ?_) (fun y => ?_) fun y => ?_
  · rintro y y' (rfl | rfl)
    · rcases y with v | (i | i)
      · exact B.trans' (StackedBox.rel_outside (.inl v)) (B.symm' (hG_lift _))
      all_goals obtain ⟨e | k, rfl⟩ := (skipEquiv p).surjective i
      · show B (G _) (G _)
        simp [G, contractStep]
      · rw [show (Sum.inr (Sum.inl (skipEquiv p (Sum.inr k))) : _) =
          K.liftPoint p (.inr (.inl k)) from rfl, contractStep_liftPoint]
        exact B.trans' (hG_lift _) (B.trans' (StackedBox.rel_outside _) (B.symm' (hG_lift _)))
      · show B (G _) (G _)
        simp [G, contractStep]
      · rw [show (Sum.inr (Sum.inr (skipEquiv p (Sum.inr k))) : _) =
          K.liftPoint p (.inr (.inr k)) from rfl, contractStep_liftPoint]
        exact B.trans' (hG_lift _) (B.trans' (StackedBox.rel_outside _) (B.symm' (hG_lift _)))
    · rcases y with v | (i | i)
      · exact StackedBox.rel_pairing v
      · have h1 := hπD (.inl i)
        simp only [Sum.map_inl, id_eq] at h1
        have h2 := uppStep (.inr (.inl i))
        show B (G _) (G _)
        rcases hD : D.partner (.inl i) with j | j <;>
          simpa [G, g', PlanarMatching.upperStep, h1, hD] using h2
      · exact hpairG i
  · show A (F _) (F _)
    rw [hF_outer, hF_outer]
    exact .rel _ _ (.inl (K.contractStep_liftPoint p z))
  · exact .rel _ _ (.inr rfl)
  · show A (F _) (F _)
    rcases u with k | (j | k)
    · simp [F, PlanarMatching.lowerStep, cupAt_partner_inl]
    · obtain ⟨e | k, rfl⟩ := (skipEquiv p).surjective j
      · have hs : ∀ e,
            A (.inr (.inl (skipEquiv p (.inl e)))) (.inr (.inr (skipEquiv p (.inl e)))) :=
          fun e => .rel _ _ (.inl (by simp [contractStep]))
        have hc : A (.inr (.inr (skipEquiv p (.inl e)))) (.inr (.inr (skipEquiv p (.inl e.rev)))) :=
          .rel _ _ (.inr (by simp [g', π, comp_cupAt_partner_pair]))
        simpa [F, PlanarMatching.lowerStep, cupAt_partner_inr] using
          A.trans' (hs e) (A.trans' hc (A.symm' (hs _)))
      · have : (cupAt p).partner (.inr (skipEquiv p (.inr k))) = .inl k := by
          rw [← cupAt_partner_inl p k, partner_partner]
        simp [F, PlanarMatching.lowerStep, this]
    · exact .refl _
  · show A (F _) (F _)
    rcases u with k | x
    · exact .refl _
    · have := hAD x
      rcases hD : D.partner x with j | j <;> rcases x with i | i <;>
        simpa [F, PlanarMatching.upperStep, hD] using this
  · rcases y with v | (i | i)
    · exact .refl _
    · exact .refl _
    · obtain ⟨e | k, rfl⟩ := (skipEquiv p).surjective i
      · refine .rel _ _ (.inl ?_)
        simp [F, G, contractStep]
      · simp [F, G]
  · rcases y with v | (k | (j | k))
    · exact .refl _
    · refine B.symm' ?_
      simpa [F, G, PlanarMatching.lowerStep, cupAt_partner_inl] using lowStep (.inl k)
    · exact .refl _
    · simp [F, G]

theorem eval_comp_cupAt (hab : a * b = 1) (hd : d + a ^ 2 + b ^ 2 = 0)
    (u : TLCat.of d (n + 2) ⟶ TLCat.of d n) :
    K.eval a b d (n + 2) (u ≫ TL.diagram d (cupAt p)) =
      K.eval a b d n (TL.diagram d (cupAt p) ≫ u) := by
  induction (TL.basis d (n + 2) n).mem_span u using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [Preadditive.add_comp, map_add, hx, hy, ← map_add, Preadditive.comp_add]
  | smul t x _ hx =>
    rw [Linear.smul_comp, map_smul, hx, ← map_smul, Linear.comp_smul]
  | mem _ hD =>
    obtain ⟨D, rfl⟩ := hD
    rw [TL.basis_apply, TL.diagram_comp_of_eq rfl (comp_cupAt D p).2, TL.diagram_comp, map_smul,
      smul_eq_mul, eval, eval, BoxSum.boxEval_diagram, BoxSum.boxEval_diagram,
      K.boxSum_pairCrossings p hab hd, BoxSum.boxSum, BoxSum.boxSum, mul_sum]
    let e : Fin K.numCrossings × Fin n × Fin n ↪
        Fin K.numCrossings × Fin (n + 2) × Fin (n + 2) := ⟨K.keep p, K.keep_injective p⟩
    have hT : (K.pairCrossings p)ᶜ = univ.map e := by
      ext x
      simp [e, notMem_pairCrossings_iff]
    rw [hT, Finset.compl_empty]
    refine (Finset.sum_bij (fun B _ => B.map e) (fun B _ => by simp [map_subset_map])
      (fun B _ B' _ h => map_injective e h) (fun B hB => ?_) fun B _ => ?_).symm
    · obtain ⟨B', -, rfl⟩ := subset_map_iff.1 (mem_powerset.1 hB)
      exact ⟨B', by simp, rfl⟩
    · rw [K.circles_pair p D (BoxSum.stateMark ∅ B)
        (BoxSum.stateMark (K.pairCrossings p) (B.map e)) (fun y => ?_) fun x hx => ?_]
      · rw [card_map, card_map, pow_add]
        ring
      · have : K.keep p y ∈ B.map e ↔ y ∈ B := mem_map' e
        simp [BoxSum.stateMark, (K.notMem_pairCrossings_iff p _).2 ⟨y, rfl⟩, this]
      · simp [BoxSum.stateMark, hx]

end CutDiagram

end Canon
