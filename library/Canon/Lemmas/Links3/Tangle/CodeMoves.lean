/-
Reidemeister moves on tangle codes without end points are those of link codes.
-/
import Canon.Published3.Tangle.CodeMoves
import Canon.Lemmas.Diagram.CutPairs
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Tangle.LinkCode

/-!
# Reidemeister moves on tangle codes without end points

The code of a link diagram is the code of a tangle diagram without end points.  The Reidemeister
moves of `Canon.Published3.Tangle.CodeMoves` between such codes are the moves between link diagram
codes, `Diagram.PD.IsOrientedReidemeisterMove`.

## Main results

* `Published3.TangleCode.straighten_ofLinkCode`: pulling strands straight in both kinds of codes.
* `Published3.TangleCode.isOrientedReidemeisterMove_ofLink`: the oriented moves agree.
-/

namespace Published3

namespace TangleCode

open TangleB

/-! ### Pulling strands straight -/

/-- Joining two points of a pairing agrees, away from these points, with cutting out the pair. -/
theorem splice_eq_detach {W : Type*} [DecidableEq W] {e : W → W} (h2 : ∀ w, e (e w) = w)
    (h : ∀ w, e w ≠ w) {y y' w : W} (hyy : y ≠ y') (hwy : w ≠ y) (hwy' : w ≠ y') :
    TemperleyLiebB.splice e y y' w = Diagram.detach e y y' w := by
  have h4 : e w = y ↔ w = e y := ⟨fun hh => by rw [← hh, h2], fun hh => by rw [hh, h2]⟩
  have h5 : e w = y' ↔ w = e y' := ⟨fun hh => by rw [← hh, h2], fun hh => by rw [hh, h2]⟩
  rw [Diagram.detach_eq_ite h2 h hyy, TemperleyLiebB.splice]
  simp only [hwy, hwy', or_self, if_false, h4, h5]

/-- After a pair has been cut out of a pairing, no other point is paired with one of its points. -/
theorem detach_ne_points {W : Type*} [DecidableEq W] {e : W → W} (h2 : ∀ w, e (e w) = w)
    (h : ∀ w, e w ≠ w) {y y' w : W} (hyy : y ≠ y') (hwy : w ≠ y) (hwy' : w ≠ y') :
    Diagram.detach e y y' w ≠ y ∧ Diagram.detach e y y' w ≠ y' := by
  have h3 := Diagram.detach_detach h2 y y' w
  constructor <;> intro hh <;> rw [hh] at h3
  · exact hwy' (h3.symm.trans (Diagram.detach_left h2 h hyy))
  · exact hwy (h3.symm.trans (Diagram.detach_right h hyy))

/-- Joining the points of disjoint pairs one after the other gives, away from these points, the
pairing with the pairs cut out, and it counts the same closed curves. -/
theorem joinStep_foldl {W : Type*} [DecidableEq W] (l : List (W × W)) :
    ∀ (e σ : W → W) (n : ℕ) (R : Set W), (∀ w, e (e w) = w) → (∀ w, e w ≠ w) →
      (∀ w ∉ R, σ w = e w) → (∀ w ∉ R, e w ∉ R) → (Diagram.pairPoints l).Nodup →
      (∀ w ∈ Diagram.pairPoints l, w ∉ R) →
      (l.foldl TemperleyLiebB.joinStep (σ, n)).2 = n + Diagram.cutCount e l ∧
        ∀ w ∉ R, w ∉ Diagram.pairPoints l →
          (l.foldl TemperleyLiebB.joinStep (σ, n)).1 w = Diagram.cutPairs e l w := by
  induction l with
  | nil => exact fun e σ n R _ _ hσ _ _ _ => ⟨rfl, fun w hw _ => hσ w hw⟩
  | cons p l ih =>
    obtain ⟨y, y'⟩ := p
    intro e σ n R h2 h hσ hR hl hlR
    have hmem : ∀ w, w ∈ Diagram.pairPoints ((y, y') :: l) ↔
        w = y ∨ w = y' ∨ w ∈ Diagram.pairPoints l := fun w => by
      simp only [Diagram.pairPoints, List.flatMap_cons, List.cons_append, List.nil_append,
        List.mem_cons]
    obtain ⟨hy, hy', hl'⟩ : y ∉ y' :: Diagram.pairPoints l ∧ y' ∉ Diagram.pairPoints l ∧
        (Diagram.pairPoints l).Nodup := by
      simpa [Diagram.pairPoints, List.nodup_cons] using hl
    have hyy : y ≠ y' := fun hh => hy (hh ▸ List.mem_cons_self)
    have hyR : y ∉ R := hlR y ((hmem y).2 (Or.inl rfl))
    have hyR' : y' ∉ R := hlR y' ((hmem y').2 (Or.inr (Or.inl rfl)))
    have hlR' : ∀ w ∈ Diagram.pairPoints l, w ∉ R := fun w hw =>
      hlR w ((hmem w).2 (Or.inr (Or.inr hw)))
    have hsplice : ∀ w ∉ R, TemperleyLiebB.splice σ y y' w = TemperleyLiebB.splice e y y' w :=
      fun w hw => by
        simp only [TemperleyLiebB.splice, hσ w hw, hσ y hyR, hσ y' hyR']
    have key := ih (Diagram.detach e y y') (TemperleyLiebB.splice σ y y')
      (if σ y = y' then n + 1 else n) (R ∪ {y, y'}) (Diagram.detach_detach h2 y y')
      (Diagram.detach_ne h y y') ?_ ?_ hl' ?_
    · refine ⟨key.1.trans ?_, fun w hw hwl => ?_⟩
      · rw [hσ y hyR, Diagram.cutCount]
        split_ifs <;> omega
      · rw [hmem, not_or, not_or] at hwl
        exact key.2 w (by simp [hw, hwl.1, hwl.2.1]) hwl.2.2
    · intro w hw
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
      rw [hsplice w hw.1, splice_eq_detach h2 h hyy hw.2.1 hw.2.2]
    · intro w hw
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw ⊢
      refine ⟨?_, detach_ne_points h2 h hyy hw.2.1 hw.2.2⟩
      rw [Diagram.detach_eq_ite h2 h hyy, if_neg hw.2.1, if_neg hw.2.2]
      split_ifs
      exacts [hR _ hyR', hR _ hyR, hR _ hw.1]
    · intro w hw
      simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hlR' w hw, fun hh => hy (List.mem_cons_of_mem _ (hh ▸ hw)), fun hh => hy' (hh ▸ hw)⟩

/-- Cutting out the pairs of two lists one after the other. -/
theorem cutPairs_append {W : Type*} [DecidableEq W] (l l' : List (W × W)) (e : W → W) :
    Diagram.cutPairs e (l ++ l') = Diagram.cutPairs (Diagram.cutPairs e l) l' ∧
      Diagram.cutCount e (l ++ l') =
        Diagram.cutCount e l + Diagram.cutCount (Diagram.cutPairs e l) l' := by
  induction l generalizing e with
  | nil => exact ⟨rfl, (Nat.zero_add _).symm⟩
  | cons p l ih =>
    refine ⟨(ih _).1, ?_⟩
    simp only [List.cons_append, Diagram.cutPairs, Diagram.cutCount, (ih _).2, Nat.add_assoc]

/-- The pairs of opposite ends at the crossings of a list. -/
abbrev strandPairs {n : ℕ} (cs : List (Fin n)) : List ((Fin n × ZMod 4) × (Fin n × ZMod 4)) :=
  cs.flatMap fun c => [((c, 0), (c, 2)), ((c, 1), (c, 3))]

/-- The points of these pairs are the ends at the crossings of the list. -/
theorem mem_strandPairs {n : ℕ} {cs : List (Fin n)} {x : Fin n × ZMod 4} :
    x ∈ Diagram.pairPoints (strandPairs cs) ↔ x.1 ∈ cs := by
  have h : ∀ i : ZMod 4, i = 0 ∨ i = 2 ∨ i = 1 ∨ i = 3 := by decide
  obtain ⟨c, i⟩ := x
  simp only [Diagram.pairPoints, strandPairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · rintro ⟨p, ⟨c', hc', rfl | rfl⟩, hp⟩ <;> simp only [Prod.mk.injEq] at hp <;>
      rcases hp with hp | hp <;> exact hp.1 ▸ hc'
  · intro hc
    rcases h i with rfl | rfl | rfl | rfl
    exacts [⟨_, ⟨c, hc, Or.inl rfl⟩, Or.inl rfl⟩, ⟨_, ⟨c, hc, Or.inl rfl⟩, Or.inr rfl⟩,
      ⟨_, ⟨c, hc, Or.inr rfl⟩, Or.inl rfl⟩, ⟨_, ⟨c, hc, Or.inr rfl⟩, Or.inr rfl⟩]

/-- The ends at the crossings of a list without repetitions are different from each other. -/
theorem nodup_strandPairs {n : ℕ} {cs : List (Fin n)} (h : cs.Nodup) :
    (Diagram.pairPoints (strandPairs cs)).Nodup := by
  induction cs with
  | nil => exact List.nodup_nil
  | cons c cs ih =>
    rw [List.nodup_cons] at h
    have h1 : Diagram.pairPoints (strandPairs (c :: cs)) =
        [(c, 0), (c, 2), (c, 1), (c, 3)] ++ Diagram.pairPoints (strandPairs cs) := rfl
    rw [h1, List.nodup_append']
    refine ⟨?_, ih h.2, fun x hx hx' => ?_⟩
    · have h2 : ([0, 2, 1, 3] : List (ZMod 4)).Nodup := by decide
      exact h2.map (Prod.mk_right_injective c)
    · rw [mem_strandPairs] at hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact h.1 hx'

/-- Pulling strands straight in a link diagram code means cutting out pairs of opposite ends. -/
theorem straightened_eq_cutPairs (D : Diagram.PD) (cs : List D.Crossing) :
    D.straightened cs = Diagram.cutPairs D.edge (strandPairs cs.reverse) ∧
      D.closedStrands cs = Diagram.cutCount D.edge (strandPairs cs.reverse) := by
  induction cs with
  | nil => exact ⟨rfl, rfl⟩
  | cons c cs ih =>
    have h := cutPairs_append (strandPairs cs.reverse) (strandPairs [c]) D.edge
    rw [strandPairs, List.reverse_cons, List.flatMap_append, h.1, h.2, ← ih.1, ← ih.2]
    refine ⟨rfl, ?_⟩
    simp [Diagram.PD.closedStrands, Diagram.cutCount, Nat.add_assoc]

/-! ### Link codes as tangle codes -/

/-- The code of an oriented link diagram, as the code of an oriented tangle diagram without end
points. -/
def ofLink (X : Σ D : Diagram.PD, D.Orientation) : OrientedCode 0 0 :=
  ⟨PD.ofLinkCode X.1,
    { out := Sum.elim X.2.out fun _ => false
      out_edge := by
        rintro (d | p)
        · exact X.2.out_edge d
        · exact isEmptyElim p
      out_opp := fun x => X.2.out_opp x
      loopDir := X.2.loopDir }⟩

/-- Pulling strands straight in a link diagram code and in its tangle code. -/
theorem straighten_ofLinkCode (D : Diagram.PD) {cs : List D.Crossing} (hcs : cs.Nodup) :
    (straighten (PD.ofLinkCode D) cs.reverse).2 = D.loops + D.closedStrands cs ∧
      ∀ x : D.Dart, x.1 ∉ cs →
        (straighten (PD.ofLinkCode D) cs.reverse).1 (.inl x) = .inl (D.straightened cs x) := by
  have hl : (cs.reverse.flatMap fun c : D.Crossing =>
      [((.inl (c, 0), .inl (c, 2)) : (PD.ofLinkCode D).Dart × (PD.ofLinkCode D).Dart),
        (.inl (c, 1), .inl (c, 3))]) = (strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl) := by
    rw [strandPairs, List.map_flatMap]
    rfl
  have hp : Diagram.pairPoints ((strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl)) =
      (Diagram.pairPoints (strandPairs cs.reverse)).map
        (Sum.inl : D.Dart → (PD.ofLinkCode D).Dart) := by
    rw [Diagram.pairPoints, List.flatMap_map, Diagram.pairPoints, List.map_flatMap]
    rfl
  have key := joinStep_foldl ((strandPairs cs.reverse).map (Prod.map Sum.inl Sum.inl))
    (PD.ofLinkCode D).edge (PD.ofLinkCode D).edge (PD.ofLinkCode D).loops ∅
    (PD.ofLinkCode D).edge_edge (PD.ofLinkCode D).edge_ne (fun _ _ => rfl) (fun _ _ h => h)
    (by rw [hp]; exact (nodup_strandPairs (List.nodup_reverse.2 hcs)).map Sum.inl_injective)
    (fun _ _ h => h)
  have hc := Diagram.cutPairs_semiconj (φ := (Sum.inl : D.Dart → (PD.ofLinkCode D).Dart))
    Sum.inl_injective (strandPairs cs.reverse) (e := D.edge) (e' := (PD.ofLinkCode D).edge)
    fun _ => rfl
  have hs := straightened_eq_cutPairs D cs
  rw [straighten, hl]
  refine ⟨key.1.trans ?_, fun x hx => (key.2 _ (fun h => h) ?_).trans ?_⟩
  · rw [hc.2, hs.2]
  · rw [hp, List.mem_map_of_injective Sum.inl_injective, mem_strandPairs, List.mem_reverse]
    exact hx
  · rw [hc.1, hs.1]

/-- The strand in front at a crossing, in a link diagram code and in its tangle code. -/
theorem isOver_ofLinkCode (D : Diagram.PD) (x : D.Dart) : (PD.ofLinkCode D).isOver x = D.isOver x :=
  (D.isOver_eq x.1 x.2).symm

/-- Erasing crossings in oriented link diagram codes and in their tangle codes. -/
theorem erases_ofLink {X Y : Σ D : Diagram.PD, D.Orientation} {cs : List Y.1.Crossing}
    (hcs : cs.Nodup) : Erases (ofLink Y) cs.reverse (ofLink X) ↔
      Y.1.ErasesCarrying cs X.1 Y.2.out X.2.out := by
  obtain ⟨h1, h2⟩ := straighten_ofLinkCode Y.1 hcs
  constructor
  · rintro ⟨hl, f, r, hf, hc, he, ho, hd⟩
    have hc' : ∀ c, c ∈ cs ↔ ∀ k, f k ≠ c := fun c => List.mem_reverse.symm.trans (hc c)
    refine ⟨f, r, ⟨hl.trans h1, hf, hc', fun k i => ?_, fun k i => ?_⟩, fun k i => hd (.inl (k, i))⟩
    · exact Sum.inl_injective ((h2 (f k, i + r k) fun h => (hc' _).1 h k rfl).symm.trans
        (he (.inl (k, i))))
    · rw [← isOver_ofLinkCode, ← isOver_ofLinkCode]
      exact ho (k, i)
  · rintro ⟨f, r, ⟨hl, hf, hc, he, ho⟩, hd⟩
    refine ⟨hl.trans h1.symm, f, r, hf, fun c => List.mem_reverse.trans (hc c), ?_, ?_, ?_⟩
    · rintro (⟨k, i⟩ | p)
      · exact (h2 (f k, i + r k) fun h => (hc _).1 h k rfl).trans (congrArg Sum.inl (he k i))
      · exact isEmptyElim p
    · intro u
      exact (isOver_ofLinkCode Y.1 _).trans ((ho u.1 u.2).trans (isOver_ofLinkCode X.1 u).symm)
    · rintro (⟨k, i⟩ | p)
      · exact hd k i
      · exact isEmptyElim p

/-- A crossing of an oriented link diagram code is positive when its sign is `1`. -/
theorem isPositive_ofLink (X : Σ D : Diagram.PD, D.Orientation) (c : X.1.Crossing) :
    isPositive (ofLink X) c = true ↔ X.1.sign X.2 c = 1 := by
  have h : isPositive (ofLink X) c = ((X.2.out (c, 0) == X.2.out (c, 1)) != X.1.oddOver c) := rfl
  rw [h, Diagram.PD.sign]
  split_ifs with h1
  · simp [h1]
  · simp [h1]

/-- A truth value is `true` exactly under a condition that holds exactly when another one is. -/
theorem eq_iff_of_iff {p q : Bool} {P : Prop} (h : p = true ↔ P) : p = q ↔ (q = true ↔ P) := by
  rw [← h]
  cases p <;> cases q <;> simp

/-- The arcs after a strand has been moved across a triangle, told by where the ends of the arcs
go. -/
theorem forall_edge_trianglePerm {D D' : Diagram.PD} {x y z : D.Dart}
    {φ : D.Dart → D'.Dart} :
    (∀ d, D'.edge (φ (D.trianglePerm x y z d)) = φ (D.trianglePerm x y z (D.edge d))) ↔
      ∀ d, D'.edge (φ d) = φ (D.flipEdge x y z d) := by
  rw [(D.trianglePerm x y z).forall_congr_left]
  simp only [Equiv.apply_symm_apply]
  rfl

/-- Moving a strand across a triangle, in oriented link diagram codes and in their tangle codes. -/
theorem exists_isTriplePointMoveAt_ofLink {X Y : Σ D : Diagram.PD, D.Orientation}
    {x y z : X.1.Dart} :
    (∃ (e : X.1.Crossing ≃ Y.1.Crossing) (r : X.1.Crossing → ZMod 4)
        (Ψ : (ofLink X).1.Dart → (ofLink Y).1.Dart),
        IsTriplePointMoveAt (ofLink X).1 (ofLink Y).1 x y z e r Ψ ∧
          ∀ d, (ofLink Y).2.out (carry e r d) = (ofLink X).2.out d) ↔
      (x.1 ≠ y.1 ∧ y.1 ≠ z.1 ∧ x.1 ≠ z.1 ∧ X.1.edge (X.1.rot x) = y ∧ X.1.edge (X.1.rot y) = z ∧
        X.1.edge (X.1.rot z) = x ∧ ¬ (X.1.isOver x = X.1.isOver y ∧ X.1.isOver y = X.1.isOver z)) ∧
        X.1.FlipsAtCarrying x y z Y.1 X.2.out Y.2.out := by
  have hX := isOver_ofLinkCode X.1
  have hY := isOver_ofLinkCode Y.1
  constructor
  · rintro ⟨e, r, Ψ, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩, h12⟩
    obtain rfl : Ψ = fun u => carry e r (Sum.map (exchange (ofLink X).1 x y z) id u) := funext h9
    refine ⟨⟨h1, h2, h3, Sum.inl_injective h4, Sum.inl_injective h5, Sum.inl_injective h6, ?_⟩,
      h11.symm, e, r, fun k i => ?_, fun k i => ?_, fun k i => h12 (.inl (k, i))⟩
    · exact fun h => h7 ⟨((hX x).trans h.1).trans (hX y).symm, ((hX y).trans h.2).trans (hX z).symm⟩
    · exact forall_edge_trianglePerm (φ := fun w : X.1.Dart => (e w.1, w.2 + r w.1)) |>.1
        (fun d => Sum.inl_injective (h10 (.inl d))) (k, i)
    · exact (hY _).symm.trans ((h8 (k, i)).trans (hX (k, i)))
  · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hl, e, r, he, ho, hd⟩
    have he' := forall_edge_trianglePerm (φ := fun w : X.1.Dart => (e w.1, w.2 + r w.1)) |>.2
      fun d => he d.1 d.2
    refine ⟨e, r, fun u => carry e r (Sum.map (exchange (ofLink X).1 x y z) id u),
      ⟨h1, h2, h3, congrArg Sum.inl h4, congrArg Sum.inl h5, congrArg Sum.inl h6, ?_, fun u => ?_,
        fun u => rfl, ?_, hl.symm⟩, ?_⟩
    · exact fun h => h7 ⟨((hX x).symm.trans h.1).trans (hX y), ((hX y).symm.trans h.2).trans (hX z)⟩
    · exact (hY _).trans ((ho u.1 u.2).trans (hX u).symm)
    · rintro (d | p)
      · exact congrArg Sum.inl (he' d)
      · exact isEmptyElim p
    · rintro (⟨k, i⟩ | p)
      · exact hd k i
      · exact isEmptyElim p

/-- **Oriented Reidemeister moves on codes without end points.**  Two oriented link diagrams differ
by a Reidemeister move of a given oriented form exactly when their codes, as codes of tangle
diagrams without end points, do. -/
theorem isOrientedMove_ofLink (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)
    (X Y : Σ D : Diagram.PD, D.Orientation) :
    IsOrientedMove τ (ofLink X) (ofLink Y) ↔ Diagram.PD.IsOrientedMove τ X Y := by
  rcases τ with ⟨ccw, firstOver⟩ | ⟨parallel, firstPositive⟩ | ⟨tm, tb, mb⟩
  · refine exists_congr fun x => and_congr Sum.inl_injective.eq_iff (and_congr_right fun h => ?_)
    have h' : Y.2.out x = ccw := h
    rw [h']
    exact and_congr (Iff.of_eq (congrArg (· = firstOver) (isOver_ofLinkCode Y.1 _)))
      (erases_ofLink (List.nodup_singleton x.1))
  · refine Iff.trans ?_ Diagram.PD.isOrientedMove_bigon_iff.symm
    refine exists_congr fun x => exists_congr fun y => and_congr_right fun hxy =>
      and_congr Sum.inl_injective.eq_iff (and_congr Sum.inl_injective.eq_iff
        (and_congr (Iff.of_eq (congrArg (· = true) (isOver_ofLinkCode Y.1 x)))
          (and_congr (Iff.of_eq (congrArg (· = false) (isOver_ofLinkCode Y.1 y)))
          (and_congr (eq_iff_of_iff bne_iff_ne) (and_congr (eq_iff_of_iff (isPositive_ofLink _ _))
            (erases_ofLink (cs := [x.1, y.1]) (List.nodup_cons.2
              ⟨fun h => hxy (List.mem_singleton.1 h), List.nodup_singleton _⟩)))))))
  · have hX := isOver_ofLinkCode X.1
    constructor
    · rintro ⟨x, y, z, e, r, Ψ, h, hd, hx, hz, h1, h2, h3⟩
      obtain ⟨⟨h4, h5, h6, h7, h8, h9, -⟩, h10⟩ :=
        exists_isTriplePointMoveAt_ofLink.1 ⟨e, r, Ψ, h, hd⟩
      refine ⟨x, y, z, h4, h5, h6, h7, h8, h9, (hX x).symm.trans hx, (hX z).symm.trans hz,
        ?_, ?_, (eq_iff_of_iff (isPositive_ofLink _ _)).1 h3, h10⟩
      · rw [← hX y]
        exact (eq_iff_of_iff (isPositive_ofLink _ _)).1 h1
      · rw [← hX y]
        exact (eq_iff_of_iff (isPositive_ofLink _ _)).1 h2
    · rintro ⟨x, y, z, h4, h5, h6, h7, h8, h9, hx, hz, h1, h2, h3, h10⟩
      obtain ⟨e, r, Ψ, h, hd⟩ := exists_isTriplePointMoveAt_ofLink.2
        ⟨⟨h4, h5, h6, h7, h8, h9, fun h => by simp [hx, hz] at h⟩, h10⟩
      rw [← hX y] at h1 h2
      exact ⟨x, y, z, e, r, Ψ, h, hd, (hX x).trans hx, (hX z).trans hz,
        (eq_iff_of_iff (isPositive_ofLink _ _)).2 h1, (eq_iff_of_iff (isPositive_ofLink _ _)).2 h2,
        (eq_iff_of_iff (isPositive_ofLink _ _)).2 h3⟩

/-- **Oriented Reidemeister moves on codes without end points**, in both directions. -/
theorem isOrientedReidemeisterMove_ofLink (τ : Bool × Bool ⊕ Bool × Bool ⊕ Bool × Bool × Bool)
    (X Y : Σ D : Diagram.PD, D.Orientation) :
    IsOrientedReidemeisterMove τ (ofLink X) (ofLink Y) ↔
      Diagram.PD.IsOrientedReidemeisterMove τ X Y :=
  or_congr (and_congr (isOrientedMove_ofLink τ X Y) Iff.rfl)
    (and_congr (isOrientedMove_ofLink τ Y X) Iff.rfl)

end TangleCode

end Published3
