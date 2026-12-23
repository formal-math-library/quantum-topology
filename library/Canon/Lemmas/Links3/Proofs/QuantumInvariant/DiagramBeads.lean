import Canon.Bridge.Proofs.Diagram.SlicedTrace
import Canon.Lemmas.Links3.Proofs.Diagram.DirectedStrands
import Canon.Other.Proofs.Lemmas.Knot.Tangle.ColourLifts

/-!
# The beads on the strands of a directed sliced word

A sliced diagram with open ends at the bottom and with circles is decorated with beads slice by
slice, and the words on its numbered pieces of strand are multiplied up from below. When the diagram
is drawn by a word of rows of elementary pieces, each of these words is the product of the beads
that are met along the strand, later ones to the left.

## Main results

* `Published3.Links.DiagramBeads.exists_threads_addWord`: the numbered pieces of strand at the top
  of a word of slices, with their beads.
* `Published3.Links.DiagramBeads.exists_walks`: the products of the beads on the strands of a
  diagram without end points on the upper line.
-/

noncomputable section

namespace Published3.Links.DiagramBeads

open Canon Canon.BeadCalculus Canon.SlicedTangle Canon.SlicedTangle.StrandTrace
open Diagram Diagram.Sliced DirectedStrands
open scoped TensorProduct

universe u₁ u₂ u₃

variable {w : List (List Elementary)} {dir : ℕ × ℕ → TangleEnd Unit} {P : Piece} {n : ℕ}
  {κ : Type*} {s : List (TangleEnd κ)} {bp : List (ℕ × ℕ)}

/-- The strand between a lower point and the opposite upper point of a crossing or a vertical
strand, as a segment in its direction. -/
private theorem isSegment_transversal (hP : P.Mem w) (ho : P.Oriented dir) {a b : ℕ}
    (ha : a < P.kind.ends false) (hab : P.kind.through (false, a) = (true, b))
    (hba : P.kind.through (true, b) = (false, a)) (hb : b < P.kind.ends true) :
    if (dir (P.lowerPoint a)).2 then
      IsSegment w (entrance dir (P.lowerPoint a))
        [if (dir (P.lowerPoint a)).2 then P.endOf false a else P.endOf true b]
        (entrance dir (P.upperPoint b))
    else
      IsSegment w (entrance dir (P.upperPoint b))
        [if (dir (P.lowerPoint a)).2 then P.endOf false a else P.endOf true b]
        (entrance dir (P.lowerPoint a)) := by
  cases hd : (dir (P.lowerPoint a)).2
  · have hu : (dir (P.pointOf true b)).2 = !true := by
      have := dir_through ho ha
      simpa [hab, Piece.pointOf, hd] using this
    have := isSegment_through hP ho hb hu
    simpa [hba, Piece.pointOf] using this
  · have := isSegment_through hP ho ha (by simpa [Piece.pointOf] using hd)
    simpa [hab, Piece.pointOf] using this

/-- A vertical strand extends a piece by a bead `1`. -/
private theorem threads_id (hP : P.Mem w) (ho : P.Oriented dir) (hk : P.kind = Elementary.id)
    {σ : Fin n → Strand} {i : Fin n} {A B : List (Fin n × Bool)}
    (hA : A.length = P.leftPoints.length)
    (hs : Threads w (A ++ (i, (dir (P.lowerPoint 0)).2) :: B)
      ((P.below ++ bp).map (entrance dir)) σ) :
    ∃ σ', Threads w (A ++ (i, (dir (P.lowerPoint 0)).2) :: B)
        ((P.above ++ bp).map (entrance dir)) σ' ∧ total σ' = total σ + entrances dir P ∧
      ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H] [Algebra k H] (D : BeadData k H)
        (φ : ℕ × ℕ → H × H) (f : Fin n → TensorAlgebra k H),
        D.Agree w φ σ f → D.Agree w φ σ' f := by
  simp only [Piece.below, Piece.above, hk, Elementary.ends, List.range_one, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, List.append_assoc, List.map_append] at hs ⊢
  have hseg := isSegment_transversal hP ho (a := 0) (b := 0) (by simp [hk, Elementary.ends])
    (by simp [hk, Elementary.through]) (by simp [hk, Elementary.through])
    (by simp [hk, Elementary.ends])
  refine ⟨_, hs.extend (by simpa using hA) hseg, ?_, fun {k H} _ _ _ D φ f hf => ?_⟩
  · rw [total_extend]
    simp [entrances, hk]
  have hone : D.lit w φ (if (dir (P.lowerPoint 0)).2 then P.endOf false 0 else P.endOf true 0) =
      1 := by
    obtain ⟨j, l, e, r⟩ := P
    subst hk
    split_ifs <;>
      simp [D.lit_endOf φ hP (side := true) (loc := 0) Nat.one_pos,
        D.lit_endOf φ hP (side := false) (loc := 0) Nat.one_pos]
  have := hf.extend i (dir (P.lowerPoint 0)).2
    (if (dir (P.lowerPoint 0)).2 then P.endOf false 0 else P.endOf true 0)
    (entrance dir (P.upperPoint 0))
  rw [hone] at this
  simpa using this

/-- A crossing extends two pieces by its two legs. -/
private theorem threads_crossing (hP : P.Mem w) (ho : P.Oriented dir) (o : Bool)
    (hk : P.kind = if o then Elementary.crossPos else Elementary.crossNeg)
    {l r : List (TangleEnd κ)} {a b : TangleEnd κ} (hl : l.length = P.leftPoints.length)
    (ha : a.2 = (dir (P.lowerPoint 0)).2) (hb : b.2 = (dir (P.lowerPoint 1)).2)
    (p : StrandTrace s (l ++ ([a, b] ++ r))) {σ : Fin p.numPieces → Strand}
    (hs : Threads w (lineEnds p ++ lineBottom p) ((P.below ++ bp).map (entrance dir)) σ) :
    ∃ σ' : Fin p.numPieces → Strand,
      Threads w (List.append (α := Fin p.numPieces × Bool) (lineEnds (p.addCrossing l r a b))
        (lineBottom (p.addCrossing l r a b))) ((P.above ++ bp).map (entrance dir)) σ' ∧
      total σ' = total σ + entrances dir P ∧
      ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H] [Algebra k H] (D : BeadData k H)
        (φ : ℕ × ℕ → H × H) (f : Fin p.numPieces → TensorAlgebra k H), D.Agree w φ σ f →
          D.Agree w φ σ' (legWords D.leg l r a b o (φ P.key).1 (φ P.key).2 p f) := by
  obtain ⟨e0, e1, ez, ea⟩ : P.kind.ends false = 2 ∧ P.kind.ends true = 2 ∧
      P.kind.through (false, 0) = (true, 1) ∧ P.kind.through (false, 1) = (true, 0) := by
    cases o <;> simp [hk, Elementary.ends, Elementary.through]
  obtain ⟨tz, ta⟩ : P.kind.through (true, 1) = (false, 0) ∧
      P.kind.through (true, 0) = (false, 1) := by
    cases o <;> simp [hk, Elementary.through]
  set i := p.top (middle l [a, b] r ⟨0, by simp⟩) with hi
  set j := p.top (middle l [a, b] r ⟨1, by simp⟩) with hj
  set A := (lineEnds p).take l.length with hA
  set B := (lineEnds p).drop (l.length + 2) ++ lineBottom p with hB
  set A' := P.leftPoints.map (entrance dir) with hA'
  set B' := (P.rightPoints ++ bp).map (entrance dir) with hB'
  have hlen : A.length = A'.length := by simp [hA, hA', ← hl, length_lineEnds]
  have hE : lineEnds p ++ lineBottom p = A ++ (i, a.2) :: (j, b.2) :: B :=
    (congrArg (· ++ lineBottom p) (lineEnds_eq_cons_cons l r a b p)).trans
      (List.append_assoc _ _ _)
  rw [show List.append (α := Fin p.numPieces × Bool) (lineEnds (p.addCrossing l r a b))
      (lineBottom (p.addCrossing l r a b)) = A ++ (j, b.2) :: (i, a.2) :: B from
    (congrArg (fun T => List.append T (lineBottom p)) (lineEnds_addCrossing l r a b p)).trans
      (List.append_assoc _ _ _)]
  have hbelow : (P.below ++ bp).map (entrance dir) =
      A' ++ entrance dir (P.lowerPoint 0) :: entrance dir (P.lowerPoint 1) :: B' := by
    simp [Piece.below, e0, List.range_succ, hA', hB']
  have habove : (P.above ++ bp).map (entrance dir) =
      A' ++ entrance dir (P.upperPoint 0) :: entrance dir (P.upperPoint 1) :: B' := by
    simp [Piece.above, e1, List.range_succ, hA', hB']
  rw [hE, hbelow] at hs
  rw [habove]
  have si := isSegment_transversal hP ho (a := 0) (b := 1) (by omega) ez tz (by omega)
  have sj := isSegment_transversal hP ho (a := 1) (b := 0) (by omega) ea ta (by omega)
  rw [← ha] at si
  rw [← hb] at sj
  set xi := (if a.2 then P.endOf false 0 else P.endOf true 1) with hxi
  set xj := (if b.2 then P.endOf false 1 else P.endOf true 0) with hxj
  have hent : entrances dir P = [xi, xj] := by
    rw [hxi, hxj, ha, hb]
    cases o <;> simp [entrances, hk]
  rw [hent]
  cases o
  · -- first the upper strand, at the lower right
    have h₁ := Threads.extend (A := A ++ [(i, a.2)])
      (A' := A' ++ [entrance dir (P.lowerPoint 0)]) (i := j) (d := b.2) (B := B) (B' := B')
      (y := entrance dir (P.lowerPoint 1)) (σ := σ) (by simpa using hs) (by simp [hlen]) sj
    have h₂ := Threads.extend (A := A) (A' := A') (i := i) (d := a.2)
      (B := (j, b.2) :: B) (B' := entrance dir (P.upperPoint 0) :: B')
      (y := entrance dir (P.lowerPoint 0)) (by simpa using h₁) hlen si
    refine ⟨_, h₂.swap hlen, ?_, fun {k H} _ _ _ D φ f hf => ?_⟩
    · rw [total_extend, total_extend, add_assoc]
      exact congrArg (total σ + ·) (add_comm ({xj} : Multiset (ℕ × Bool × ℕ)) {xi})
    have hf₂ := (hf.extend j b.2 xj (entrance dir (P.upperPoint 0))).extend i a.2 xi
      (entrance dir (P.upperPoint 1))
    have li : D.lit w φ xi = D.leg a.2 (φ P.key).1 := by
      rw [hxi]
      cases a.2 <;> simp [D.lit_endOf φ hP (side := true) (loc := 1) (by omega),
        D.lit_endOf φ hP (side := false) (loc := 0) (by omega), hk, Elementary.over]
    have lj : D.lit w φ xj = D.leg b.2 (φ P.key).2 := by
      rw [hxj]
      cases b.2 <;> simp [D.lit_endOf φ hP (side := true) (loc := 0) (by omega),
        D.lit_endOf φ hP (side := false) (loc := 1) (by omega), hk, Elementary.over]
    rw [li, lj] at hf₂
    exact hf₂
  · -- first the upper strand, at the lower left
    have h₁ := Threads.extend (A := A) (A' := A') (i := i) (d := a.2)
      (B := (j, b.2) :: B) (B' := entrance dir (P.lowerPoint 1) :: B')
      (y := entrance dir (P.lowerPoint 0)) hs hlen si
    have h₂ := Threads.extend (A := A ++ [(i, a.2)])
      (A' := A' ++ [entrance dir (P.upperPoint 1)]) (i := j) (d := b.2) (B := B) (B' := B')
      (y := entrance dir (P.lowerPoint 1)) (by simpa using h₁) (by simp [hlen]) sj
    refine ⟨_, Threads.swap (y := entrance dir (P.upperPoint 1))
      (y' := entrance dir (P.upperPoint 0)) (by simpa using h₂) hlen, ?_,
      fun {k H} _ _ _ D φ f hf => ?_⟩
    · rw [total_extend, total_extend, add_assoc]
      rfl
    have hf₂ := (hf.extend i a.2 xi (entrance dir (P.upperPoint 1))).extend j b.2 xj
      (entrance dir (P.upperPoint 0))
    have li : D.lit w φ xi = D.leg a.2 (φ P.key).2 := by
      rw [hxi]
      cases a.2 <;> simp [D.lit_endOf φ hP (side := true) (loc := 1) (by omega),
        D.lit_endOf φ hP (side := false) (loc := 0) (by omega), hk, Elementary.over]
    have lj : D.lit w φ xj = D.leg b.2 (φ P.key).1 := by
      rw [hxj]
      cases b.2 <;> simp [D.lit_endOf φ hP (side := true) (loc := 0) (by omega),
        D.lit_endOf φ hP (side := false) (loc := 1) (by omega), hk, Elementary.over]
    rw [li, lj] at hf₂
    exact hf₂

/-- A minimum starts a piece with its bead. -/
private theorem threads_cup (hP : P.Mem w) (ho : P.Oriented dir) (hk : P.kind = Elementary.min)
    {l r : List (TangleEnd κ)} {a : TangleEnd κ} (hl : l.length = P.leftPoints.length)
    (ha : a.2 = (dir (P.upperPoint 0)).2) (p : StrandTrace s (l ++ ([] ++ r)))
    {σ : Fin p.numPieces → Strand}
    (hs : Threads w (lineEnds p ++ lineBottom p) ((P.below ++ bp).map (entrance dir)) σ) :
    ∃ σ' : Fin (p.numPieces + 1) → Strand,
      Threads w (List.append (α := Fin (p.numPieces + 1) × Bool) (lineEnds (p.addCup l r a))
        (lineBottom (p.addCup l r a))) ((P.above ++ bp).map (entrance dir)) σ' ∧
      total σ' = total σ + entrances dir P ∧
      ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H] [Algebra k H] (D : BeadData k H)
        (φ : ℕ × ℕ → H × H) (f : Fin p.numPieces → TensorAlgebra k H), D.Agree w φ σ f →
          D.Agree w φ σ' (Fin.snoc f (D.cup ((), a.2)) :
            Fin (p.numPieces + 1) → TensorAlgebra k H) := by
  have e0 : P.kind.ends false = 0 := by simp [hk, Elementary.ends]
  have e1 : P.kind.ends true = 2 := by simp [hk, Elementary.ends]
  set A := (lineEnds p).take l.length with hA
  set B := (lineEnds p).drop l.length ++ lineBottom p with hB
  set A' := P.leftPoints.map (entrance dir) with hA'
  set B' := (P.rightPoints ++ bp).map (entrance dir) with hB'
  have hlen : A.length = A'.length := by simp [hA, hA', ← hl, length_lineEnds]
  have hE : lineEnds p ++ lineBottom p = A ++ B :=
    (congrArg (· ++ lineBottom p) (List.take_append_drop _ _).symm).trans (List.append_assoc _ _ _)
  rw [show List.append (α := Fin (p.numPieces + 1) × Bool) (lineEnds (p.addCup l r a))
      (lineBottom (p.addCup l r a)) = A.map (Prod.map Fin.castSucc _root_.id) ++
        (Fin.last _, a.2) :: (Fin.last _, !a.2) :: B.map (Prod.map Fin.castSucc _root_.id) from
    (congrArg₂ List.append (lineEnds_addCup l r a p) (lineBottom_addCup l r a p)).trans
      ((List.append_assoc _ _ _).trans (by simp [A, B]; rfl))]
  have hbelow : (P.below ++ bp).map (entrance dir) = A' ++ B' := by
    simp [Piece.below, e0, hA', hB']
  have habove : (P.above ++ bp).map (entrance dir) =
      A' ++ entrance dir (P.upperPoint 0) :: entrance dir (P.upperPoint 1) :: B' := by
    simp [Piece.above, e1, List.range_succ, hA', hB']
  rw [hE, hbelow] at hs
  rw [habove]
  cases hd : a.2
  · have h0 : (dir (P.pointOf true 0)).2 = !true := by simpa [Piece.pointOf, ← ha] using hd
    have hseg := isSegment_through hP ho (side := true) (loc := 0) (by omega) h0
    rw [show P.kind.through (true, 0) = (true, 1) by simp [hk, Elementary.through]] at hseg
    refine ⟨_, hs.cup hlen false
      (s := ⟨entrance dir (P.upperPoint 0), entrance dir (P.upperPoint 1), [P.endOf true 0]⟩)
      hseg, ?_, fun {k H} _ _ _ D φ f hf => ?_⟩
    · rw [total_snoc]
      simp [entrances, hk, ← ha, hd]
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp [BeadData.word_singleton, BeadData.cup, D.lit_endOf φ hP (side := true) (loc := 0)
        (by omega), hk]
    | cast i => simpa using hf i
  · have h1 : (dir (P.pointOf true 1)).2 = !true := by
      have := dir_through ho (side := true) (loc := 0) (by omega)
      simpa [hk, Elementary.through, Piece.pointOf, ← ha, hd] using this
    have hseg := isSegment_through hP ho (side := true) (loc := 1) (by omega) h1
    rw [show P.kind.through (true, 1) = (true, 0) by simp [hk, Elementary.through]] at hseg
    refine ⟨_, hs.cup hlen true
      (s := ⟨entrance dir (P.upperPoint 1), entrance dir (P.upperPoint 0), [P.endOf true 1]⟩)
      hseg, ?_, fun {k H} _ _ _ D φ f hf => ?_⟩
    · rw [total_snoc]
      simp [entrances, hk, ← ha, hd]
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp [BeadData.word_singleton, BeadData.cup, D.lit_endOf φ hP (side := true) (loc := 1)
        (by omega), hk]
    | cast i => simpa using hf i

/-- A maximum joins two pieces through its bead, or closes one up. -/
private theorem threads_cap (hP : P.Mem w) (ho : P.Oriented dir) (hk : P.kind = Elementary.max)
    {l r : List (TangleEnd κ)} {a : TangleEnd κ} (hl : l.length = P.leftPoints.length)
    (ha : a.2 = (dir (P.lowerPoint 0)).2) :
    ∀ (p : StrandTrace s (l ++ ([a, a.flip] ++ r))) {σ : Fin p.numPieces → Strand},
    Threads w (lineEnds p ++ lineBottom p) ((P.below ++ bp).map (entrance dir)) σ →
    ∃ σ' : Fin (p.addCap l r a).numPieces → Strand,
      Threads w (lineEnds (p.addCap l r a) ++ lineBottom (p.addCap l r a))
        ((P.above ++ bp).map (entrance dir)) σ' ∧
      total σ' = total σ + entrances dir P ∧
      ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H] [Algebra k H] (D : BeadData k H)
        (φ : ℕ × ℕ → H × H) (f : Fin p.numPieces → TensorAlgebra k H), D.Agree w φ σ f →
          D.Agree w φ σ' (capWords l r a (D.cap ((), a.2)) p f) := by
  have e0 : P.kind.ends false = 2 := by simp [hk, Elementary.ends]
  have e1 : P.kind.ends true = 0 := by simp [hk, Elementary.ends]
  rintro ⟨_ | n, top, bot⟩
  · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  set p : StrandTrace s (l ++ ([a, a.flip] ++ r)) := ⟨n + 1, top, bot⟩ with hp
  intro σ hs
  set A := (lineEnds p).take l.length with hA
  set B := (lineEnds p).drop (l.length + 2) ++ lineBottom p with hB
  set A' := P.leftPoints.map (entrance dir) with hA'
  set B' := (P.rightPoints ++ bp).map (entrance dir) with hB'
  set i := top (middle l [a, a.flip] r ⟨0, by simp⟩) with hi
  set j := top (middle l [a, a.flip] r ⟨1, by simp⟩) with hj
  have hlen : A.length = A'.length := by simp [hA, hA', ← hl, length_lineEnds]
  have hE : lineEnds p ++ lineBottom p = A ++ (i, a.2) :: (j, !a.2) :: B :=
    (congrArg (· ++ lineBottom p) (lineEnds_eq_cons_cons l r a a.flip p)).trans
      (List.append_assoc _ _ _)
  have hbelow : (P.below ++ bp).map (entrance dir) =
      A' ++ entrance dir (P.lowerPoint 0) :: entrance dir (P.lowerPoint 1) :: B' := by
    simp [Piece.below, e0, List.range_succ, hA', hB']
  have habove : (P.above ++ bp).map (entrance dir) = A' ++ B' := by
    simp [Piece.above, e1, hA', hB']
  rw [hE, hbelow] at hs
  rw [habove]
  set x := (if a.2 then P.endOf false 0 else P.endOf false 1) with hx
  have hent : entrances dir P = [x] := by
    rw [hx, ha]
    simp [entrances, hk]
  have hseg : if a.2 then
      IsSegment w (entrance dir (P.lowerPoint 0)) [x] (entrance dir (P.lowerPoint 1))
      else IsSegment w (entrance dir (P.lowerPoint 1)) [x] (entrance dir (P.lowerPoint 0)) := by
    cases hd : a.2
    · have h1 : (dir (P.pointOf false 1)).2 = !false := by
        have := dir_through ho (side := false) (loc := 0) (by omega)
        simpa [hk, Elementary.through, Piece.pointOf, ← ha, hd] using this
      have := isSegment_through hP ho (side := false) (loc := 1) (by omega) h1
      simpa [hk, Elementary.through, Piece.pointOf, hx, hd] using this
    · have h0 : (dir (P.pointOf false 0)).2 = !false := by
        simpa [Piece.pointOf, ← ha] using hd
      have := isSegment_through hP ho (side := false) (loc := 0) (by omega) h0
      simpa [hk, Elementary.through, Piece.pointOf, hx, hd] using this
  have hlit : ∀ {k : Type u₁} {H : Type u₂} [CommRing k] [Ring H] [Algebra k H] (D : BeadData k H)
      (φ : ℕ × ℕ → H × H), D.lit w φ x = D.cap ((), a.2) := fun {k H} _ _ _ D φ => by
    rw [hx]
    cases hd : a.2 <;> simp [BeadData.cap, D.lit_endOf φ hP (side := false) (loc := 0)
      (by omega), D.lit_endOf φ hP (side := false) (loc := 1) (by omega), hk]
  by_cases hij : i = j
  · obtain ⟨e, he⟩ := lineEnds_addCap_eq l r a top bot hij
    rw [← hij] at hs
    refine ⟨_, (hs.close hlen hseg).cast e he, ?_, fun {k H} _ _ _ D φ f hf => ?_⟩
    · rw [total_cast, total_extend, hent]
      rfl
    · rw [capWords, dif_pos hij]
      have := hf.extend i true x (σ i).start
      rw [hlit] at this
      exact fun y => this (Fin.cast e y)
  · obtain ⟨e, he⟩ := lineEnds_addCap_ne l r a top bot hij
    refine ⟨_, (hs.join hlen hij hseg).cast e he, ?_, fun {k H} _ _ _ D φ f hf => ?_⟩
    · rw [total_cast, total_join, hent]
      rfl
    rw [capWords, dif_neg hij]
    intro y
    simp only [Function.comp_apply]
    set y' := Fin.cast e y
    by_cases hy : y' = absorb i j hij i
    · rw [hy, Function.update_self, Function.update_self, absorb_of_ne i j hij hij]
      cases hd : a.2 <;>
        simp [Strand.join, Strands.joinFst, Strands.joinSnd, BeadData.word, hf _, hlit, hd,
          mul_assoc] <;> rfl
    · rw [Function.update_of_ne hy, Function.update_of_ne hy]
      exact hf _

/-- The open ends of a line split at a point given by the directions on the line. -/
private theorem exists_lineEnds_eq_cons {t : List (TangleEnd κ)} (p : StrandTrace s t)
    {L₁ L₂ : List (ℕ × ℕ)} {x : ℕ × ℕ}
    (ht : t.map Prod.snd = (L₁ ++ x :: L₂).map fun y => (dir y).2) :
    ∃ (i : Fin p.numPieces) (A B : List (Fin p.numPieces × Bool)),
      lineEnds p = A ++ (i, (dir x).2) :: B ∧ A.length = L₁.length := by
  have hlen : L₁.length < t.length := by
    have := congrArg List.length ht
    simp only [List.length_map, List.length_append, List.length_cons] at this
    omega
  have hx : (t[L₁.length]).2 = (dir x).2 := by
    have := List.getElem_of_eq ht (i := L₁.length) (by simpa using hlen)
    simpa using this
  refine ⟨p.top ⟨L₁.length, hlen⟩, (lineEnds p).take L₁.length,
    (lineEnds p).drop (L₁.length + 1), ?_, by simp [length_lineEnds, hlen.le]⟩
  conv_lhs =>
    rw [← List.take_append_drop L₁.length (lineEnds p),
      List.drop_eq_getElem_cons (by rwa [length_lineEnds]), getElem_lineEnds, hx]

/-- Along the slices of a chain of pieces the numbered pieces of strand follow the strands, and
their formal words stay the products of the beads along these, summed over the summands at the
crossings. -/
theorem exists_threads_addWord :
    ∀ (l : List Piece) {L L' : List (ℕ × ℕ)}, IsPieceChain L l L' → (∀ P ∈ l, P.Mem w) →
      (∀ P ∈ l, P.Oriented dir) → (l.map Piece.key).Nodup →
      ∀ {t u : List (TangleEnd κ)} {v : List (Slice κ (NoCoupon κ))},
        t.map (Prod.map (fun _ => ()) id) = L.map dir →
        v.map (Slice.colourStrands fun _ => ()) = toSlices dir l → ∀ (h : IsPath t v u)
          (p : StrandTrace s t) (σ : Fin p.numPieces → Strand),
          Threads w (lineEnds p ++ lineBottom p) ((L ++ bp).map (entrance dir)) σ →
          ∃ σ' : Fin (StrandTrace.addWord v h p).numPieces → Strand,
            Threads w (lineEnds (StrandTrace.addWord v h p) ++
              lineBottom (StrandTrace.addWord v h p)) ((L' ++ bp).map (entrance dir)) σ' ∧
            total σ' = total σ + (l.flatMap (entrances dir) : Multiset (ℕ × Bool × ℕ)) ∧
            ∀ {k : Type u₁} {H : Type u₂} {ι : Type u₃} [CommRing k] [Ring H] [Algebra k H]
              (D : BeadData k H) (S : Bool → Finset ι) (x y : Bool → ι → H) (φ : ℕ × ℕ → H × H)
              (f : Fin p.numPieces → TensorAlgebra k H),
              (∀ φ', (∀ c, c ∉ l.map Piece.key → φ' c = φ c) → D.Agree w φ' σ f) →
              labelSum D.leg (fun a => D.cup ((), a.2)) (fun a => D.cap ((), a.2)) S x y v h p f =
                keySum S x y l (fun φ' => PiTensorProduct.tprod k fun i =>
                  D.word w φ' (σ' i).seg) φ := by
  intro l
  induction l with
  | nil =>
    intro L L' hL _ _ _ t u v _ hv h p σ hs
    obtain rfl : L = L' := hL
    obtain rfl : v = [] := List.map_eq_nil_iff.1 hv
    obtain rfl : t = u := h
    refine ⟨σ, hs, (add_zero (total σ)).symm, fun {k H ι} _ _ _ D S x y φ f hf => ?_⟩
    exact congrArg (PiTensorProduct.tprod k) (funext (hf φ fun c _ => rfl))
  | cons P l ih =>
    intro L L' hL hmem hor hnd t u v ht hv h p σ hs
    obtain ⟨rfl, hL⟩ := hL
    have hP := hmem P List.mem_cons_self
    have ho := hor P List.mem_cons_self
    have hmem' : ∀ Q ∈ l, Q.Mem w := fun Q hQ => hmem Q (List.mem_cons_of_mem _ hQ)
    have hor' : ∀ Q ∈ l, Q.Oriented dir := fun Q hQ => hor Q (List.mem_cons_of_mem _ hQ)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hpath := P.isPath_slices ho
    have htotal : ∀ M : Multiset (ℕ × Bool × ℕ),
        M + entrances dir P + (l.flatMap (entrances dir) : Multiset (ℕ × Bool × ℕ)) =
          M + ((P :: l).flatMap (entrances dir) : Multiset (ℕ × Bool × ℕ)) := fun M => by
      rw [add_assoc, Multiset.coe_add, List.flatMap_cons]
    -- the slice of the piece in the diagram
    have hslice : ∀ g : Generator Unit (NoCoupon Unit), P.gen dir = some g →
        ∃ y v', v = y :: v' ∧ v'.map (Slice.colourStrands fun _ => ()) = toSlices dir l ∧
          (y.colourStrands (fun _ => ()) : Slice Unit (NoCoupon Unit)) =
            ⟨P.leftPoints.map dir, g, P.rightPoints.map dir⟩ ∧
          y.tgt.map (Prod.map (fun _ => ()) id) = P.above.map dir := by
      intro g hg
      have hone : P.slices dir = [⟨P.leftPoints.map dir, g, P.rightPoints.map dir⟩] := by
        simp [Piece.slices, hg]
      rw [toSlices, List.flatMap_cons, hone, List.singleton_append] at hv
      obtain ⟨y, v', rfl, hy, hv'⟩ := List.map_eq_cons_iff.1 hv
      refine ⟨y, v', rfl, hv', hy, ?_⟩
      rw [hone] at hpath
      rw [← Slice.tgt_colourStrands (Coupon := NoCoupon Unit), hy]
      exact hpath.2
    have hdir : t.map Prod.snd = P.below.map fun y => (dir y).2 := by
      have := congrArg (List.map Prod.snd) ht
      simpa [List.map_map, Function.comp_def] using this
    rcases hk : P.kind with _ | _ | _ | _ | _
    case id =>
      have hnone : P.slices dir = [] := by simp [Piece.slices, Piece.gen, hk]
      rw [hnone] at hpath
      have hba : P.below.map dir = P.above.map dir := hpath
      obtain ⟨i, A, B, hE, hA⟩ := exists_lineEnds_eq_cons (dir := dir) p (L₁ := P.leftPoints)
        (x := P.lowerPoint 0) (L₂ := P.rightPoints)
        (hdir.trans (by simp [Piece.below, hk, Elementary.ends, List.range_succ]))
      have hE' : lineEnds p ++ lineBottom p =
          A ++ (i, (dir (P.lowerPoint 0)).2) :: (B ++ lineBottom p) := by
        rw [hE, List.append_assoc]
        rfl
      rw [hE'] at hs
      obtain ⟨σ₁, hs₁, htot₁, hf₁⟩ := threads_id hP ho hk hA hs
      rw [← hE'] at hs₁
      obtain ⟨σ', hs', htot, hf'⟩ := ih hL hmem' hor' hnd.2 (ht.trans hba)
        (hv.trans (by simp [toSlices, hnone])) h p σ₁ hs₁
      refine ⟨σ', hs', htot.trans ((congrArg (· + _) htot₁).trans (htotal _)),
        fun {k H ι} _ _ _ D S x y φ f hf => ?_⟩
      rw [keySum]
      simp only [hk]
      exact hf' D S x y φ f fun φ' hφ' => hf₁ D φ' f (hf φ' fun c hc => hφ' c fun hc' =>
        hc (List.mem_cons_of_mem _ hc'))
    case max =>
      obtain ⟨y, v', rfl, hv', hy, htgt⟩ := hslice (.cap (dir (P.lowerPoint 0)))
        (by simp only [Piece.gen, hk])
      obtain ⟨l', a, r', rfl, hl', ha, -⟩ := exists_of_colourStrands_eq_cap hy
      have hlen : l'.length = P.leftPoints.length := by simpa using congrArg List.length hl'
      obtain ⟨h₁, h₂⟩ := h
      cases h₁
      obtain ⟨σ₁, hs₁, htot₁, hf₁⟩ := threads_cap hP ho hk
        hlen (congrArg Prod.snd ha) p hs
      obtain ⟨σ', hs', htot, hf'⟩ := ih hL hmem' hor' hnd.2 htgt hv' h₂
        (StrandTrace.addCap _ _ _ p) σ₁ hs₁
      refine ⟨σ', hs', htot.trans ((congrArg (· + _) htot₁).trans (htotal _)),
        fun {k H ι} _ _ _ D S x y φ f hf => ?_⟩
      rw [keySum]
      simp only [hk]
      exact hf' D S x y φ _ fun φ' hφ' => hf₁ D φ' f (hf φ' fun c hc => hφ' c fun hc' =>
        hc (List.mem_cons_of_mem _ hc'))
    case min =>
      obtain ⟨y, v', rfl, hv', hy, htgt⟩ := hslice (.cup (dir (P.upperPoint 0)))
        (by simp only [Piece.gen, hk])
      obtain ⟨l', a, r', rfl, hl', ha, -⟩ := exists_of_colourStrands_eq_cup hy
      have hlen : l'.length = P.leftPoints.length := by simpa using congrArg List.length hl'
      obtain ⟨h₁, h₂⟩ := h
      cases h₁
      obtain ⟨σ₁, hs₁, htot₁, hf₁⟩ := threads_cup hP ho hk
        hlen (congrArg Prod.snd ha) p hs
      obtain ⟨σ', hs', htot, hf'⟩ := ih hL hmem' hor' hnd.2 htgt hv' h₂
        (StrandTrace.addCup _ _ _ p) σ₁ hs₁
      refine ⟨σ', hs', htot.trans ((congrArg (· + _) htot₁).trans (htotal _)),
        fun {k H ι} _ _ _ D S x y φ f hf => ?_⟩
      rw [keySum]
      simp only [hk]
      exact hf' D S x y φ _ fun φ' hφ' => hf₁ D φ' f (hf φ' fun c hc => hφ' c fun hc' =>
        hc (List.mem_cons_of_mem _ hc'))
    all_goals
      obtain ⟨o, hko⟩ : ∃ o : Bool,
          P.kind = if o then Elementary.crossPos else Elementary.crossNeg :=
        ⟨P.kind == Elementary.crossPos, by rw [hk]; rfl⟩
      obtain ⟨y, v', rfl, hv', hy, htgt⟩ := hslice
        (.crossing (dir (P.lowerPoint 0)) (dir (P.lowerPoint 1)) o)
        (by cases o <;> simp [Piece.gen, hko])
      obtain ⟨l', a, b, r', rfl, hl', ha, hb, -⟩ := exists_of_colourStrands_eq_crossing hy
      have hlen : l'.length = P.leftPoints.length := by simpa using congrArg List.length hl'
      obtain ⟨h₁, h₂⟩ := h
      cases h₁
      obtain ⟨σ₁, hs₁, htot₁, hf₁⟩ := threads_crossing hP ho o hko
        hlen (congrArg Prod.snd ha) (congrArg Prod.snd hb)
        p hs
      obtain ⟨σ', hs', htot, hf'⟩ := ih hL hmem' hor' hnd.2 htgt hv' h₂
        (StrandTrace.addCrossing _ _ _ _ p) σ₁ hs₁
      refine ⟨σ', hs', htot.trans ((congrArg (· + _) htot₁).trans (htotal _)),
        fun {k H ι} _ _ _ D S x y φ f hf => ?_⟩
      rw [keySum]
      simp only [hk]
      cases o <;> first
        | exact absurd (hk.symm.trans hko) (by decide)
        | skip
      refine Finset.sum_congr rfl fun e _ => hf' D S x y _ _ fun φ' hφ' => ?_
      have hkey := (hφ' P.key hnd.1).trans (Function.update_self _ _ _)
      have := hf₁ D φ' f (hf φ' fun c hc => by
        rw [hφ' c fun hc' => hc (List.mem_cons_of_mem _ hc'), Function.update_of_ne]
        exact fun hc' => hc (hc' ▸ List.mem_cons_self))
      rw [hkey] at this
      exact this

/-- The union of the entrances of the numbered pieces of strand. -/
private theorem coe_flatten_ofFn_seg : ∀ {n : ℕ} (σ : Fin n → Strand),
    ((List.ofFn fun i => (σ i).seg).flatten : Multiset (ℕ × Bool × ℕ)) = total σ
  | 0, _ => by simp [total]
  | n + 1, σ => by
    rw [List.ofFn_succ, List.flatten_cons, ← Multiset.coe_add,
      coe_flatten_ofFn_seg fun i => σ i.succ, total, total, Fin.sum_univ_succ]

/-- The entrances of the pieces of a word are ends of it. -/
theorem isEnd_of_mem_entrances {x : ℕ × Bool × ℕ}
    (hx : x ∈ (wordPieces 0 w).flatMap (entrances dir)) : IsEnd w x := by
  obtain ⟨P, hP, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨side, loc, hl, rfl⟩ := exists_endOf_of_mem_entrances hx
  exact (mem_of_mem_wordPieces hP).isEnd hl

/-- The numbered strands of a sliced diagram without end points on its upper line are walks in a
word that draws it, which pass every strand of every piece once in its direction. The decoration of
the diagram is the sum, over a summand at each crossing, of the tensors of the products of the beads
along these walks. -/
theorem exists_walks (hw : IsSliced w s.length 0) (ho : ∀ P ∈ wordPieces 0 w, P.Oriented dir)
    (hb : (linePoints w.length s.length).map dir = s.map (Prod.map (fun _ => ()) id))
    {d : SlicedTangle κ (NoCoupon κ) s []}
    (hd : toSlices dir (wordPieces 0 w) = d.slices.map (Slice.colourStrands fun _ => ())) :
    ∃ g : Fin d.strandTrace.numPieces → ℕ × Bool × ℕ,
      (List.ofFn fun i => orbit w (g i)).flatten.Perm
        ((wordPieces 0 w).flatMap (entrances dir)) ∧ (∀ i, g i ∈ orbit w (g i)) ∧
      ∀ {k : Type u₁} {H : Type u₂} {ι : Type u₃} [CommRing k] [Ring H] [Algebra k H]
        (D : BeadData k H) (cr : Bool → H ⊗[k] H) (S : Bool → Finset ι) (x y : Bool → ι → H)
        (_ : ∀ o, cr o = ∑ e ∈ S o, x o e ⊗ₜ[k] y o e) (φ : ℕ × ℕ → H × H),
        decorate D.leg cr (fun a => D.cup ((), a.2)) (fun a => D.cap ((), a.2)) d =
          keySum S x y (wordPieces 0 w)
            (fun φ' => PiTensorProduct.tprod k fun i => D.word w φ' (orbit w (g i))) φ := by
  have hdir : ∀ j : Fin s.length, (dir (w.length, j.1)).2 = (s.get j).2 := fun j => by
    have := List.getElem_of_eq hb (i := j.1) (by simp [linePoints])
    simpa [linePoints] using congrArg Prod.snd this
  let σ₀ : Fin (StrandTrace.initial s).numPieces → Strand := fun j =>
    ⟨entrance dir (w.length, j.1), entrance dir (w.length, j.1), []⟩
  have h₀ : Threads w (lineEnds (StrandTrace.initial s) ++ lineBottom (StrandTrace.initial s))
      ((linePoints w.length s.length ++ linePoints w.length s.length).map (entrance dir)) σ₀ := by
    have hmem : ∀ e : Fin s.length × Bool,
        e ∈ lineEnds (StrandTrace.initial s) ++ lineBottom (StrandTrace.initial s) := by
      rintro ⟨i, b⟩
      by_cases hb : b = (s.get i).2
      · exact List.mem_append_left _ (List.mem_ofFn.2 ⟨i, by subst hb; rfl⟩)
      · exact List.mem_append_right _ (List.mem_ofFn.2 ⟨i, by rw [Bool.eq_not_of_ne hb]; rfl⟩)
    refine ⟨?_, fun e _ => hmem _, ?_, fun i => rfl, fun i hi => absurd (hmem _) hi⟩
    · refine List.Nodup.append (List.nodup_ofFn.2 fun i j h => congrArg Prod.fst h)
        (List.nodup_ofFn.2 fun i j h => congrArg Prod.fst h) fun e h₁ h₂ => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h₁
      obtain ⟨j, hj⟩ := List.mem_ofFn.1 h₂
      obtain ⟨h₃, h₄⟩ := Prod.mk.inj hj
      obtain rfl : j = i := h₃
      simp at h₄
    · rw [List.map_append, List.map_append]
      congr 1 <;>
        refine List.ext_getElem (by simp [lineEnds, lineBottom, linePoints]) fun i h₁ h₂ => ?_ <;>
        simp [lineEnds, lineBottom, linePoints, Strand.endAt, σ₀, StrandTrace.initial,
          StrandTrace.top, StrandTrace.bottom]
  obtain ⟨σ, hσ, htot, hf⟩ := exists_threads_addWord.{u₁, u₂, u₃}
    (bp := linePoints w.length s.length)
    (wordPieces 0 w) (isPieceChain_wordPieces w 0 s.length 0 hw)
    (fun P hP => mem_of_mem_wordPieces hP) ho (nodup_key_wordPieces w 0)
    (by rw [Nat.zero_add]; exact hb.symm) hd.symm d.isPath (StrandTrace.initial s) σ₀
    (by rw [Nat.zero_add]; exact h₀)
  change Fin d.strandTrace.numPieces → Strand at σ
  change Threads w (lineEnds d.strandTrace ++ lineBottom d.strandTrace) _ σ at hσ
  have hperm : (List.ofFn fun i => (σ i).seg).flatten.Perm
      ((wordPieces 0 w).flatMap (entrances dir)) := by
    rw [← Multiset.coe_eq_coe]
    refine (coe_flatten_ofFn_seg σ).trans (htot.trans ?_)
    simp [total, σ₀]
  have hnd : (List.ofFn fun i => (σ i).seg).flatten.Nodup := by
    refine hperm.nodup_iff.2 (List.nodup_iff_count_le_one.2 fun y => ?_)
    by_cases hy : y ∈ (wordPieces 0 w).flatMap (entrances dir)
    · rw [← countP_flatMap_entrances dir (isEnd_of_mem_entrances hy)]
      exact List.countP_mono_left fun x _ hx => by simpa using Or.inl (eq_of_beq hx)
    · rw [List.count_eq_zero_of_not_mem hy]
      exact Nat.zero_le 1
  -- the two open ends of a piece lie on the lowest line
  rw [List.eq_nil_of_length_eq_zero (length_lineEnds d.strandTrace), List.nil_append] at hσ
  have hopen : ∀ i b, (i, b) ∈ lineBottom d.strandTrace → ∃ q, (σ i).endAt b =
      if b then (w.length, true, q) else (w.length - 1, false, q) := by
    intro i b hi
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hj
    refine ⟨j.1, ?_⟩
    have := List.getElem_of_eq hσ.ends (i := j.1) (by simp [lineBottom])
    simp only [lineBottom, linePoints, List.getElem_map, List.getElem_ofFn, List.range_zero,
      List.map_nil, List.nil_append, List.getElem_range] at this
    rw [this, entrance, hdir]
    cases (s.get j).2 <;> rfl
  have hboth : ∀ i, (σ i).seg ≠ [] ∧
      ((σ i).stop = (σ i).start ∨ w.length ≤ (σ i).stop.1) := by
    intro i
    by_cases hi : (i, true) ∈ lineBottom d.strandTrace
    · obtain ⟨q, hq⟩ := hopen i true hi
      obtain ⟨q', hq'⟩ := hopen i false (hσ.both _ hi)
      have h₁ : (σ i).stop = (w.length, true, q) := hq
      have h₂ : (σ i).start = (w.length - 1, false, q') := hq'
      refine ⟨fun hnil => ?_, Or.inr (by rw [h₁])⟩
      have := hσ.segs i
      rw [hnil, h₁, h₂] at this
      exact Bool.false_ne_true (congrArg (fun z => z.2.1) (show _ = _ from this))
    · exact ⟨(hσ.closed i hi).1, Or.inl (hσ.closed i hi).2⟩
  have horbit : ∀ i, orbit w (σ i).start = (σ i).seg := fun i => by
    have hmem : ∀ x ∈ (σ i).seg, x ∈ (List.ofFn fun i => (σ i).seg).flatten := fun x hx =>
      List.mem_flatten.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, hx⟩
    exact orbit_eq_of_isSegment hw (hσ.segs i) (hboth i).1
      ((List.nodup_flatten.1 hnd).1 _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      (fun x hx => isEnd_of_mem_entrances (hperm.mem_iff.1 (hmem x hx))) (hboth i).2
  refine ⟨fun i => (σ i).start, ?_, fun i => ?_, fun {k H ι} _ _ _ D cr S x y hxy φ => ?_⟩
  · simpa only [horbit] using hperm
  · obtain ⟨x, l, hx⟩ := List.exists_cons_of_ne_nil (hboth i).1
    have h := hσ.segs i
    rw [horbit, hx]
    rw [hx] at h
    exact h.1 ▸ List.mem_cons_self
  · simp only [horbit]
    exact (addWord_elementary D.leg cr _ _ S x y hxy _ _ _ _).trans
      (hf D S x y φ _ fun φ' _ i => by simp [σ₀, BeadData.word])

end Published3.Links.DiagramBeads

end
