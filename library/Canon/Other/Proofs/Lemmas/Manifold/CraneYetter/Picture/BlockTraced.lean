import Canon.Other.Proofs.Lemmas.Knot.Tangle.TracedArc
import Canon.Other.Proofs.Lemmas.Manifold.CraneYetter.BlockShadow
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Block

/-!
# The block of a 4-simplex traced

A link that runs along ten curves with the crossings of a block, met along each curve in the
order of the word of the block, and with no other double point on them, traces that word from
nothing to the twenty ends. For a negative block the curves are taken against the arcs, so that
the crossings come in the same order.

## Main definitions

* `Canon.CraneYetter.IsBlockTrace`: what the ten curves must satisfy;
* `Canon.CraneYetter.blockEnds`, `Canon.CraneYetter.blockCrossingPair`: ends and crossings.

## Main results

* `Canon.CraneYetter.IsBlockTrace.traced_positiveBlock`,
  `Canon.CraneYetter.IsBlockTrace.traced_negativeBlock`.
-/

noncomputable section

namespace Canon.CraneYetter

open Set SlicedTangle

universe v

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The arc and the end of the places on the top line of a block from the left, the last end at
`true`, the curves taken as in `IsBlockTrace`. -/
def blockEnds (b : Bool) : List (Fin 10 × Bool) :=
  let l := [(0, false), (1, false), (2, true), (4, true), (2, false), (3, false), (7, true),
    (5, true), (4, false), (5, false), (6, true), (8, true), (6, false), (7, false), (9, true),
    (1, true), (8, false), (9, false), (3, true), (0, true)]
  if b then l else l.reverse

/-- The upper and the lower point of a crossing of a block. -/
def blockCrossingPair (c : Fin 10 → ℝ → E) (time : Fin 10 → Fin 10 → ℝ) (k : Fin 10) : E × E :=
  (c (arcCrossing k).1 (time (arcCrossing k).1 k), c (arcCrossing k).2 (time (arcCrossing k).2 k))

/-- The point of an end of a curve. -/
def endPoint (c : Fin 10 → ℝ → E) (p : Fin 10 × Bool) : E :=
  c p.1 (if p.2 then 7 / 2 else -5 / 2)

/-- Ten curves of the link with the crossings of a block at the times `time`: the link runs along
them as the sign of the block says, they have no other double points, they meet the crossings in
the order of the word, and at each of them the arc on top is the higher one and the velocities
are an anticlockwise pair where `crossingLeft` says so. -/
structure IsBlockTrace (K : Link) (b : Bool) (c : Fin 10 → ℝ → E)
    (time : Fin 10 → Fin 10 → ℝ) : Prop where
  follows : ∀ j, K.Follows b (c j) (Icc (-5 / 2) (7 / 2))
  injOn : ∀ j, InjOn (c j) (Icc (-5 / 2) (7 / 2))
  simple : ∀ j, ∀ s ∈ Icc (-5 / 2 : ℝ) (7 / 2),
    (∀ k ∈ arcVisits j, s ≠ time j k) → K.IsSimplePoint (c j s)
  time_mem : ∀ j, ∀ k ∈ arcVisits j, time j k ∈ Ioo (0 : ℝ) 1
  ordered : ∀ j, ((arcVisits j).map (time j)).Pairwise (· < ·)
  ground_eq : ∀ k, groundPoint (blockCrossingPair c time k).1 =
    groundPoint (blockCrossingPair c time k).2
  height_lt : ∀ k, (blockCrossingPair c time k).2 2 < (blockCrossingPair c time k).1 2
  cross : ∀ k, ∃ v w,
    HasDerivAt (fun s => groundPoint (c (arcCrossing k).1 s)) v (time (arcCrossing k).1 k) ∧
    HasDerivAt (fun s => groundPoint (c (arcCrossing k).2 s)) w (time (arcCrossing k).2 k) ∧
    if crossingLeft b k then 0 < Link.planeCross v w else Link.planeCross v w < 0

namespace IsBlockTrace

variable {K : Link} {b : Bool} {c : Fin 10 → ℝ → E} {time : Fin 10 → Fin 10 → ℝ}

theorem arcCrossing_mem_arcVisits (k : Fin 10) :
    k ∈ arcVisits (arcCrossing k).1 ∧ k ∈ arcVisits (arcCrossing k).2 := by
  revert k; decide

variable (h : IsBlockTrace K b c time)
include h

/-- Between two times with no crossing between them the link runs along a curve. -/
theorem dirLeads (j : Fin 10) {s t : ℝ} (hs : -5 / 2 ≤ s) (hst : s < t) (ht : t ≤ 7 / 2)
    (hne : ∀ k ∈ arcVisits j, time j k ∉ Ioo s t) :
    K.DirLeads b (c j s) (c j t) ∧ K.DirLeads (!b) (c j t) (c j s) := by
  have := (h.follows j).dirLeads hst (fun u hu => ⟨hs.trans hu.1, hu.2.trans ht⟩) fun u hu =>
    h.simple j u ⟨hs.trans hu.1.le, hu.2.le.trans ht⟩ fun k hk e => hne k hk (e ▸ hu)
  exact ⟨this, this.symm⟩

/-- A stretch of a curve is a run by its crossings, in both ways. -/
theorem visits (j : Fin 10) {s t : ℝ} (ks : List (Fin 10)) (hks : ks ≠ [])
    (hs : -5 / 2 ≤ s) (ht : t ≤ 7 / 2) (hsorted : (s :: (ks.map (time j) ++ [t])).Pairwise (· < ·))
    (hne : ∀ k ∈ arcVisits j, time j k ∈ Ioo s t → k ∈ ks)
    (hs' : K.IsSimplePoint (c j s)) (ht' : K.IsSimplePoint (c j t)) :
    K.Visits b (c j s) (ks.map fun k => c j (time j k)) (c j t) ∧
      K.Visits (!b) (c j t) (ks.reverse.map fun k => c j (time j k)) (c j s) := by
  have free : ∀ u ∈ Ioo s t, u ∉ ks.map (time j) → K.IsSimplePoint (c j u) := fun u hu hn =>
    h.simple j u ⟨hs.trans hu.1.le, hu.2.le.trans ht⟩ fun k hk e =>
      hn (List.mem_map.2 ⟨k, hne k hk (e ▸ hu), e.symm⟩)
  constructor
  · simpa [List.map_map, Function.comp_def] using (h.follows j).visits
      (fun u hu => ⟨hs.trans hu.1, hu.2.trans ht⟩) (ts := ks.map (time j)) (by simpa using hks)
      hsorted free ht'
  · have key := (h.follows j).comp_neg.visits (a := -t) (b := -s)
      (ts := ks.reverse.map fun k => -time j k)
      (fun u hu => ⟨by linarith [hu.2], by linarith [hu.1]⟩) (by simpa using hks) ?_ ?_
      (by simpa using hs')
    · simpa [List.map_map, Function.comp_def] using key
    · have e : -t :: ((ks.reverse.map fun k => -time j k) ++ [-s]) =
          ((s :: (ks.map (time j) ++ [t])).map Neg.neg).reverse := by
        simp [List.map_reverse, List.map_map, Function.comp_def]
      rw [e, List.pairwise_reverse, List.pairwise_map]
      exact hsorted.imp fun h => neg_lt_neg h
    · intro u hu hn
      refine free (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ fun hm => hn ?_
      obtain ⟨k, hk, e⟩ := List.mem_map.1 hm
      exact List.mem_map.2 ⟨k, List.mem_reverse.2 hk, by simp [e]⟩

private theorem time_mem_wide (j k : Fin 10) (hk : k ∈ arcVisits j) :
    time j k ∈ Icc (-5 / 2 : ℝ) (7 / 2) :=
  ⟨by linarith [(h.time_mem j k hk).1], by linarith [(h.time_mem j k hk).2]⟩

/-- The directions at a crossing, taken along the two curves or against them as `u` and `u'`
say, turn left with the upper curve first or last. -/
theorem turnsLeft (k : Fin 10) (u u' : Bool) :
    if crossingLeft b k == (u == u') then
      K.TurnsLeft (if u then b else !b) (if u' then b else !b) (blockCrossingPair c time k).1
        (blockCrossingPair c time k).2
    else K.TurnsLeft (if u' then b else !b) (if u then b else !b) (blockCrossingPair c time k).2
        (blockCrossingPair c time k).1 := by
  obtain ⟨v, w, hv, hw, hcr⟩ := h.cross k
  obtain ⟨hk, hk'⟩ := arcCrossing_mem_arcVisits k
  have side : ∀ (a : Fin 10) (x : Bool) (v : ℝ × ℝ) (t : ℝ), t ∈ Icc (-5 / 2 : ℝ) (7 / 2) →
      HasDerivAt (fun s => groundPoint (c a s)) v t →
      ∃ (c' : ℝ → E) (I : Set ℝ) (t' : ℝ), K.Follows (if x then b else !b) c' I ∧ t' ∈ I ∧
        c' t' = c a t ∧
        HasDerivAt (fun s => groundPoint (c' s)) (if x then v else -v) t' := by
    intro a x v t ht hv
    cases x
    · refine ⟨fun s => c a (-s), _, -t, (h.follows a).comp_neg, by rwa [mem_preimage, neg_neg],
        by simp, ?_⟩
      simpa [Function.comp_def] using hv.scomp_of_eq (-t) (hasDerivAt_neg _) (neg_neg t).symm
    · exact ⟨c a, _, t, h.follows a, ht, rfl, hv⟩
  obtain ⟨p, I, s, hp, hs, es, hv'⟩ := side _ u v _ (time_mem_wide h _ k hk) hv
  obtain ⟨q, J, t, hq, ht, et, hw'⟩ := side _ u' w _ (time_mem_wide h _ k hk') hw
  show if _ then K.TurnsLeft _ _ (c _ _) (c _ _) else K.TurnsLeft _ _ (c _ _) (c _ _)
  rw [← es, ← et]
  have flip : ∀ x y : ℝ × ℝ, Link.planeCross (-x) y = -Link.planeCross x y ∧
      Link.planeCross x (-y) = -Link.planeCross x y ∧
      Link.planeCross (-x) (-y) = Link.planeCross x y := fun x y => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [Link.planeCross] <;> ring
  by_cases hc : (crossingLeft b k == (u == u')) = true
  · rw [if_pos hc]
    refine hp.turnsLeft hq hs ht hv' hw' ?_
    cases u <;> cases u' <;> cases hb : crossingLeft b k <;>
      simp [hb, flip] at hc hcr ⊢ <;> assumption
  · rw [if_neg hc]
    refine hq.turnsLeft hp ht hs hw' hv' ?_
    rw [show ∀ x y : ℝ × ℝ, Link.planeCross x y = -Link.planeCross y x from
      fun x y => by simp [Link.planeCross]; ring]
    cases u <;> cases u' <;> cases hb : crossingLeft b k <;>
      simp [hb, flip] at hc hcr ⊢ <;> linarith

/-- A crossing with the upper curve first. -/
theorem crosses_over (k : Fin 10) {u u' : Bool} (hu : crossingLeft b k = (u == u')) :
    K.Crosses true (if u then b else !b) (if u' then b else !b) (blockCrossingPair c time k).1
      (blockCrossingPair c time k).2 := by
  have := h.turnsLeft k u u'
  simp only [hu, beq_self_eq_true, if_true] at this
  exact ⟨h.ground_eq k, by simpa using h.height_lt k, this⟩

/-- A crossing with the lower curve first. -/
theorem crosses_under (k : Fin 10) {u u' : Bool} (hu : crossingLeft b k = !(u == u')) :
    K.Crosses false (if u' then b else !b) (if u then b else !b) (blockCrossingPair c time k).2
      (blockCrossingPair c time k).1 := by
  have := h.turnsLeft k u u'
  simp only [hu, Bool.not_beq_self, Bool.false_eq_true, if_false] at this
  exact ⟨(h.ground_eq k).symm, by simpa using h.height_lt k, this⟩


omit h in
/-- Two points of one stretch of a curve without crossing make a cup. -/
private theorem traced_cup {κ : Type v} {l r : List (TangleEnd κ)} {a : TangleEnd κ}
    {w : List (Slice κ (NoCoupon κ))} {Pl Pr R : List E} {qa qb : E} {X : List (E × E)}
    (hl : Pl.length = l.length) (hr : Pr.length = r.length)
    (hs : ∀ p ∈ Pl ++ qa :: qb :: Pr, K.IsSimplePoint p) (hne : qa ≠ qb)
    (hd : K.DirLeads a.2 qb qa) (rest : Traced K w (Pl ++ qa :: qb :: Pr) R X) :
    Traced K (⟨l, .cup a, r⟩ :: w) (Pl ++ Pr) R X := by
  refine Traced.cons (X := []) ⟨fun p hp => hs p ?_, Pl, [], Pr, Pl, [qa, qb], Pr, rfl, by simp,
    TracedStrands.refl hl, TracedStrands.refl hr, qa, qb, rfl, rfl, rfl, hne, hd⟩ rest
  simp only [List.mem_append, List.mem_cons] at hp ⊢
  tauto

omit h in
variable (time) in
/-- The two times on a curve between which its lowest point is made, and a time between the
second and third crossing of the curve of `123`. -/
private def cupTime : Fin 10 → Bool → ℝ := fun j e =>
  if e then ![7 / 2, -1, 7 / 2, (time 3 8 + 2 * time 3 0) / 3, -1, -1, 7 / 2,
    (time 7 4 + 2 * time 7 7) / 3, -1, (time 9 1 + 2 * time 9 3) / 3] j
  else ![-5 / 2, -5 / 2, 2, (2 * time 3 8 + time 3 0) / 3, -5 / 2, -5 / 2, 2,
    (2 * time 7 4 + time 7 7) / 3, -5 / 2, (2 * time 9 1 + time 9 3) / 3] j

omit h in
variable (time) in
private def midTime : ℝ := (time 1 1 + time 1 2) / 2

/-- The bounds of the times of crossings, and the orders along the curves. -/
private theorem time_bounds :
    ((0 < time 1 0 ∧ time 1 0 < time 1 1 ∧ time 1 1 < time 1 2 ∧ time 1 2 < 1) ∧
      (0 < time 2 9 ∧ time 2 9 < 1) ∧ (0 < time 3 8 ∧ time 3 8 < time 3 0 ∧ time 3 0 < 1) ∧
      (0 < time 4 6 ∧ time 4 6 < time 4 7 ∧ time 4 7 < time 4 8 ∧ time 4 8 < time 4 9 ∧
        time 4 9 < 1) ∧
      (0 < time 5 6 ∧ time 5 6 < 1) ∧ (0 < time 6 5 ∧ time 6 5 < 1)) ∧
    (0 < time 7 4 ∧ time 7 4 < time 7 7 ∧ time 7 7 < 1) ∧
      (0 < time 8 2 ∧ time 8 2 < time 8 3 ∧ time 8 3 < time 8 4 ∧ time 8 4 < time 8 5 ∧
        time 8 5 < 1) ∧
      (0 < time 9 1 ∧ time 9 1 < time 9 3 ∧ time 9 3 < 1) := by
  have m : ∀ j k, k ∈ arcVisits j → time j k ∈ Ioo (0 : ℝ) 1 := h.time_mem
  have o₁ := h.ordered 1
  have o₃ := h.ordered 3
  have o₄ := h.ordered 4
  have o₇ := h.ordered 7
  have o₈ := h.ordered 8
  have o₉ := h.ordered 9
  simp [arcVisits] at o₁ o₃ o₄ o₇ o₈ o₉
  refine ⟨⟨⟨(m 1 0 (by decide)).1, by tauto, by tauto, (m 1 2 (by decide)).2⟩, m 2 9 (by decide),
    ⟨(m 3 8 (by decide)).1, by tauto, (m 3 0 (by decide)).2⟩,
    ⟨(m 4 6 (by decide)).1, by tauto, by tauto, by tauto, (m 4 9 (by decide)).2⟩,
    m 5 6 (by decide), m 6 5 (by decide)⟩,
    ⟨(m 7 4 (by decide)).1, by tauto, (m 7 7 (by decide)).2⟩,
    ⟨(m 8 2 (by decide)).1, by tauto, by tauto, by tauto, (m 8 5 (by decide)).2⟩,
    ⟨(m 9 1 (by decide)).1, by tauto, (m 9 3 (by decide)).2⟩⟩

/-- The cup points of a curve and the runs between them. -/
private theorem cup_spec (j : Fin 10) :
    (∀ e, K.IsSimplePoint (c j (cupTime time j e))) ∧
      c j (cupTime time j false) ≠ c j (cupTime time j true) ∧
      K.DirLeads b (c j (cupTime time j false)) (c j (cupTime time j true)) ∧
      K.DirLeads (!b) (c j (cupTime time j true)) (c j (cupTime time j false)) := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h₇, h₈, h₉⟩ := h.time_bounds
  have key : -5 / 2 ≤ cupTime time j false ∧ cupTime time j false < cupTime time j true ∧
      cupTime time j true ≤ 7 / 2 ∧
      ∀ k ∈ arcVisits j, time j k ∉ Icc (cupTime time j false) (cupTime time j true) := by
    fin_cases j <;>
      simp only [cupTime, arcVisits, Bool.false_eq_true, if_false, if_true, Fin.isValue,
        Matrix.cons_val, List.forall_mem_cons, and_true, mem_Icc,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, List.not_mem_nil, IsEmpty.forall_iff,
        implies_true] <;>
      (repeat' apply And.intro) <;> first | linarith | (intro hh; linarith [hh.1, hh.2])
  obtain ⟨lo, hlt, hi, hne⟩ := key
  have hI : ∀ e, cupTime time j e ∈ Icc (-5 / 2 : ℝ) (7 / 2) := fun e => by
    cases e <;> exact ⟨by linarith, by linarith⟩
  refine ⟨fun e => h.simple j _ (hI e) fun k hk he => hne k hk ?_,
    fun e => hlt.ne (h.injOn j (hI false) (hI true) e),
    h.dirLeads j lo hlt hi fun k hk hh => hne k hk (Ioo_subset_Icc_self hh)⟩
  rw [← he]
  cases e
  exacts [left_mem_Icc.2 hlt.le, right_mem_Icc.2 hlt.le]

/-- The top ends and the point between two crossings of `123` are simple. -/
private theorem simple_ends :
    (∀ j, K.IsSimplePoint (c j (-5 / 2))) ∧ (∀ j, K.IsSimplePoint (c j (7 / 2))) ∧
      K.IsSimplePoint (c 1 (midTime time)) := by
  obtain ⟨⟨h₁, -⟩, -⟩ := h.time_bounds
  refine ⟨fun j => h.simple j _ ⟨le_rfl, by norm_num⟩ fun k hk e => ?_,
    fun j => h.simple j _ ⟨by norm_num, le_rfl⟩ fun k hk e => ?_,
    h.simple 1 _ ⟨by simp only [midTime]; linarith, by simp only [midTime]; linarith⟩ ?_⟩
  · linarith [(h.time_mem j k hk).1]
  · linarith [(h.time_mem j k hk).2]
  · simp only [arcVisits, Fin.isValue, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, midTime]
    refine ⟨?_, ?_, ?_⟩ <;> intro e <;> linarith

omit h in
variable (K b c time) in
private def Run (j : Fin 10) (s t : ℝ) (ks : List (Fin 10)) : Prop :=
  K.Visits b (c j s) (ks.map fun k => c j (time j k)) (c j t) ∧
    K.Visits (!b) (c j t) (ks.reverse.map fun k => c j (time j k)) (c j s)

/-- The runs from the cups to the top ends. -/
private theorem runs :
    (Run K b c time 2 (-5 / 2) (cupTime time 2 false) [9] ∧
      Run K b c time 3 (-5 / 2) (cupTime time 3 false) [8] ∧
      Run K b c time 6 (-5 / 2) (cupTime time 6 false) [5] ∧
      Run K b c time 7 (-5 / 2) (cupTime time 7 false) [4] ∧
      Run K b c time 9 (-5 / 2) (cupTime time 9 false) [1]) ∧
    (Run K b c time 1 (cupTime time 1 true) (midTime time) [0, 1] ∧
      Run K b c time 1 (midTime time) (7 / 2) [2] ∧
      Run K b c time 3 (cupTime time 3 true) (7 / 2) [0] ∧
      Run K b c time 4 (cupTime time 4 true) (7 / 2) [6, 7, 8, 9] ∧
      Run K b c time 5 (cupTime time 5 true) (7 / 2) [6] ∧
      Run K b c time 7 (cupTime time 7 true) (7 / 2) [7] ∧
      Run K b c time 8 (cupTime time 8 true) (7 / 2) [2, 3, 4, 5] ∧
      Run K b c time 9 (cupTime time 9 true) (7 / 2) [3]) := by
  obtain ⟨⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h₇, h₈, h₉⟩ := h.time_bounds
  obtain ⟨S₀, S₁, M⟩ := h.simple_ends
  have C := fun j => (h.cup_spec j).1
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    refine h.visits _ _ (by simp) ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first
      | with_reducible exact S₀ _
      | with_reducible exact S₁ _
      | with_reducible exact C _ _
      | with_reducible exact M
      | linarith
      | (simp only [cupTime, midTime, arcVisits, Bool.false_eq_true, if_false, if_true,
          Fin.isValue, Matrix.cons_val, and_true,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.pairwise_cons,
          List.Pairwise.nil, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
          forall_eq, mem_Ioo, IsEmpty.forall_iff, implies_true, true_or, or_true] <;>
         (repeat' apply And.intro) <;> first | trivial | linarith |
           (intro hh; linarith [hh.1, hh.2]))

/-- The three passes of a positive block. -/
private theorem positive_passes (hb : b = true) {κ : Type v}
    (a012 a014 a023 a024 a034 a123 a124 a134 a234 : κ) :
    Traced K (braidWord true [(a134, false), (a034, true)] [(a123, true)])
        [c 9 (cupTime time 9 false), c 3 (cupTime time 3 true), c 1 (cupTime time 1 true)]
        [c 1 (midTime time), c 9 (-5 / 2), c 3 (7 / 2)]
        [blockCrossingPair c time 0, blockCrossingPair c time 1] ∧
      Traced K (braidWord false [(a124, false), (a234, false), (a134, true), (a123, true)]
          [(a014, true)])
        [c 6 (cupTime time 6 false), c 7 (cupTime time 7 false), c 9 (cupTime time 9 true),
          c 1 (midTime time), c 8 (cupTime time 8 true)]
        [c 8 (7 / 2), c 6 (-5 / 2), c 7 (-5 / 2), c 9 (7 / 2), c 1 (7 / 2)]
        [blockCrossingPair c time 2, blockCrossingPair c time 3, blockCrossingPair c time 4,
          blockCrossingPair c time 5] ∧
      Traced K (braidWord false [(a023, false), (a034, false), (a234, true), (a024, true)]
          [(a012, true)])
        [c 2 (cupTime time 2 false), c 3 (cupTime time 3 false), c 7 (cupTime time 7 true),
          c 5 (cupTime time 5 true), c 4 (cupTime time 4 true)]
        [c 4 (7 / 2), c 2 (-5 / 2), c 3 (-5 / 2), c 7 (7 / 2), c 5 (7 / 2)]
        [blockCrossingPair c time 6, blockCrossingPair c time 7, blockCrossingPair c time 8,
          blockCrossingPair c time 9] := by
  subst hb
  obtain ⟨⟨r2, r3, r6, r7, r9⟩, r1, r1', r3', r4, r5, r7', r8, r9'⟩ := h.runs
  obtain ⟨S₀, S₁, M⟩ := h.simple_ends
  have C := fun j => (h.cup_spec j).1
  set x := blockCrossingPair c time
  refine ⟨?_, ?_, ?_⟩
  · exact Traced.braidWord (L := K) (σ := Bool) (τ := Unit) true
      (fun a => if a then (a034, true) else (a134, false)) (fun _ => (a123, true)) [()]
      (ps := fun a => if a then c 3 (cupTime time 3 true) else c 9 (cupTime time 9 false))
      (qs := fun a => if a then c 3 (7 / 2) else c 9 (-5 / 2))
      (pt := fun _ => c 1 (cupTime time 1 true)) (qt := fun _ => c 1 (midTime time))
      (x := fun a _ => if a then (x 0).1 else (x 1).1)
      (y := fun a _ => if a then (x 0).2 else (x 1).2) [false, true]
      (fun a _ => by cases a <;> exact C _ _) (fun _ _ => C _ _)
      (fun a _ => by
        cases a
        · exact r9.2
        · exact r3'.1)
      (fun _ _ => r1.1)
      (fun a _ _ _ => by
        cases a
        · exact h.crosses_over 1 (u := false) (u' := true) (by decide)
        · exact h.crosses_over 0 (u := true) (u' := true) (by decide))
  · exact Traced.braidWord (L := K) (σ := Fin 4) (τ := Unit) false
      ![(a124, false), (a234, false), (a134, true), (a123, true)] (fun _ => (a014, true)) [()]
      (ps := ![c 6 (cupTime time 6 false), c 7 (cupTime time 7 false), c 9 (cupTime time 9 true),
        c 1 (midTime time)])
      (qs := ![c 6 (-5 / 2), c 7 (-5 / 2), c 9 (7 / 2), c 1 (7 / 2)])
      (pt := fun _ => c 8 (cupTime time 8 true)) (qt := fun _ => c 8 (7 / 2))
      (x := fun a _ => (x (![5, 4, 3, 2] a)).2) (y := fun a _ => (x (![5, 4, 3, 2] a)).1)
      [0, 1, 2, 3] (fun a _ => by fin_cases a <;> first | exact C _ _ | exact M) (fun _ _ => C _ _)
      (fun a _ => by
        fin_cases a
        · exact r6.2
        · exact r7.2
        · exact r9'.1
        · exact r1'.1)
      (fun _ _ => r8.1)
      (fun a _ _ _ => by
        fin_cases a
        · exact h.crosses_under 5 (u := true) (u' := false) (by decide)
        · exact h.crosses_under 4 (u := true) (u' := false) (by decide)
        · exact h.crosses_under 3 (u := true) (u' := true) (by decide)
        · exact h.crosses_under 2 (u := true) (u' := true) (by decide))
  · exact Traced.braidWord (L := K) (σ := Fin 4) (τ := Unit) false
      ![(a023, false), (a034, false), (a234, true), (a024, true)] (fun _ => (a012, true)) [()]
      (ps := ![c 2 (cupTime time 2 false), c 3 (cupTime time 3 false), c 7 (cupTime time 7 true),
        c 5 (cupTime time 5 true)])
      (qs := ![c 2 (-5 / 2), c 3 (-5 / 2), c 7 (7 / 2), c 5 (7 / 2)])
      (pt := fun _ => c 4 (cupTime time 4 true)) (qt := fun _ => c 4 (7 / 2))
      (x := fun a _ => (x (![9, 8, 7, 6] a)).2) (y := fun a _ => (x (![9, 8, 7, 6] a)).1)
      [0, 1, 2, 3] (fun a _ => by fin_cases a <;> exact C _ _) (fun _ _ => C _ _)
      (fun a _ => by
        fin_cases a
        · exact r2.2
        · exact r3.2
        · exact r7'.1
        · exact r5.1)
      (fun _ _ => r4.1)
      (fun a _ _ _ => by
        fin_cases a
        · exact h.crosses_under 9 (u := true) (u' := false) (by decide)
        · exact h.crosses_under 8 (u := true) (u' := false) (by decide)
        · exact h.crosses_under 7 (u := true) (u' := true) (by decide)
        · exact h.crosses_under 6 (u := true) (u' := true) (by decide))


/-- **A positive block is traced.** -/
theorem traced_positiveBlock (hb : b = true) {κ : Type v}
    (a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : κ) :
    Traced K (positiveBlock (Coupon := NoCoupon κ)
        a012 a013 a014 a023 a024 a034 a123 a124 a134 a234).slices []
      ((blockEnds true).map (endPoint c))
      ((List.finRange 10).map (blockCrossingPair c time)) := by
  obtain ⟨pass₁, pass₂, pass₃⟩ := h.positive_passes hb a012 a014 a023 a024 a034 a123 a124 a134 a234
  subst hb
  have C := h.cup_spec
  obtain ⟨S₀, S₁, M⟩ := h.simple_ends
  have eqs : c 0 (cupTime time 0 false) = endPoint c (0, false) ∧
      c 0 (cupTime time 0 true) = endPoint c (0, true) ∧
      c 1 (cupTime time 1 false) = endPoint c (1, false) ∧
      c 2 (cupTime time 2 true) = endPoint c (2, true) ∧
      c 4 (cupTime time 4 false) = endPoint c (4, false) ∧
      c 5 (cupTime time 5 false) = endPoint c (5, false) ∧
      c 6 (cupTime time 6 true) = endPoint c (6, true) ∧
      c 8 (cupTime time 8 false) = endPoint c (8, false) := by
    simp [endPoint, cupTime]
  obtain ⟨P, hPe⟩ : ∃ P : Fin 10 → Bool → E, ∀ j e, c j (cupTime time j e) = P j e :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin 10 → E, ∀ j, c j (-5 / 2) = A j := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 10 → E, ∀ j, c j (7 / 2) = B j := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : E, c 1 (midTime time) = G := ⟨_, rfl⟩
  have eA : ∀ j, endPoint c (j, false) = A j := fun j => by simp [endPoint, hA]
  have eB : ∀ j, endPoint c (j, true) = B j := fun j => by simp [endPoint, hB]
  simp only [hPe, hA, hB, hG, eA, eB] at pass₁ pass₂ pass₃ C S₀ S₁ M eqs
  have hC : ∀ j e, K.IsSimplePoint (P j e) := fun j e => (C j).1 e
  obtain ⟨e0, e0', e1, e2, e4, e5, e6, e8⟩ := eqs
  have w₁ := pass₁.whisker
    (l := [(a013, false), (a123, false), (a023, true), (a023, false), (a034, false), (a234, true),
      (a024, true), (a012, true), (a012, false), (a024, false), (a124, true), (a124, false),
      (a234, false), (a134, true)]) (r := [(a013, true)])
    (Pl := [P 0 false, P 1 false, P 2 true, P 2 false, P 3 false, P 7 true, P 5 true, P 4 true,
      P 4 false, P 5 false, P 6 true, P 6 false, P 7 false, P 9 true])
    (Pr := [P 0 true]) rfl rfl (by simp [hC]) (by simp [hC])
  have w₂ := pass₂.whisker
    (l := [(a013, false), (a123, false), (a023, true), (a023, false), (a034, false), (a234, true),
      (a024, true), (a012, true), (a012, false), (a024, false), (a124, true)])
    (r := bundle a014 a134 a034 a013)
    (Pl := [P 0 false, P 1 false, P 2 true, P 2 false, P 3 false, P 7 true, P 5 true, P 4 true,
      P 4 false, P 5 false, P 6 true])
    (Pr := [P 8 false, A 9, B 3, P 0 true]) rfl rfl
    (by simp [hC]) (by simp [hC, S₀, S₁])
  have w₃ := pass₃.whisker
    (l := [(a013, false), (a123, false), (a023, true)])
    (r := [(a012, false), (a024, false), (a124, true), (a014, true)] ++
      (bundle a124 a234 a134 a123 ++ bundle a014 a134 a034 a013))
    (Pl := [P 0 false, P 1 false, P 2 true])
    (Pr := [P 4 false, P 5 false, P 6 true, B 8, A 6, A 7, B 9,
      B 1, P 8 false, A 9, B 3, P 0 true]) rfl rfl
    (by simp [hC]) (by simp [hC, S₀, S₁])
  have cup : Traced K [⟨[(a013, false), (a123, false), (a023, true), (a023, false), (a034, false),
      (a234, true), (a024, true), (a012, true), (a012, false), (a024, false), (a124, true)] ++
      bundle a124 a234 a134 a123, .cup (a014, true), [(a134, false), (a034, true), (a013, true)]⟩]
      ([P 0 false, P 1 false, P 2 true, P 2 false, P 3 false, P 7 true, P 5 true, P 4 true,
        P 4 false, P 5 false, P 6 true, P 6 false, P 7 false, P 9 true, G] ++
        [A 9, B 3, P 0 true])
      ([P 0 false, P 1 false, P 2 true, P 2 false, P 3 false, P 7 true, P 5 true, P 4 true,
        P 4 false, P 5 false, P 6 true, P 6 false, P 7 false, P 9 true, G] ++
        P 8 true :: P 8 false :: [A 9, B 3, P 0 true]) [] :=
    traced_cup rfl rfl (by simp [hC, S₀, S₁, M]) (C 8).2.1.symm (C 8).2.2.1 (.nil _)
  have cups : Traced K (positiveCups (Coupon := NoCoupon κ) a012 a013 a023 a024 a034 a123 a124 a134
      a234).slices []
      [P 0 false, P 1 false, P 2 true, P 2 false, P 3 false, P 7 true, P 5 true, P 4 true,
        P 4 false, P 5 false, P 6 true, P 6 false, P 7 false, P 9 true, P 9 false, P 3 true,
        P 1 true, P 0 true] [] := by
    refine traced_cup (Pl := []) (Pr := []) rfl rfl (by simp [hC]) (C 0).2.1 (C 0).2.2.2 ?_
    simp only [List.nil_append]
    refine traced_cup (Pl := [P 0 false]) (Pr := [P 0 true])
        rfl rfl (by simp [hC]) (C 1).2.1 (C 1).2.2.2 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup (Pl := [P 0 false, P 1 false]) (Pr := [P 1 true, P 0 true])
        rfl rfl (by simp [hC]) (C 2).2.1.symm (C 2).2.2.1 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup (Pl := [P 0 false, P 1 false, P 2 true, P 2 false])
        (Pr := [P 1 true, P 0 true])
        rfl rfl (by simp [hC]) (C 3).2.1 (C 3).2.2.2 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup (Pl := [P 0 false, P 1 false, P 2 true, P 2 false, P 3 false])
        (Pr := [P 3 true, P 1 true, P 0 true])
        rfl rfl (by simp [hC]) (C 7).2.1.symm (C 7).2.2.1 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup
        (Pl := [P 0 false, P 1 false, P 2 true, P 2 false, P 3 false, P 7 true, P 7 false])
        (Pr := [P 3 true, P 1 true, P 0 true])
        rfl rfl (by simp [hC]) (C 9).2.1.symm (C 9).2.2.1 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup (Pl := [P 0 false, P 1 false, P 2 true, P 2 false, P 3 false, P 7 true])
        (Pr := [P 7 false, P 9 true, P 9 false, P 3 true, P 1 true, P 0 true])
        rfl rfl (by simp [hC]) (C 5).2.1.symm (C 5).2.2.1 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup
        (Pl := [P 0 false, P 1 false, P 2 true, P 2 false, P 3 false, P 7 true, P 5 true])
        (Pr := [P 5 false, P 7 false, P 9 true, P 9 false, P 3 true, P 1 true, P 0 true])
        rfl rfl (by simp [hC]) (C 4).2.1.symm (C 4).2.2.1 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup
        (Pl := [P 0 false, P 1 false, P 2 true, P 2 false, P 3 false, P 7 true, P 5 true, P 4 true,
          P 4 false, P 5 false])
        (Pr := [P 7 false, P 9 true, P 9 false, P 3 true, P 1 true, P 0 true])
        rfl rfl (by simp [hC]) (C 6).2.1.symm (C 6).2.2.1 ?_
    simp only [List.cons_append, List.nil_append]
    exact .nil _
  simp only [List.cons_append, List.nil_append] at w₁ w₂ w₃ cup
  have key := cups.append (w₁.append (cup.append (w₂.append w₃)))
  have hX : (List.finRange 10).map (blockCrossingPair c time) =
      [] ++ ([blockCrossingPair c time 0, blockCrossingPair c time 1] ++ ([] ++
        ([blockCrossingPair c time 2, blockCrossingPair c time 3, blockCrossingPair c time 4,
          blockCrossingPair c time 5] ++
          [blockCrossingPair c time 6, blockCrossingPair c time 7, blockCrossingPair c time 8,
            blockCrossingPair c time 9]))) := rfl
  have hg : ∀ g : Generator κ (NoCoupon κ), (ofGenerator g).slices = [⟨[], g, []⟩] := fun _ => rfl
  rw [hX]
  simp only [e0, e0', e1, e2, e4, e5, e6, e8] at key
  simpa [positiveBlock, slices_comp, slices_copy, slices_whiskerLeft, slices_whiskerRight, hg,
    Slice.whisker, List.map_map, Function.comp_def, List.append_assoc, blockEnds, eA, eB] using key


/-- The three passes of a negative block. -/
private theorem negative_passes (hb : b = false) {κ : Type v}
    (a012 a014 a023 a024 a034 a123 a124 a134 a234 : κ) :
    Traced K (braidWord false [(a123, false)] [(a034, false), (a134, true)])
        [c 1 (cupTime time 1 true), c 3 (cupTime time 3 true), c 9 (cupTime time 9 false)]
        [c 3 (7 / 2), c 9 (-5 / 2), c 1 (midTime time)]
        [blockCrossingPair c time 0, blockCrossingPair c time 1] ∧
      Traced K (braidWord true [(a014, false)]
          [(a123, false), (a134, false), (a234, true), (a124, true)])
        [c 8 (cupTime time 8 true), c 1 (midTime time), c 9 (cupTime time 9 true),
          c 7 (cupTime time 7 false), c 6 (cupTime time 6 false)]
        [c 1 (7 / 2), c 9 (7 / 2), c 7 (-5 / 2), c 6 (-5 / 2), c 8 (7 / 2)]
        [blockCrossingPair c time 2, blockCrossingPair c time 3, blockCrossingPair c time 4,
          blockCrossingPair c time 5] ∧
      Traced K (braidWord true [(a012, false)]
          [(a024, false), (a234, false), (a034, true), (a023, true)])
        [c 4 (cupTime time 4 true), c 5 (cupTime time 5 true), c 7 (cupTime time 7 true),
          c 3 (cupTime time 3 false), c 2 (cupTime time 2 false)]
        [c 5 (7 / 2), c 7 (7 / 2), c 3 (-5 / 2), c 2 (-5 / 2), c 4 (7 / 2)]
        [blockCrossingPair c time 6, blockCrossingPair c time 7, blockCrossingPair c time 8,
          blockCrossingPair c time 9] := by
  subst hb
  obtain ⟨⟨r2, r3, r6, r7, r9⟩, r1, r1', r3', r4, r5, r7', r8, r9'⟩ := h.runs
  obtain ⟨S₀, S₁, M⟩ := h.simple_ends
  have C := fun j => (h.cup_spec j).1
  set x := blockCrossingPair c time
  refine ⟨?_, ?_, ?_⟩
  · exact Traced.braidWord (L := K) (σ := Unit) (τ := Bool) false (fun _ => (a123, false))
      (fun a => if a then (a134, true) else (a034, false)) [false, true]
      (ps := fun _ => c 1 (cupTime time 1 true)) (qs := fun _ => c 1 (midTime time))
      (pt := fun a => if a then c 9 (cupTime time 9 false) else c 3 (cupTime time 3 true))
      (qt := fun a => if a then c 9 (-5 / 2) else c 3 (7 / 2))
      (x := fun _ a => if a then (x 1).2 else (x 0).2)
      (y := fun _ a => if a then (x 1).1 else (x 0).1) [()]
      (fun _ _ => C _ _) (fun a _ => by cases a <;> exact C _ _)
      (fun _ _ => r1.1)
      (fun a _ => by
        cases a
        · exact r3'.1
        · exact r9.2)
      (fun _ _ a _ => by
        cases a
        · exact h.crosses_under 0 (u := true) (u' := true) (by decide)
        · exact h.crosses_under 1 (u := false) (u' := true) (by decide))
  · exact Traced.braidWord (L := K) (σ := Unit) (τ := Fin 4) true (fun _ => (a014, false))
      ![(a123, false), (a134, false), (a234, true), (a124, true)] [0, 1, 2, 3]
      (ps := fun _ => c 8 (cupTime time 8 true)) (qs := fun _ => c 8 (7 / 2))
      (pt := ![c 1 (midTime time), c 9 (cupTime time 9 true), c 7 (cupTime time 7 false),
        c 6 (cupTime time 6 false)])
      (qt := ![c 1 (7 / 2), c 9 (7 / 2), c 7 (-5 / 2), c 6 (-5 / 2)])
      (x := fun _ a => (x (![2, 3, 4, 5] a)).1) (y := fun _ a => (x (![2, 3, 4, 5] a)).2) [()]
      (fun _ _ => C _ _) (fun a _ => by fin_cases a <;> first | exact C _ _ | exact M)
      (fun _ _ => r8.1)
      (fun a _ => by
        fin_cases a
        · exact r1'.1
        · exact r9'.1
        · exact r7.2
        · exact r6.2)
      (fun _ _ a _ => by
        fin_cases a
        · exact h.crosses_over 2 (u := true) (u' := true) (by decide)
        · exact h.crosses_over 3 (u := true) (u' := true) (by decide)
        · exact h.crosses_over 4 (u := true) (u' := false) (by decide)
        · exact h.crosses_over 5 (u := true) (u' := false) (by decide))
  · exact Traced.braidWord (L := K) (σ := Unit) (τ := Fin 4) true (fun _ => (a012, false))
      ![(a024, false), (a234, false), (a034, true), (a023, true)] [0, 1, 2, 3]
      (ps := fun _ => c 4 (cupTime time 4 true)) (qs := fun _ => c 4 (7 / 2))
      (pt := ![c 5 (cupTime time 5 true), c 7 (cupTime time 7 true), c 3 (cupTime time 3 false),
        c 2 (cupTime time 2 false)])
      (qt := ![c 5 (7 / 2), c 7 (7 / 2), c 3 (-5 / 2), c 2 (-5 / 2)])
      (x := fun _ a => (x (![6, 7, 8, 9] a)).1) (y := fun _ a => (x (![6, 7, 8, 9] a)).2) [()]
      (fun _ _ => C _ _) (fun a _ => by fin_cases a <;> exact C _ _)
      (fun _ _ => r4.1)
      (fun a _ => by
        fin_cases a
        · exact r5.1
        · exact r7'.1
        · exact r3.2
        · exact r2.2)
      (fun _ _ a _ => by
        fin_cases a
        · exact h.crosses_over 6 (u := true) (u' := true) (by decide)
        · exact h.crosses_over 7 (u := true) (u' := true) (by decide)
        · exact h.crosses_over 8 (u := true) (u' := false) (by decide)
        · exact h.crosses_over 9 (u := true) (u' := false) (by decide))

/-- **A negative block is traced.** -/
theorem traced_negativeBlock (hb : b = false) {κ : Type v}
    (a012 a013 a014 a023 a024 a034 a123 a124 a134 a234 : κ) :
    Traced K (negativeBlock (Coupon := NoCoupon κ)
        a012 a013 a014 a023 a024 a034 a123 a124 a134 a234).slices []
      ((blockEnds false).map (endPoint c))
      ((List.finRange 10).map (blockCrossingPair c time)) := by
  obtain ⟨pass₁, pass₂, pass₃⟩ := h.negative_passes hb a012 a014 a023 a024 a034 a123 a124 a134 a234
  subst hb
  have C := h.cup_spec
  obtain ⟨S₀, S₁, M⟩ := h.simple_ends
  have eqs : c 0 (cupTime time 0 false) = endPoint c (0, false) ∧
      c 0 (cupTime time 0 true) = endPoint c (0, true) ∧
      c 1 (cupTime time 1 false) = endPoint c (1, false) ∧
      c 2 (cupTime time 2 true) = endPoint c (2, true) ∧
      c 4 (cupTime time 4 false) = endPoint c (4, false) ∧
      c 5 (cupTime time 5 false) = endPoint c (5, false) ∧
      c 6 (cupTime time 6 true) = endPoint c (6, true) ∧
      c 8 (cupTime time 8 false) = endPoint c (8, false) := by
    simp [endPoint, cupTime]
  obtain ⟨P, hPe⟩ : ∃ P : Fin 10 → Bool → E, ∀ j e, c j (cupTime time j e) = P j e :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : Fin 10 → E, ∀ j, c j (-5 / 2) = A j := ⟨_, fun _ => rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 10 → E, ∀ j, c j (7 / 2) = B j := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : E, c 1 (midTime time) = G := ⟨_, rfl⟩
  have eA : ∀ j, endPoint c (j, false) = A j := fun j => by simp [endPoint, hA]
  have eB : ∀ j, endPoint c (j, true) = B j := fun j => by simp [endPoint, hB]
  simp only [hPe, hA, hB, hG, eA, eB] at pass₁ pass₂ pass₃ C S₀ S₁ M eqs
  have hC : ∀ j e, K.IsSimplePoint (P j e) := fun j e => (C j).1 e
  obtain ⟨e0, e0', e1, e2, e4, e5, e6, e8⟩ := eqs
  have w₁ := pass₁.whisker (l := [(a013, false)])
    (r := [(a134, false), (a234, true), (a124, true), (a124, false), (a024, true), (a012, true),
      (a012, false), (a024, false), (a234, false), (a034, true), (a023, true), (a023, false),
      (a123, true), (a013, true)])
    (Pl := [P 0 true]) (Pr := [P 9 true, P 7 false, P 6 false, P 6 true, P 5 false, P 4 false,
      P 4 true, P 5 true, P 7 true, P 3 false, P 2 false, P 2 true, P 1 false, P 0 false])
    rfl rfl (by simp [hC]) (by simp [hC])
  have w₂ := pass₂.whisker (l := bundle a013 a034 a134 a014)
    (r := [(a124, false), (a024, true), (a012, true), (a012, false), (a024, false), (a234, false),
      (a034, true), (a023, true), (a023, false), (a123, true), (a013, true)])
    (Pl := [P 0 true, B 3, A 9, P 8 false])
    (Pr := [P 6 true, P 5 false, P 4 false, P 4 true, P 5 true, P 7 true, P 3 false, P 2 false,
      P 2 true, P 1 false, P 0 false]) rfl rfl (by simp [hC, S₀, S₁]) (by simp [hC])
  have w₃ := pass₃.whisker (l := bundle a013 a034 a134 a014 ++ (bundle a123 a134 a234 a124 ++
      [(a014, false), (a124, false), (a024, true), (a012, true)]))
    (r := [(a023, false), (a123, true), (a013, true)])
    (Pl := [P 0 true, B 3, A 9, P 8 false, B 1, B 9, A 7, A 6, B 8, P 6 true, P 5 false, P 4 false])
    (Pr := [P 2 true, P 1 false, P 0 false]) rfl rfl (by simp [hC, S₀, S₁]) (by simp [hC])
  have cup : Traced K [⟨[(a013, false), (a034, false), (a134, true)], .cup (a014, true),
      bundle a123 a134 a234 a124 ++ [(a124, false), (a024, true), (a012, true), (a012, false),
        (a024, false), (a234, false), (a034, true), (a023, true), (a023, false), (a123, true),
        (a013, true)]⟩]
      ([P 0 true, B 3, A 9] ++ [G, P 9 true, P 7 false, P 6 false, P 6 true, P 5 false, P 4 false,
        P 4 true, P 5 true, P 7 true, P 3 false, P 2 false, P 2 true, P 1 false, P 0 false])
      ([P 0 true, B 3, A 9] ++ P 8 false :: P 8 true :: [G, P 9 true, P 7 false, P 6 false,
        P 6 true, P 5 false, P 4 false, P 4 true, P 5 true, P 7 true, P 3 false, P 2 false,
        P 2 true, P 1 false, P 0 false]) [] :=
    traced_cup rfl rfl (by simp [hC, S₀, S₁, M]) (C 8).2.1 (C 8).2.2.2 (.nil _)
  have cups : Traced K (negativeCups (Coupon := NoCoupon κ) a012 a013 a023 a024 a034 a123 a124 a134
      a234).slices []
      [P 0 true, P 1 true, P 3 true, P 9 false, P 9 true, P 7 false, P 6 false, P 6 true,
        P 5 false, P 4 false, P 4 true, P 5 true, P 7 true, P 3 false, P 2 false, P 2 true,
        P 1 false, P 0 false] [] := by
    refine traced_cup (Pl := []) (Pr := []) rfl rfl (by simp [hC]) (C 0).2.1.symm (C 0).2.2.1 ?_
    simp only [List.nil_append]
    refine traced_cup (Pl := [P 0 true]) (Pr := [P 0 false])
        rfl rfl (by simp [hC]) (C 1).2.1.symm (C 1).2.2.1 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup (Pl := [P 0 true, P 1 true]) (Pr := [P 1 false, P 0 false])
        rfl rfl (by simp [hC]) (C 2).2.1 (C 2).2.2.2 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup (Pl := [P 0 true, P 1 true])
        (Pr := [P 2 false, P 2 true, P 1 false, P 0 false])
        rfl rfl (by simp [hC]) (C 3).2.1.symm (C 3).2.2.1 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup (Pl := [P 0 true, P 1 true, P 3 true])
        (Pr := [P 3 false, P 2 false, P 2 true, P 1 false, P 0 false])
        rfl rfl (by simp [hC]) (C 7).2.1 (C 7).2.2.2 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup (Pl := [P 0 true, P 1 true, P 3 true])
        (Pr := [P 7 false, P 7 true, P 3 false, P 2 false, P 2 true, P 1 false, P 0 false])
        rfl rfl (by simp [hC]) (C 9).2.1 (C 9).2.2.2 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup (Pl := [P 0 true, P 1 true, P 3 true, P 9 false, P 9 true, P 7 false])
        (Pr := [P 7 true, P 3 false, P 2 false, P 2 true, P 1 false, P 0 false])
        rfl rfl (by simp [hC]) (C 5).2.1 (C 5).2.2.2 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup
        (Pl := [P 0 true, P 1 true, P 3 true, P 9 false, P 9 true, P 7 false, P 5 false])
        (Pr := [P 5 true, P 7 true, P 3 false, P 2 false, P 2 true, P 1 false, P 0 false])
        rfl rfl (by simp [hC]) (C 4).2.1 (C 4).2.2.2 ?_
    simp only [List.cons_append, List.nil_append]
    refine traced_cup (Pl := [P 0 true, P 1 true, P 3 true, P 9 false, P 9 true, P 7 false])
        (Pr := [P 5 false, P 4 false, P 4 true, P 5 true, P 7 true, P 3 false, P 2 false, P 2 true,
          P 1 false, P 0 false])
        rfl rfl (by simp [hC]) (C 6).2.1 (C 6).2.2.2 ?_
    simp only [List.cons_append, List.nil_append]
    exact .nil _
  simp only [List.cons_append, List.nil_append] at w₁ w₂ w₃ cup
  have key := cups.append (w₁.append (cup.append (w₂.append w₃)))
  have hX : (List.finRange 10).map (blockCrossingPair c time) =
      [] ++ ([blockCrossingPair c time 0, blockCrossingPair c time 1] ++ ([] ++
        ([blockCrossingPair c time 2, blockCrossingPair c time 3, blockCrossingPair c time 4,
          blockCrossingPair c time 5] ++
          [blockCrossingPair c time 6, blockCrossingPair c time 7, blockCrossingPair c time 8,
            blockCrossingPair c time 9]))) := rfl
  have hg : ∀ g : Generator κ (NoCoupon κ), (ofGenerator g).slices = [⟨[], g, []⟩] := fun _ => rfl
  rw [hX]
  simp only [e0, e0', e1, e2, e4, e5, e6, e8] at key
  simpa [negativeBlock, slices_comp, slices_copy, slices_whiskerLeft, slices_whiskerRight, hg,
    Slice.whisker, List.map_map, Function.comp_def, List.append_assoc, blockEnds, eA, eB] using key

end IsBlockTrace

end Canon.CraneYetter

end
