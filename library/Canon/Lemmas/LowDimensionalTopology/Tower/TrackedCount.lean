/-
A tracked surface crosses every edge as often, with signs, as the surface it is tracked by.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SplitGraph
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CutExact

/-!
# The signed numbers of a tracked surface

If the signed numbers of points of a two-sided surface are the values of a cocycle on pairs of
vertices in a cell, the nodes of its split graph have potentials for this cocycle that change by
one across the surface. Trackings carry the potentials over, and as the vertices stand still,
a surface tracked by it has the same signed number of points on every dart: its class is the same.

## Main results

* `PatternedComplex.Pattern.nodeOffset_sub_of_splitStep`: the potentials.
* `PatternedComplex.Pattern.IsTrackedWithin.signedCount_eq`: **the signed numbers are kept**.
-/

namespace LowDimensionalTopology.Tower

variable {V : Type*} (φ : V → V → ℤ)

/-- The sum of a function of pairs along a walk. -/
def walkSum : List V → ℤ
  | a :: b :: l => φ a b + walkSum (b :: l)
  | _ => 0

variable {φ} {F : V → V → V → Prop}

/-- The sum along two walks one after the other. -/
theorem walkSum_append {u v : List V} {a b : V} (hu : u.getLast? = some a)
    (hv : v.head? = some b) : walkSum φ (u ++ v) = walkSum φ u + φ a b + walkSum φ v := by
  induction u with
  | nil => simp at hu
  | cons x u ih =>
    cases u with
    | nil =>
      cases v with
      | nil => simp at hv
      | cons y v =>
        obtain rfl : x = a := by simpa using hu
        obtain rfl : y = b := by simpa using hv
        simp [walkSum]
    | cons y u =>
      rw [List.cons_append, List.cons_append, walkSum, ← List.cons_append,
        ih (by simpa [List.getLast?_cons_cons] using hu)]
      simp only [walkSum]
      ring

variable (hφ : ∀ a b c, F a b c → φ a b + φ b c = φ a c) (hself : ∀ a, φ a a = 0)
include hφ hself

/-- A move keeps the sum. -/
theorem PathMove.walkSum_eq {w w' : List V} (h : PathMove F w w') :
    walkSum φ w = walkSum φ w' := by
  have key : ∀ (u : List V) (x : V) (l l' : List V),
      walkSum φ (x :: l) = walkSum φ (x :: l') →
        walkSum φ (u ++ x :: l) = walkSum φ (u ++ x :: l') := by
    intro u x l l' e
    rcases List.eq_nil_or_concat u with rfl | ⟨u', y, rfl⟩
    · exact e
    · rw [walkSum_append (a := y) (b := x) (by simp) (by simp),
        walkSum_append (a := y) (b := x) (by simp) (by simp), e]
  cases h with
  | face u v a b c hf =>
    refine key u a (b :: c :: v) (c :: v) ?_
    simp only [walkSum]
    linarith [hφ a b c hf]
  | repeated u v a =>
    refine key u a (a :: v) v ?_
    simp only [walkSum, hself, zero_add]

/-- Moves keep the sum. -/
theorem MovesWithin.walkSum_eq {n : ℕ} {w w' : List V} (h : MovesWithin F n w w') :
    walkSum φ w = walkSum φ w' := by
  induction h with
  | refl => rfl
  | head hs _ ih =>
    exact (hs.elim (PathMove.walkSum_eq hφ hself)
      fun h => (PathMove.walkSum_eq hφ hself h).symm).trans ih

/-- A track sums to minus its reverse. -/
theorem IsTrack.walkSum_reverse {B : ℕ} {w : List V} {a b : V} (h : IsTrack F B w a b) :
    walkSum φ w.reverse = -walkSum φ w := by
  have h₁ := MovesWithin.walkSum_eq hφ hself h.moves_append_reverse
  rw [walkSum_append (b := b) h.last (by rw [List.head?_reverse, h.last]), hself] at h₁
  simp only [walkSum] at h₁
  linarith

end LowDimensionalTopology.Tower

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern}

/-- The signed number of the first points of a dart. -/
def partialCount (P : C.Pattern) (s : Point P.count → Bool) (d : Fin C.size) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range j, if h : i < P.count d then sideSign (s ⟨d, ⟨i, h⟩⟩) else 0

/-- One for the upper side. -/
def upper (b : Bool) : ℤ :=
  if b then 1 else 0

/-- The potential of a node relative to its vertex: the signed number of the points before it,
with one more on the upper side. -/
def nodeOffset (P : C.Pattern) (s : Point P.count → Bool) : P.SplitNode → ℤ :=
  Sum.elim (fun u => P.partialCount s u.1.1 u.1.2.1 - upper (!s u.1) + upper u.2) fun _ => 0

variable {s : Point P.count → Bool}

/-- The signs are the changes of the upper side. -/
theorem sideSign_eq_upper (b : Bool) : sideSign b = upper b - upper (!b) := by
  cases b <;> rfl

/-- All points give the signed number. -/
theorem partialCount_count (d : Fin C.size) :
    P.partialCount s d (P.count d) = P.signedCount s d := by
  rw [partialCount, signedCount, Finset.sum_range]
  exact Finset.sum_congr rfl fun i _ => dif_pos i.2

/-- The next point adds its sign. -/
theorem partialCount_succ (p : Point P.count) :
    P.partialCount s p.1 (p.2.1 + 1) = P.partialCount s p.1 p.2.1 + sideSign (s p) := by
  rw [partialCount, Finset.sum_range_succ, dif_pos p.2.2]
  rfl

/-- The first points of a reversed dart are the last of the dart, with opposite signs. -/
theorem partialCount_reverse {f : Perm (Fin C.size)} (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, P.count (f d) = P.count d) {d : Fin C.size} (hd : f d ≠ d)
    (hs : ∀ p : Point P.count, p.1 = d → s (reversePoint f hf hc p) = !s p) :
    ∀ j, j ≤ P.count d →
      P.partialCount s (f d) j = P.partialCount s d (P.count d - j) - P.signedCount s d := by
  intro j hj
  induction j with
  | zero => rw [Nat.sub_zero, partialCount_count, sub_self]; rfl
  | succ j ih =>
    have hj' : j < P.count (f d) := by rw [hc]; omega
    have e : (⟨f d, ⟨j, hj'⟩⟩ : Point P.count) =
        reversePoint f hf hc ⟨d, ⟨P.count d - 1 - j, by omega⟩⟩ := by
      refine Point.ext_val (fst_reversePoint f hf hc ⟨d, ⟨_, _⟩⟩).symm ?_
      rw [val_reversePoint hf hc (p := ⟨d, ⟨_, _⟩⟩) hd]
      simp only
      omega
    have h₁ := partialCount_succ (P := P) (s := s) ⟨f d, ⟨j, hj'⟩⟩
    have h₂ := partialCount_succ (P := P) (s := s) ⟨d, ⟨P.count d - 1 - j, by omega⟩⟩
    rw [show s ⟨f d, ⟨j, hj'⟩⟩ = !s ⟨d, ⟨P.count d - 1 - j, by omega⟩⟩ by rw [e]; exact hs _ rfl,
      sideSign_not] at h₁
    simp only [show P.count d - 1 - j + 1 = P.count d - j by omega] at h₁ h₂
    rw [show P.count d - (j + 1) = P.count d - 1 - j by omega]
    linarith [ih (by omega)]

variable (hs : P.IsCoorientation s) (hC : C.IsSpherical) {φ : C.Vertex → C.Vertex → ℤ}
  (hφ : ∀ a b c, C.CellFill a b c → φ a b + φ b c = φ a c)
  (hd : ∀ d, φ (C.vertexOf d) (C.vertexOf (C.flip d)) = P.signedCount s d)

include hφ in
/-- A cocycle on the pairs in the cells is none on a vertex and itself. -/
theorem cocycle_self (a : C.Vertex) : φ a a = 0 := by
  linarith [hφ a a a (cellFill_self a)]

/-- The points before a point and before its reversed point make all the points. -/
theorem nodeOffset_sub_reversePoint {f : Perm (Fin C.size)} (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, P.count (f d) = P.count d) (p : Point P.count) (b : Bool) (hp : f p.1 ≠ p.1)
    (hsf : ∀ q : Point P.count, q.1 = p.1 → s (reversePoint f hf hc q) = !s q) :
    P.nodeOffset s (.inl (p, b)) - P.nodeOffset s (.inl (reversePoint f hf hc p, b)) =
      P.signedCount s p.1 := by
  have h₁ := partialCount_reverse (s := s) hf hc hp hsf (P.count p.1 - 1 - p.2.1) (by omega)
  rw [show P.count p.1 - (P.count p.1 - 1 - p.2.1) = p.2.1 + 1 by have := p.2.2; omega,
    partialCount_succ, sideSign_eq_upper] at h₁
  simp only [nodeOffset, Sum.elim_inl, fst_reversePoint, val_reversePoint hf hc hp, hsf p rfl,
    h₁, Bool.not_not]
  ring

include hs hC hφ hd

/-- Along an arc the potential changes by the cocycle: a level has one height at both ends. -/
theorem nodeOffset_sub_arc (p : Point P.count) (b : Bool) :
    φ (pointVertex p) (pointVertex (P.arc p)) =
      P.nodeOffset s (.inl (p, b)) - P.nodeOffset s (.inl (P.arc p, b)) := by
  have hself := cocycle_self hφ
  obtain ⟨h, hh, hnext⟩ := hs.exists_level hC
  let Φ : P.CutDart → ℤ
    | .seg x => if hx : x.2.1 = 0 then 0 else upper (s ⟨x.1, ⟨x.2.1 - 1, by omega⟩⟩)
    | .along p => upper (!s p)
    | .beside _ => 0
  let F : Place P.count → ℤ := fun x => h x.1 + P.partialCount s x.1 x.2.1 - Φ (.seg x)
  have hplace : ∀ r : Point P.count,
      F r.place = h r.1 + P.partialCount s r.1 r.2.1 - upper (!s r) := fun r => by
    simp only [F, Φ, Point.place, Fin.val_succ, Nat.succ_ne_zero, dif_neg, not_false_iff,
      Nat.add_sub_cancel, partialCount_succ, sideSign_eq_upper]
    ring
  have hF : ∀ x, F (succPlace P.count x) = F x + (Φ (.seg x) - Φ (P.cutNext (.seg x))) := by
    intro x
    by_cases hx : x.2.1 < P.count x.1
    · rw [succPlace, dif_pos hx,
        show (⟨x.1, ⟨x.2.1 + 1, by omega⟩⟩ : Place P.count) =
          Point.place ⟨x.1, ⟨x.2.1, hx⟩⟩ from rfl, hplace, Pattern.cutNext, dif_pos hx]
      simp only [F, Φ]
      ring
    · rw [succPlace, dif_neg hx, Pattern.cutNext, dif_neg hx]
      have he : x.2.1 = P.count x.1 := by omega
      simp only [F, Φ, Fin.val_zero, he, partialCount_count, hnext]
      simp [partialCount]
  have harc := P.height_arc (Δ := fun w => Φ w - Φ (P.cutNext w))
    (fun p => by
      simp only [Φ, Pattern.cutNext, Point.place, Fin.val_succ, Nat.succ_ne_zero, dif_neg,
        not_false_iff, Nat.add_sub_cancel]
      rw [show (⟨(P.arc p).1, ⟨(P.arc p).2.1, _⟩⟩ : Point P.count) = P.arc p from rfl, hs.arc,
        sub_self])
    (fun S hS => by
      have := sum_sub_eq_zero_of_closed P.cutNext_injective (fun w => -Φ w) S hS
      refine (Finset.sum_congr rfl fun w _ => ?_).trans this
      ring)
    hF p
  rw [hplace, hplace] at harc
  obtain ⟨n, hn⟩ := (P.sameRegion_arc p).exists_nat_pow_eq
  have hreg : ∀ n : ℕ, C.cellSetoid p.1 ((C.next ^ n) p.1) ∧
      φ (C.vertexOf p.1) (C.vertexOf ((C.next ^ n) p.1)) = h ((C.next ^ n) p.1) - h p.1 := by
    intro n
    induction n with
    | zero => exact ⟨Setoid.refl' _ _, by simp [hself]⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      set e := (C.next ^ n) p.1
      have hcell : C.cellSetoid e (C.next e) := by
        rw [C.next_apply]
        exact Setoid.trans' _ (circleSetoid_right C.rot C.flip e)
          (circleSetoid_left C.rot C.flip (C.flip e))
      have hv : C.vertexOf (C.next e) = C.vertexOf (C.flip e) :=
        (Quotient.sound (show C.vertexSetoid (C.flip e) (C.next e) from
          Relation.EqvGen.rel (C.flip e) (C.next e) (Or.inl (C.next_apply e)))).symm
      refine ⟨Setoid.trans' _ ih.1 hcell, ?_⟩
      rw [← hφ _ (C.vertexOf e) _ ⟨p.1, vertexOf_mem_cellVertices (Setoid.refl' _ _),
        vertexOf_mem_cellVertices ih.1, vertexOf_mem_cellVertices (Setoid.trans' _ ih.1 hcell)⟩,
        ih.2, hv, hd, hnext]
      ring
  have h₁ := (hreg n).2
  rw [hn] at h₁
  simp only [nodeOffset, Sum.elim_inl, pointVertex, h₁]
  linarith

omit hs hC in
/-- Along a segment the potential changes by the cocycle. -/
theorem nodeOffset_sub_segment (x : Place P.count) :
    φ (P.nodeVertex (segTail s x)) (P.nodeVertex (segHead s x)) =
      P.nodeOffset s (segTail s x) - P.nodeOffset s (segHead s x) := by
  have hself := cocycle_self hφ
  have hsucc : ∀ (d : Fin C.size) (i : ℕ) (hi : i < P.count d),
      P.partialCount s d (i + 1) =
        P.partialCount s d i + upper (s ⟨d, ⟨i, hi⟩⟩) - upper (!s ⟨d, ⟨i, hi⟩⟩) :=
    fun d i hi => (partialCount_succ (⟨d, ⟨i, hi⟩⟩ : Point P.count)).trans (by
      rw [sideSign_eq_upper]; ring)
  unfold segTail segHead
  split_ifs with h0 h1 h1
  · simp [nodeVertex, nodeOffset, pointVertex, hself, h0, partialCount]
  · have he : P.count x.1 = 0 := by omega
    simp [nodeVertex, nodeOffset, hd, signedCount_eq_zero he]
  · have := hsucc x.1 (x.2.1 - 1) (by omega)
    rw [show x.2.1 - 1 + 1 = x.2.1 by omega] at this
    simp only [nodeVertex, nodeOffset, Sum.elim_inl, pointVertex, hself]
    linarith
  · have := hsucc x.1 (x.2.1 - 1) (by omega)
    rw [show x.2.1 - 1 + 1 = P.count x.1 by omega, partialCount_count] at this
    simp only [nodeVertex, nodeOffset, Sum.elim_inl, Sum.elim_inr, pointVertex, id, hd]
    linarith

/-- **The potentials of the split graph**: a step changes them by the cocycle. -/
theorem nodeOffset_sub_of_splitStep {u v : P.SplitNode} (h : P.SplitStep s u v) :
    φ (P.nodeVertex u) (P.nodeVertex v) = P.nodeOffset s u - P.nodeOffset s v := by
  have hself := cocycle_self hφ
  rcases h with ⟨p, q, b, hpq, rfl, rfl⟩ | ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · rcases hpq with rfl | rfl | rfl
    · exact nodeOffset_sub_arc hs hC hφ hd p b
    · show φ (C.vertexOf p.1) (C.vertexOf (reversePoint _ _ _ p).1) = _
      rw [fst_reversePoint, hd]
      exact (nodeOffset_sub_reversePoint C.flip_flip P.count_flip p b (C.flip_ne _)
        fun q _ => hs.flip q).symm
    · show φ (pointVertex p) (pointVertex (P.gluePoint p)) = _
      by_cases hk : C.kind p.1 = .glued
      · simp only [pointVertex, fst_gluePoint, vertexOf_glue hk, hd]
        exact (nodeOffset_sub_reversePoint C.glue_glue P.count_glue p b ((C.glue_ne_iff _).2 hk)
          fun q hq => hs.glue q (hq ▸ hk)).symm
      · rw [P.gluePoint_eq_self hk, hself, sub_self]
  · exact nodeOffset_sub_segment hφ hd x
  · obtain ⟨h₁, h₂⟩ := nodeVertex_seg_mem s x
    linarith [nodeOffset_sub_segment hφ hd x, hφ _ _ _ ⟨x.1, h₁, h₂, h₁⟩,
      hself (P.nodeVertex (segTail s x))]

/-- A shortcut in the split graph changes the potential by its sum. -/
theorem walkSum_of_isShortcut {B : ℕ} {w : List C.Vertex} {a b : P.SplitNode}
    (h : IsShortcut C.CellFill (P.SplitStep s) P.nodeVertex B w a b) :
    walkSum φ w = P.nodeOffset s a - P.nodeOffset s b := by
  obtain ⟨l, hhead, hlast, hchain, -, hmoves⟩ := h
  rw [← MovesWithin.walkSum_eq hφ (cocycle_self hφ) hmoves]
  clear hmoves
  induction l generalizing a with
  | nil => simp at hhead
  | cons x l ih =>
    obtain rfl : x = a := by simpa using hhead
    cases l with
    | nil =>
      obtain rfl : x = b := by simpa using hlast
      simp [walkSum]
    | cons y l =>
      obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.1 hchain
      simp only [List.map_cons, walkSum]
      rw [nodeOffset_sub_of_splitStep hs hC hφ hd hxy]
      have := ih (a := y) rfl (by simpa [List.getLast?_cons_cons] using hlast) hrest
      simp only [List.map_cons] at this
      rw [this]
      ring

variable {Q : C.Pattern} {t : Point Q.count → Bool}

/-- **A tracked surface has the same signed numbers of points.** -/
theorem IsTrackedWithin.signedCount_eq {B : ℕ} (h : IsTrackedWithin Q B s t) :
    Q.signedCount t = P.signedCount s := by
  obtain ⟨r, τ, hr⟩ := h
  have hself := cocycle_self hφ
  let o : Q.SplitNode → ℤ := fun u =>
    P.nodeOffset s (mapNode r u) - walkSum φ (nodeTrack τ u)
  have htr : ∀ u : Q.SplitNode, ∃ B, IsTrack C.CellFill B (nodeTrack τ u)
      (P.nodeVertex (mapNode r u)) (Q.nodeVertex u) := by
    rintro (⟨q, b⟩ | v)
    · exact ⟨_, hr.track q⟩
    · exact ⟨1, IsTrack.refl v⟩
  have hseg : ∀ x, φ (Q.nodeVertex (segTail t x)) (Q.nodeVertex (segHead t x)) =
      o (segTail t x) - o (segHead t x) := fun x => by
    obtain ⟨B₁, h₁⟩ := htr (segTail t x)
    obtain ⟨B₂, h₂⟩ := htr (segHead t x)
    have hw := walkSum_of_isShortcut hs hC hφ hd (hr.segment x)
    rw [walkSum_append h₁.last (by rw [List.head?_reverse, h₂.last]),
      IsTrack.walkSum_reverse hφ hself h₂] at hw
    simp only [o]
    linarith
  have hjump : ∀ q b, o (.inl (q, b)) = o (.inl (q, false)) + upper b := fun q b => by
    cases b <;> simp [o, mapNode, nodeTrack, nodeOffset, upper]
    ring
  funext d
  -- run along the dart
  have hrun : ∀ j (hj : j ≤ Q.count d),
      o (segTail t ⟨d, ⟨j, by omega⟩⟩) = Q.partialCount t d j := by
    intro j hj
    induction j with
    | zero => simp [segTail, o, mapNode, nodeTrack, nodeOffset, walkSum, partialCount]
    | succ j ih =>
      have h := hseg ⟨d, ⟨j, by omega⟩⟩
      have hzero : φ (Q.nodeVertex (segTail t ⟨d, ⟨j, by omega⟩⟩))
          (Q.nodeVertex (segHead t ⟨d, ⟨j, by omega⟩⟩)) = 0 := by
        unfold segTail segHead
        rw [dif_pos (show j < Q.count d by omega)]
        split_ifs <;> exact hself _
      rw [hzero, ih (by omega), segHead, dif_pos (show j < Q.count d by omega)] at h
      have hu := hjump ⟨d, ⟨j, by omega⟩⟩ (!t ⟨d, ⟨j, by omega⟩⟩)
      have hv := hjump ⟨d, ⟨j, by omega⟩⟩ (t ⟨d, ⟨j, by omega⟩⟩)
      have hsucc := partialCount_succ (P := Q) (s := t) ⟨d, ⟨j, by omega⟩⟩
      rw [sideSign_eq_upper] at hsucc
      simp only at h hsucc
      rw [segTail, dif_neg (show j + 1 ≠ 0 by omega)]
      simp only [Nat.add_sub_cancel]
      linarith
  have h := hseg ⟨d, Fin.last _⟩
  have hhead : segHead t (⟨d, Fin.last _⟩ : Place Q.count) = .inr (C.vertexOf (C.flip d)) :=
    dif_neg (lt_irrefl _)
  rw [hhead, show (⟨d, Fin.last _⟩ : Place Q.count) = ⟨d, ⟨Q.count d, by omega⟩⟩ from rfl,
    hrun _ le_rfl, partialCount_count] at h
  have hv : Q.nodeVertex (segTail t ⟨d, ⟨Q.count d, by omega⟩⟩) = C.vertexOf d := by
    unfold segTail
    split_ifs <;> rfl
  rw [hv] at h
  simp [nodeVertex, o, mapNode, nodeTrack, nodeOffset, walkSum, hd] at h
  exact h.symm

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
