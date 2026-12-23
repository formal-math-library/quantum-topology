import Canon.Other.Proofs.Lemmas.Knot.CodeValue.CodePlanar
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.CableModel
import Canon.Other.Proofs.Lemmas.KnotPolynomial.QHolonomicity.Close

/-!
# Loop weights round the crossings of a planar diagram

The crossings of a planar code can be contracted along the edges. Undoing the contractions shows
that there are exponents of the visits, one for each, such that for any number of parallels the
planar pairings round the crossings form loops whose value is the sum over letters with the cap
weight, turned by that exponent, on each parallel between two crossings.
-/

namespace Canon.QHolonomicity

open LinkDiagram BracketTransfer Loops

variable (D : LinkDiagram) (j : D.Component → ℕ)

/-- The ends of the parallels between crossings: `true` where the edge starts. -/
abbrev BundlePoint : Type := Parallel D j × Bool

variable {D j}

/-- The slot of the bundle of a point. -/
def bundleSlot (a : BundlePoint D j) : Fin D.numCrossings × Fin 4 :=
  (a.1.1.1, if a.2 then D.outSlot a.1.1.1 a.1.1.2 else D.inSlot a.1.1.1 a.1.1.2)

/-- The place in a bundle, going clockwise round the crossing. -/
def bundleOffset (a : BundlePoint D j) : ℤ := if a.2 then (a.1.2 : ℕ) else -((a.1.2 : ℕ) : ℤ)

/-- The edges between the bundles. -/
def bundleEdge : BundlePoint D j → BundlePoint D j
  | (q, true) => (q.next, false)
  | (q, false) => (q.prev, true)

theorem bundleEdge_involutive : Function.Involutive (bundleEdge (D := D) (j := j)) := by
  rintro ⟨q, _ | _⟩ <;> simp [bundleEdge]

theorem bundleSlot_bundleEdge (a : BundlePoint D j) :
    bundleSlot (bundleEdge a) = D.edge (bundleSlot a) := by
  have key : ∀ q : Parallel D j, bundleSlot (q.next, false) = D.edge (bundleSlot (q, true)) := by
    intro q
    have h : D.isOutgoing (D.edge (q.1.1, D.outSlot q.1.1 q.1.2)) = false := by
      rw [isOutgoing_edge, isOutgoing_outSlot]; rfl
    exact D.inSlot_visitOfSlot h
  obtain ⟨q, _ | _⟩ := a
  · have h := key q.prev
    rw [Parallel.next_prev] at h
    rw [h, D.edge_edge]
    rfl
  · exact key q

theorem bundleSlot_eq_iff {a b : BundlePoint D j} :
    bundleSlot a = bundleSlot b ↔ a.1.1 = b.1.1 ∧ a.2 = b.2 := by
  obtain ⟨⟨⟨c, o⟩, k⟩, e⟩ := a
  obtain ⟨⟨⟨c', o'⟩, k'⟩, e'⟩ := b
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
  · obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h
    cases o <;> cases o' <;> cases e <;> cases e' <;> cases hp : D.isPositive c <;>
      simp [bundleSlot, inSlot, outSlot, hp] at h2 ⊢
  · obtain rfl : e = e' := h'
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rfl

theorem bundlePoint_ext {a b : BundlePoint D j} (h : bundleSlot a = bundleSlot b)
    (h' : bundleOffset a = bundleOffset b) : a = b := by
  obtain ⟨h1, h2⟩ := bundleSlot_eq_iff.1 h
  refine Prod.ext (Parallel.ext h1 ?_) h2
  simp only [bundleOffset, h2] at h'
  split at h' <;> omega

/-- `a` stands before `b` round a vertex with the slots `l`. -/
def IsBefore (l : List (Fin D.numCrossings × Fin 4)) (a b : BundlePoint D j) : Prop :=
  List.Sublist [bundleSlot a, bundleSlot b] l ∨
    bundleSlot a = bundleSlot b ∧ bundleOffset a < bundleOffset b

/-- Blocks and places that fit a list of vertices. -/
structure Fits {ι : Type*} (ls : List (List (Fin D.numCrossings × Fin 4)))
    (blk : BundlePoint D j → ι) (p : BundlePoint D j → ℤ) : Prop where
  blk_iff : ∀ a b, bundleSlot a ∈ ls.flatten → bundleSlot b ∈ ls.flatten →
    (blk a = blk b ↔ ∃ l ∈ ls, bundleSlot a ∈ l ∧ bundleSlot b ∈ l)
  lt_iff : ∀ l ∈ ls, ∀ a b, bundleSlot a ∈ l → bundleSlot b ∈ l → (p a < p b ↔ IsBefore l a b)

variable (D j) in
/-- The points on the bundles at the slots of a list of vertices. -/
def bundlePoints (ls : List (List (Fin D.numCrossings × Fin 4))) : Finset (BundlePoint D j) :=
  Finset.univ.filter fun a => bundleSlot a ∈ ls.flatten

theorem mem_bundlePoints {ls : List (List (Fin D.numCrossings × Fin 4))} {a : BundlePoint D j} :
    a ∈ bundlePoints D j ls ↔ bundleSlot a ∈ ls.flatten := by
  simp [bundlePoints]

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The cap weight of each parallel that starts at one of the points, turned by `e`. -/
def bundleWeight (ls : List (List (Fin D.numCrossings × Fin 4)))
    (e : Fin D.numCrossings × Bool → ℤ) (t : Finset (BundlePoint D j)) : R :=
  ∏ q ∈ (Finset.univ : Finset (Parallel D j)).filter (fun q => bundleSlot (q, true) ∈ ls.flatten),
    capWeight A (decide ((q, true) ∈ t)) (decide ((q.next, false) ∈ t)) *
      ((turnWeight A (decide ((q, true) ∈ t)) ^ e q.1 : Rˣ) : R)

variable (D) in
/-- For any number of parallels the planar pairings round the vertices `ls` form loops whose value
is the sum over letters weighted by `bundleWeight`. -/
def HasTurning (ls : List (List (Fin D.numCrossings × Fin 4)))
    (e : Fin D.numCrossings × Bool → ℤ) : Prop :=
  ∀ (j : D.Component → ℕ) (blk : BundlePoint D j → ℕ) (p : BundlePoint D j → ℤ),
    Fits ls blk p → IsLoopWeight A bundleEdge (bundlePoints D j ls) blk p (bundleWeight A ls e)

/-- The place of a point in the list of vertices. -/
def canonPlace (ls : List (List (Fin D.numCrossings × Fin 4))) (a : BundlePoint D j) : ℕ × ℤ :=
  let i := ls.findIdx fun l => decide (bundleSlot a ∈ l)
  (i, ((ls.getD i []).idxOf (bundleSlot a) : ℤ) * (2 * Fintype.card (Parallel D j) + 1) +
    bundleOffset a)

theorem sublist_pair_iff {X : Type*} [BEq X] [LawfulBEq X] {l : List X} (hl : l.Nodup) {a b : X}
    (ha : a ∈ l) (hb : b ∈ l) : List.Sublist [a, b] l ↔ l.idxOf a < l.idxOf b := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    obtain ⟨hc, hl⟩ := List.nodup_cons.1 hl
    rcases eq_or_ne a c with rfl | hac
    · simp only [List.idxOf_cons_self, List.cons_sublist_cons, List.singleton_sublist]
      rcases eq_or_ne b a with rfl | hba
      · simp [hc]
      · simp [List.idxOf_cons_ne _ hba.symm, List.mem_of_ne_of_mem hba hb]
    · rw [List.idxOf_cons_ne _ hac.symm, List.sublist_cons_iff]
      simp only [List.cons.injEq, hac, false_and, exists_false, or_false]
      have ha' : a ∈ l := List.mem_of_ne_of_mem hac ha
      rcases eq_or_ne b c with rfl | hbc
      · simp only [List.idxOf_cons_self, Nat.not_lt_zero, iff_false]
        exact fun h => hc (h.subset (by simp))
      · rw [List.idxOf_cons_ne _ hbc.symm, ih hl ha' (List.mem_of_ne_of_mem hbc hb)]
        omega

theorem eq_of_mem_of_mem {X : Type*} {ls : List (List X)} (hnd : ls.flatten.Nodup) {l l' : List X}
    (hl : l ∈ ls) (hl' : l' ∈ ls) {x : X} (hx : x ∈ l) (hx' : x ∈ l') : l = l' := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hl'
  have h := (List.nodup_flatten.1 hnd).2
  rcases lt_trichotomy i k with h' | h' | h'
  · exact absurd hx' (fun q => List.pairwise_iff_getElem.1 h i k hi hk h' hx q)
  · subst h'; rfl
  · exact absurd hx (fun q => List.pairwise_iff_getElem.1 h k i hk hi h' hx' q)

theorem findIdx_congr_of_mem {X : Type*} {l : List X} {f g : X → Bool} (h : ∀ m ∈ l, f m = g m) :
    l.findIdx f = l.findIdx g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findIdx_cons, List.findIdx_cons, h a (by simp), ih fun m hm => h m (by simp [hm])]

theorem fits_canonPlace {ls : List (List (Fin D.numCrossings × Fin 4))} (hnd : ls.flatten.Nodup) :
    Fits ls (fun a : BundlePoint D j => (canonPlace ls a).1) fun a => (canonPlace ls a).2 := by
  have hget : ∀ a : BundlePoint D j, bundleSlot a ∈ ls.flatten →
      ∃ h : (canonPlace ls a).1 < ls.length, bundleSlot a ∈ ls[(canonPlace ls a).1] := by
    intro a ha
    obtain ⟨l, hl, hal⟩ := List.mem_flatten.1 ha
    have h : ls.findIdx (fun l => decide (bundleSlot a ∈ l)) < ls.length :=
      List.findIdx_lt_length.2 ⟨l, hl, decide_eq_true hal⟩
    have h' := List.findIdx_getElem (w := h)
    exact ⟨h, by simpa [canonPlace] using h'⟩
  refine ⟨fun a b ha hb => ⟨fun h => ?_, ?_⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := hget a ha
    obtain ⟨_, h3⟩ := hget b hb
    exact ⟨_, List.getElem_mem h1, h2, by simpa only [h] using h3⟩
  · rintro ⟨l, hl, hal, hbl⟩
    show ls.findIdx _ = ls.findIdx _
    refine findIdx_congr_of_mem fun m hm => ?_
    exact decide_eq_decide.2 ⟨fun h => eq_of_mem_of_mem hnd hl hm hal h ▸ hbl,
      fun h => eq_of_mem_of_mem hnd hl hm hbl h ▸ hal⟩
  · intro l hl a b hal hbl
    have hl_eq : ∀ c : BundlePoint D j, bundleSlot c ∈ l →
        ls.getD (ls.findIdx fun m => decide (bundleSlot c ∈ m)) [] = l := by
      intro c hc
      obtain ⟨h1, h2⟩ := hget c (List.mem_flatten.2 ⟨l, hl, hc⟩)
      simp only [canonPlace] at h1 h2
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
      exact eq_of_mem_of_mem hnd (List.getElem_mem h1) hl h2 hc
    have hnl : l.Nodup := (List.nodup_flatten.1 hnd).1 l hl
    have hoff : ∀ c : BundlePoint D j, -(Fintype.card (Parallel D j) : ℤ) < bundleOffset c ∧
        bundleOffset c < Fintype.card (Parallel D j) := by
      intro c
      have h1 : D.strandCopies j c.1.1 ≤ Fintype.card (Parallel D j) := by
        simpa using Fintype.card_le_of_injective (fun k : Fin (D.strandCopies j c.1.1) =>
          (⟨c.1.1, k⟩ : Parallel D j)) fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
      have h2 := c.1.2.isLt
      unfold bundleOffset
      split <;> omega
    simp only [canonPlace, hl_eq a hal, hl_eq b hbl, IsBefore, sublist_pair_iff hnl hal hbl]
    obtain ⟨a1, a2⟩ := hoff a
    obtain ⟨b1, b2⟩ := hoff b
    rcases lt_trichotomy (l.idxOf (bundleSlot a)) (l.idxOf (bundleSlot b)) with h | h | h
    · refine iff_of_true ?_ (.inl h)
      have : ((l.idxOf (bundleSlot a) : ℤ) + 1) * (2 * Fintype.card (Parallel D j) + 1) ≤
          (l.idxOf (bundleSlot b) : ℤ) * (2 * Fintype.card (Parallel D j) + 1) :=
        mul_le_mul_of_nonneg_right (by omega) (by omega)
      linarith
    · have : bundleSlot a = bundleSlot b := (List.idxOf_inj hal).1 h
      simp [this]
    · refine iff_of_false ?_ ?_
      · have : ((l.idxOf (bundleSlot b) : ℤ) + 1) * (2 * Fintype.card (Parallel D j) + 1) ≤
            (l.idxOf (bundleSlot a) : ℤ) * (2 * Fintype.card (Parallel D j) + 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        linarith
      · rintro (h' | ⟨h', -⟩)
        · omega
        · rw [h'] at h; omega

theorem Fits.of_perm {ι : Type*} {ls ls' : List (List (Fin D.numCrossings × Fin 4))}
    {blk : BundlePoint D j → ι} {p : BundlePoint D j → ℤ} (hp : ls.Perm ls') (h : Fits ls blk p) :
    Fits ls' blk p := by
  refine ⟨fun a b ha hb => ?_, fun l hl => h.lt_iff l (hp.mem_iff.2 hl)⟩
  rw [h.blk_iff a b (hp.flatten.mem_iff.2 ha) (hp.flatten.mem_iff.2 hb)]
  exact exists_congr fun l => and_congr_left fun _ => hp.mem_iff

theorem HasTurning.of_perm {ls ls' : List (List (Fin D.numCrossings × Fin 4))}
    {e : Fin D.numCrossings × Bool → ℤ} (hp : ls.Perm ls') (h : HasTurning D A ls e) :
    HasTurning D A ls' e := fun j blk p hf => by
  have hs : bundlePoints D j ls = bundlePoints D j ls' := by
    ext a
    simp only [mem_bundlePoints, hp.flatten.mem_iff]
  have hw : bundleWeight (j := j) A ls e = bundleWeight A ls' e := by
    funext t
    simp only [bundleWeight, hp.flatten.mem_iff]
  exact hs ▸ hw ▸ h j blk p (hf.of_perm hp.symm)

theorem isBefore_trichotomy {l : List (Fin D.numCrossings × Fin 4)} (hl : l.Nodup)
    {a b : BundlePoint D j} (ha : bundleSlot a ∈ l) (hb : bundleSlot b ∈ l) (hne : a ≠ b) :
    IsBefore l a b ∨ IsBefore l b a := by
  simp only [IsBefore, sublist_pair_iff hl ha hb, sublist_pair_iff hl hb ha]
  rcases lt_trichotomy (l.idxOf (bundleSlot a)) (l.idxOf (bundleSlot b)) with h | h | h
  · exact .inl (.inl h)
  · have h' : bundleSlot a = bundleSlot b := (List.idxOf_inj ha).1 h
    rcases lt_trichotomy (bundleOffset a) (bundleOffset b) with h'' | h'' | h''
    · exact .inl (.inr ⟨h', h''⟩)
    · exact absurd (bundlePoint_ext h' h'') hne
    · exact .inr (.inr ⟨h'.symm, h''⟩)
  · exact .inr (.inl h)

theorem Fits.eq_of_blk_eq_of_eq {ι : Type*} {ls : List (List (Fin D.numCrossings × Fin 4))}
    {blk : BundlePoint D j → ι} {p : BundlePoint D j → ℤ} (hf : Fits ls blk p)
    (hnd : ls.flatten.Nodup) {a b : BundlePoint D j} (ha : bundleSlot a ∈ ls.flatten)
    (hb : bundleSlot b ∈ ls.flatten) (h : blk a = blk b) (hp : p a = p b) : a = b := by
  obtain ⟨l, hl, hal, hbl⟩ := (hf.blk_iff a b ha hb).1 h
  by_contra hne
  rcases isBefore_trichotomy ((List.nodup_flatten.1 hnd).1 l hl) hal hbl hne with q | q
  · exact absurd ((hf.lt_iff l hl a b hal hbl).2 q) (by omega)
  · exact absurd ((hf.lt_iff l hl b a hbl hal).2 q) (by omega)

theorem sublist_pair_append {X : Type*} {l₁ l₂ : List X} {a b : X} (ha : a ∈ l₁) (hb : b ∈ l₂) :
    List.Sublist [a, b] (l₁ ++ l₂) :=
  (List.singleton_sublist.2 ha).append (List.singleton_sublist.2 hb)

/-- The slots at the two ends of an edge closed between neighbours come back. -/
theorem HasTurning.close {A' B' : List (Fin D.numCrossings × Fin 4)}
    {ls : List (List (Fin D.numCrossings × Fin 4))} {x : Fin D.numCrossings × Fin 4}
    {e : Fin D.numCrossings × Bool → ℤ}
    (hnd : ((A' ++ x :: D.edge x :: B') :: ls).flatten.Nodup)
    (hcl : ∀ z ∈ ((A' ++ B') :: ls).flatten, D.edge z ∈ ((A' ++ B') :: ls).flatten)
    (h : HasTurning D A ((A' ++ B') :: ls) e) :
    HasTurning D A ((A' ++ x :: D.edge x :: B') :: ls) fun v =>
      if (v.1, D.outSlot v.1 v.2) = x then 0
      else if (v.1, D.outSlot v.1 v.2) = D.edge x then 1 else e v := by
  classical
  set y := D.edge x with hy
  set new := (A' ++ x :: y :: B') :: ls with hnew
  set old := (A' ++ B') :: ls with hold
  have hperm : new.flatten.Perm (x :: y :: old.flatten) := by
    simp only [hnew, hold, List.flatten_cons, List.append_assoc, List.cons_append]
    refine List.perm_middle.trans ((List.Perm.cons _ ?_))
    exact List.perm_middle
  have hnd' := hperm.nodup_iff.1 hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨hxy, hx⟩, hy', -⟩ := hnd'
  have hmem : ∀ z, z ∈ new.flatten ↔ z = x ∨ z = y ∨ z ∈ old.flatten := fun z => by
    simp [hperm.mem_iff]
  -- the visit whose outgoing edge it is, and its turning
  obtain ⟨v₀, hv₀'⟩ : ∃ v : Fin D.numCrossings × Bool,
      (v.1, D.outSlot v.1 v.2) = if D.isOutgoing x then x else y := by
    cases ho : D.isOutgoing x
    · exact ⟨_, D.outSlot_visitOfSlot (x := y) (by rw [hy, isOutgoing_edge, ho]; rfl)⟩
    · exact ⟨_, D.outSlot_visitOfSlot ho⟩
  have hwit : (fun v : Fin D.numCrossings × Bool => if (v.1, D.outSlot v.1 v.2) = x then (0 : ℤ)
      else if (v.1, D.outSlot v.1 v.2) = y then 1 else e v) =
      fun v => if v = v₀ then (if D.isOutgoing x then 0 else 1) else e v := by
    funext v
    have hout : D.isOutgoing (v.1, D.outSlot v.1 v.2) = true := D.isOutgoing_outSlot _ _
    have hinj : (v.1, D.outSlot v.1 v.2) = (v₀.1, D.outSlot v₀.1 v₀.2) ↔ v = v₀ :=
      ⟨fun h => by simpa [D.visitOfSlot_outSlot] using congrArg D.visitOfSlot h, fun h => by rw [h]⟩
    cases ho : D.isOutgoing x
    · have hne : (v.1, D.outSlot v.1 v.2) ≠ x := fun h => by rw [h, ho] at hout; cases hout
      rw [if_neg hne]
      simp only [← hinj, hv₀', ho, Bool.false_eq_true, if_false]
    · have hne : (v.1, D.outSlot v.1 v.2) ≠ y := fun h => by
        rw [h, hy, isOutgoing_edge, ho] at hout; cases hout
      rw [if_neg hne]
      simp only [← hinj, hv₀', ho, if_true]
  rw [hwit]
  intro j blk p hfit
  set n := D.strandCopies j v₀
  let a : Fin n → BundlePoint D j := fun i =>
    if D.isOutgoing x then (⟨v₀, i⟩, true) else (Parallel.next ⟨v₀, i.rev⟩, false)
  let b : Fin n → BundlePoint D j := fun i => bundleEdge (a i)
  have hout : bundleSlot (j := j) = fun c => (c.1.1.1,
      if c.2 then D.outSlot c.1.1.1 c.1.1.2 else D.inSlot c.1.1.1 c.1.1.2) := rfl
  have hv₀ : ∀ k : Fin n, bundleSlot ((⟨v₀, k⟩, true) : BundlePoint D j) =
      if D.isOutgoing x then x else y := fun _ => hv₀'
  have huniq : ∀ q : Parallel D j, bundleSlot (q, true) = (if D.isOutgoing x then x else y) →
      ∃ k : Fin n, (⟨v₀, k⟩ : Parallel D j) = q := by
    rintro ⟨v, k⟩ hq
    obtain rfl : v = v₀ := by
      have := congrArg D.visitOfSlot (hq.trans hv₀'.symm)
      simpa [bundleSlot, D.visitOfSlot_outSlot] using this
    exact ⟨k, rfl⟩
  have hax : ∀ i, bundleSlot (a i) = x := fun i => by
    cases ho : D.isOutgoing x
    · simp only [a, ho, Bool.false_eq_true, if_false]
      rw [show ((Parallel.next ⟨v₀, i.rev⟩, false) : BundlePoint D j) =
        bundleEdge (⟨v₀, i.rev⟩, true) from rfl, bundleSlot_bundleEdge, hv₀, ho]
      simp [hy, D.edge_edge]
    · simp only [a, ho, if_true]
      rw [hv₀, ho]
      rfl
  have hby : ∀ i, bundleSlot (b i) = y := fun i => by
    simp only [b, bundleSlot_bundleEdge, hax, hy]
  have hset : bundlePoints D j new =
      bundlePoints D j old ∪ (Finset.univ.image a ∪ Finset.univ.image b) := by
    have hcov : ∀ c : BundlePoint D j, bundleSlot c = x → ∃ i, a i = c := by
      rintro ⟨q, _ | _⟩ hc
      · have ho : D.isOutgoing x = false := by
          rw [← hc]; exact D.isOutgoing_inSlot _ _
        obtain ⟨k, hk⟩ := huniq q.prev (by
          rw [ho, if_neg Bool.false_ne_true, show ((q.prev, true) : BundlePoint D j) =
            bundleEdge (q, false) from rfl, bundleSlot_bundleEdge, hc])
        exact ⟨k.rev, by simp [a, ho, Fin.rev_rev, hk]⟩
      · have ho : D.isOutgoing x = true := by
          rw [← hc]; exact D.isOutgoing_outSlot _ _
        obtain ⟨k, hk⟩ := huniq q (by rw [hc, ho, if_pos rfl])
        exact ⟨k, by simp [a, ho, hk]⟩
    ext c
    simp only [mem_bundlePoints, hmem, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (q | q | q)
      · exact .inr (.inl (hcov c q))
      · obtain ⟨i, hi⟩ := hcov (bundleEdge c) (by rw [bundleSlot_bundleEdge, q, hy, D.edge_edge])
        exact .inr (.inr ⟨i, by simp only [b, hi]; exact bundleEdge_involutive c⟩)
      · exact .inl q
    · rintro (q | ⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact .inr (.inr q)
      · exact .inl (hax i)
      · exact .inr (.inl (hby i))
  have hl : A' ++ x :: y :: B' ∈ new := List.mem_cons_self ..
  have hxl : x ∈ A' ++ x :: y :: B' := by simp
  have hyl : y ∈ A' ++ x :: y :: B' := by simp
  have hsub : (A' ++ B').Sublist (A' ++ x :: y :: B') :=
    List.Sublist.append_left (((List.Sublist.refl B').cons y).cons x) A'
  have hflat : ∀ z, z ∈ old.flatten → z ∈ new.flatten := fun z q => (hmem z).2 (.inr (.inr q))
  -- the weight of the smaller list, for the same blocks and places
  have hfit' : Fits old blk p := by
    refine ⟨fun c d hc hd => ?_, fun l hl' c d hc hd => ?_⟩
    · rw [hfit.blk_iff c d (hflat _ hc) (hflat _ hd)]
      have cx : bundleSlot c ≠ x := fun q => hx (q ▸ hc)
      have cy : bundleSlot c ≠ y := fun q => hy' (q ▸ hc)
      have dx : bundleSlot d ≠ x := fun q => hx (q ▸ hd)
      have dy : bundleSlot d ≠ y := fun q => hy' (q ▸ hd)
      simp [hnew, hold, cx, cy, dx, dy]
    · rcases List.mem_cons.1 hl' with rfl | hl'
      · rw [hfit.lt_iff _ hl c d (hsub.subset hc) (hsub.subset hd)]
        have hn1 : (A' ++ x :: y :: B').Nodup := (List.nodup_flatten.1 hnd).1 _ hl
        unfold IsBefore
        refine or_congr_left ⟨fun q => ?_, fun q => q.trans hsub⟩
        rw [sublist_pair_iff (hn1.sublist hsub) hc hd]
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.1 hge) with he | he
        · rw [(List.idxOf_inj hd).1 he] at q
          exact absurd (hn1.sublist q) (by simp)
        · have q2 := ((sublist_pair_iff (hn1.sublist hsub) hd hc).2 he).trans hsub
          rw [sublist_pair_iff hn1 (hsub.subset hd) (hsub.subset hc)] at q2
          rw [sublist_pair_iff hn1 (hsub.subset hc) (hsub.subset hd)] at q
          omega
      · exact hfit.lt_iff l (List.mem_cons_of_mem _ hl') c d hc hd
  rw [hset]
  have hxy2 : List.Sublist [x, y] (A' ++ x :: y :: B') :=
    (((List.nil_sublist B').cons_cons y).cons_cons x).trans (List.sublist_append_right A' _)
  refine (h j blk p hfit').insert_bundle A a b bundleEdge_involutive (fun i => rfl) (fun i q => ?_)
    (fun i q => ?_) (fun i k q => hxy ?_) (fun i => ?_) (fun i k => ?_) (fun i k => ?_)
    (fun i k hik => ?_) (fun i c hc hcb => ?_) (fun t _ => ?_) fun t => ?_
  · exact hx (hax i ▸ mem_bundlePoints.1 q)
  · exact hy' (hby i ▸ mem_bundlePoints.1 q)
  · rw [← hax i, ← hby k, q]
  · exact (hfit.blk_iff _ _ ((hmem _).2 (.inl (hax i))) ((hmem _).2 (.inr (.inl (hby i))))).2
      ⟨_, hl, hax i ▸ hxl, hby i ▸ hyl⟩
  · exact (hfit.blk_iff _ _ ((hmem _).2 (.inl (hax i))) ((hmem _).2 (.inl (hax k)))).2
      ⟨_, hl, hax i ▸ hxl, hax k ▸ hxl⟩
  · rw [hfit.lt_iff _ hl _ _ (hax i ▸ hxl) (hby k ▸ hyl)]
    exact .inl (by rw [hax, hby]; exact hxy2)
  · rw [hfit.lt_iff _ hl _ _ (hax i ▸ hxl) (hax k ▸ hxl),
      hfit.lt_iff _ hl _ _ (hby k ▸ hyl) (hby i ▸ hyl)]
    have hai : ∀ i : Fin n, bundleOffset (a i) =
        (if D.isOutgoing x then ((i : ℕ) : ℤ) else -((i.rev : ℕ) : ℤ)) ∧ bundleOffset (b i) =
        (if D.isOutgoing x then -((i : ℕ) : ℤ) else ((i.rev : ℕ) : ℤ)) := by
      intro i
      cases ho : D.isOutgoing x
      · have ha' : a i = (Parallel.next ⟨v₀, i.rev⟩, false) := if_neg (by simp [ho])
        simp only [b, ha', bundleEdge, Parallel.prev_next]
        exact ⟨rfl, rfl⟩
      · have ha' : a i = (⟨v₀, i⟩, true) := if_pos ho
        simp only [b, ha', bundleEdge]
        exact ⟨rfl, rfl⟩
    have : (i : ℕ) < k := hik
    refine ⟨.inr ⟨(hax i).trans (hax k).symm, ?_⟩, .inr ⟨(hby k).trans (hby i).symm, ?_⟩⟩ <;>
      simp only [hai i, hai k, Fin.val_rev] <;> split <;> omega
  · have hcs := mem_bundlePoints.1 hc
    obtain ⟨l, hl', hcl', hal⟩ := (hfit.blk_iff _ _ (hflat _ hcs) ((hmem _).2 (.inl (hax i)))).1 hcb
    obtain rfl := eq_of_mem_of_mem hnd hl hl' (hax i ▸ hxl) hal
    rw [hfit.lt_iff _ hl' _ _ hcl' hal, hfit.lt_iff _ hl' _ _ (hby i ▸ hyl) hcl']
    have hcx : bundleSlot c ≠ x := fun q => hx (q ▸ hcs)
    have hcy : bundleSlot c ≠ y := fun q => hy' (q ▸ hcs)
    simp only [List.mem_append, List.mem_cons, hcx, hcy, false_or] at hcl'
    rcases hcl' with q | q
    · exact .inl (.inl (by rw [hax]; exact sublist_pair_append q (by simp)))
    · refine .inr (.inl ?_)
      rw [hby]
      exact (((List.singleton_sublist.2 q).cons_cons y).cons x).trans
        (List.sublist_append_right A' _)
  · -- the weight
    have hfilter : (Finset.univ : Finset (Parallel D j)).filter
        (fun q => bundleSlot (q, true) ∈ new.flatten) = (Finset.univ.filter
          fun q : Parallel D j => bundleSlot (q, true) ∈ old.flatten) ∪
        Finset.univ.image fun k : Fin n => (⟨v₀, k⟩ : Parallel D j) := by
      ext ⟨v, k⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmem, Finset.mem_union,
        Finset.mem_image]
      constructor
      · intro q
        rcases or_assoc.2 q with q | q
        · right
          obtain ⟨k', hk'⟩ := huniq ⟨v, k⟩ (by
            have hzo : D.isOutgoing (bundleSlot ((⟨v, k⟩, true) : BundlePoint D j)) = true :=
              D.isOutgoing_outSlot _ _
            rcases q with q | q <;> cases ho : D.isOutgoing x <;>
              simp [q, ho, hy, isOutgoing_edge] at hzo ⊢)
          exact ⟨k', hk'⟩
        · exact .inl q
      · rintro (q | ⟨k', hk'⟩)
        · exact .inr (.inr q)
        · rw [← hk', hv₀]
          split <;> tauto
    have hdisj : ∀ q : Parallel D j, bundleSlot (q, true) ∈ old.flatten → q.1 ≠ v₀ := by
      rintro ⟨v, k⟩ hq rfl
      rw [hv₀ k] at hq
      split at hq <;> tauto
    rw [bundleWeight, hfilter, Finset.prod_union (Finset.disjoint_left.2 fun q hq hq' => ?_),
      Finset.prod_image fun k _ k' _ q => eq_of_heq (Sigma.mk.inj q).2, mul_comm]
    · congr 1
      · cases ho : D.isOutgoing x
        · rw [← Equiv.prod_comp Fin.revPerm]
          refine Finset.prod_congr rfl fun k _ => ?_
          simp only [a, b, ho, Bool.false_eq_true, if_false, if_true, bundleEdge,
            Parallel.prev_next, Fin.revPerm_apply, zpow_one]
          cases decide (((⟨v₀, k.rev⟩, true) : BundlePoint D j) ∈ t) <;>
            cases decide ((Parallel.next ⟨v₀, k.rev⟩, false) ∈ t) <;>
            simp [capWeight, turnWeight] <;> grind [Units.mul_inv, Units.inv_mul]
        · refine Finset.prod_congr rfl fun k _ => ?_
          simp [a, b, ho, bundleEdge]
      · refine Finset.prod_congr rfl fun q hq => ?_
        rw [Finset.mem_filter] at hq
        have h2 : bundleSlot (q.next, false) ∈ old.flatten := by
          rw [show ((q.next, false) : BundlePoint D j) = bundleEdge (q, true) from rfl,
            bundleSlot_bundleEdge]
          exact hcl _ hq.2
        rw [if_neg (hdisj q hq.2)]
        simp [mem_bundlePoints, hq.2, h2]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hq'
      exact hdisj _ (Finset.mem_filter.1 hq).2 rfl
  · refine Finset.prod_congr rfl fun q hq => ?_
    rw [Finset.mem_filter] at hq
    have h2 : bundleSlot (q.next, false) ∈ old.flatten := by
      rw [show ((q.next, false) : BundlePoint D j) = bundleEdge (q, true) from rfl,
        bundleSlot_bundleEdge]
      exact hcl _ hq.2
    simp [mem_bundlePoints, hq.2, h2]

theorem sublist_pair_append_iff {X : Type*} {l₁ l₂ : List X} {a b : X}
    (hnd : (l₁ ++ l₂).Nodup) :
    List.Sublist [a, b] (l₁ ++ l₂) ↔
      List.Sublist [a, b] l₁ ∨ (a ∈ l₁ ∧ b ∈ l₂) ∨ List.Sublist [a, b] l₂ := by
  classical
  refine ⟨fun h => ?_, ?_⟩
  · have ha : a ∈ l₁ ++ l₂ := h.subset (by simp)
    have hb : b ∈ l₁ ++ l₂ := h.subset (by simp)
    have h' := (sublist_pair_iff hnd ha hb).1 h
    obtain ⟨n1, n2, hd⟩ := List.nodup_append'.1 hnd
    by_cases a1 : a ∈ l₁ <;> by_cases b1 : b ∈ l₁ <;>
      simp only [List.idxOf_append, a1, b1, if_true, if_false] at h'
    · exact .inl ((sublist_pair_iff n1 a1 b1).2 h')
    · exact .inr (.inl ⟨a1, (List.mem_append.1 hb).resolve_left b1⟩)
    · have := List.idxOf_lt_length_iff.2 b1
      omega
    · exact .inr (.inr ((sublist_pair_iff n2 ((List.mem_append.1 ha).resolve_left a1)
        ((List.mem_append.1 hb).resolve_left b1)).2 (by omega)))
  · rintro (h | ⟨ha, hb⟩ | h)
    · exact h.trans (List.sublist_append_left _ _)
    · exact sublist_pair_append ha hb
    · exact h.trans (List.sublist_append_right _ _)

/-- The first slots of a vertex may be moved to its end. -/
theorem HasTurning.rotate {P Q : List (Fin D.numCrossings × Fin 4)}
    {ls : List (List (Fin D.numCrossings × Fin 4))} {e : Fin D.numCrossings × Bool → ℤ}
    (hnd : ((P ++ Q) :: ls).flatten.Nodup)
    (hcl : ∀ z ∈ ((P ++ Q) :: ls).flatten, D.edge z ∈ ((P ++ Q) :: ls).flatten)
    (h : HasTurning D A ((P ++ Q) :: ls) e) :
    HasTurning D A ((Q ++ P) :: ls) fun v =>
      e v - (if (v.1, D.outSlot v.1 v.2) ∈ P then 1 else 0) +
        if D.edge (v.1, D.outSlot v.1 v.2) ∈ P then 1 else 0 := by
  classical
  set old := (P ++ Q) :: ls with hold
  set new := (Q ++ P) :: ls with hnew
  have hperm : new.flatten.Perm old.flatten := by
    simp only [hold, hnew, List.flatten_cons]
    exact List.perm_append_comm.append_right _
  have hnd' : new.flatten.Nodup := hperm.nodup_iff.2 hnd
  intro j blk p hfit
  set q : BundlePoint D j → ℤ := fun a => (canonPlace old a).2
  have hq := fits_canonPlace (j := j) hnd
  have hblk : ∀ a b, bundleSlot a ∈ old.flatten → bundleSlot b ∈ old.flatten →
      (blk a = blk b ↔ ∃ l ∈ old, bundleSlot a ∈ l ∧ bundleSlot b ∈ l) := fun a b ha hb => by
    rw [hfit.blk_iff a b (hperm.mem_iff.2 ha) (hperm.mem_iff.2 hb)]
    simp [hold, hnew, or_comm]
  have hfit' : Fits old blk q := ⟨hblk, hq.lt_iff⟩
  have h0 := h j blk q hfit'
  set M := (bundlePoints D j old).filter fun a => bundleSlot a ∈ P
  set N : ℤ := 2 * (∑ a ∈ bundlePoints D j old, |q a|) + 1
  have hl0 : P ++ Q ∈ old := List.mem_cons_self ..
  have hPQ : ∀ a ∈ P, a ∈ P ++ Q := fun a ha => List.mem_append_left _ ha
  have hn0 : (P ++ Q).Nodup := (List.nodup_flatten.1 hnd).1 _ hl0
  have hn1 : (Q ++ P).Nodup := (List.nodup_flatten.1 hnd').1 _ (List.mem_cons_self ..)
  obtain ⟨-, -, hdj⟩ := List.nodup_append'.1 hn0
  have h1 := h0.rotate A (M := M) (Finset.filter_subset _ _) N (fun a ha b hb => ?_)
    fun a ha b hb hbM hab => ?_
  rotate_left
  · have e1 : |q a| ≤ ∑ c ∈ bundlePoints D j old, |q c| :=
      Finset.single_le_sum (fun c _ => abs_nonneg (q c)) ha
    have e2 : |q b| ≤ ∑ c ∈ bundlePoints D j old, |q c| :=
      Finset.single_le_sum (fun c _ => abs_nonneg (q c)) hb
    have := le_abs_self (q a)
    have := neg_abs_le (q b)
    omega
  · simp only [M, Finset.mem_filter] at ha hbM
    have hbP : bundleSlot b ∉ P := fun h => hbM ⟨hb, h⟩
    obtain ⟨l, hl, hal, hbl⟩ :=
      (hblk a b (mem_bundlePoints.1 ha.1) (mem_bundlePoints.1 hb)).1 hab
    obtain rfl := eq_of_mem_of_mem hnd hl hl0 hal (hPQ _ ha.2)
    exact (hq.lt_iff _ hl a b hal hbl).2
      (.inl (sublist_pair_append ha.2 ((List.mem_append.1 hbl).resolve_left hbP)))
  have hs : bundlePoints D j new = bundlePoints D j old := by
    ext a
    simp only [mem_bundlePoints, hperm.mem_iff]
  rw [hs]
  have hinj : ∀ a ∈ bundlePoints D j old, ∀ b ∈ bundlePoints D j old, blk a = blk b →
      (if a ∈ M then q a + N else q a) = (if b ∈ M then q b + N else q b) → a = b := by
    intro a ha b hb hab he
    refine hfit'.eq_of_blk_eq_of_eq hnd (mem_bundlePoints.1 ha) (mem_bundlePoints.1 hb) hab ?_
    have e1 : |q a| ≤ ∑ c ∈ bundlePoints D j old, |q c| :=
      Finset.single_le_sum (fun c _ => abs_nonneg (q c)) ha
    have e2 : |q b| ≤ ∑ c ∈ bundlePoints D j old, |q c| :=
      Finset.single_le_sum (fun c _ => abs_nonneg (q c)) hb
    have := le_abs_self (q a); have := neg_abs_le (q a)
    have := le_abs_self (q b); have := neg_abs_le (q b)
    split at he <;> split at he <;> omega
  have h2 := h1.of_refines A (blk' := blk) (p' := p) (fun _ _ _ _ hab => hab) ?_ hinj
    fun a _ b _ c _ d _ _ _ hab hne => absurd hab hne
  · intro g hg
    rw [h2 g hg]
    refine Finset.sum_congr rfl fun t _ => congrArg _ ?_
    -- the turning gained at the moved ends
    have hMP : ∏ z ∈ M, (((turnWeight A (decide (z ∈ t)))⁻¹ : Rˣ) : R) =
        ∏ r ∈ Finset.univ.filter (fun r : Parallel D j => bundleSlot (r, true) ∈ old.flatten),
          ((if bundleSlot (r, true) ∈ P then
              (((turnWeight A (decide ((r, true) ∈ t)))⁻¹ : Rˣ) : R) else 1) *
            if bundleSlot (r.next, false) ∈ P then
              (((turnWeight A (decide ((r.next, false) ∈ t)))⁻¹ : Rˣ) : R) else 1) := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter, ← Finset.prod_filter,
        ← Finset.prod_filter_mul_prod_filter_not M (fun z => z.2 = true)]
      congr 1
      · refine Finset.prod_nbij' (fun z => z.1) (fun r => (r, true)) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨r, o⟩ hz
          simp only [M, Finset.mem_filter, mem_bundlePoints] at hz ⊢
          obtain ⟨⟨hz1, hz2⟩, rfl⟩ := hz
          exact ⟨⟨Finset.mem_univ _, hz1⟩, hz2⟩
        · intro r hr
          simp only [M, Finset.mem_filter, mem_bundlePoints] at hr ⊢
          exact ⟨⟨hr.1.2, hr.2⟩, trivial⟩
        · rintro ⟨r, o⟩ hz
          simp only [Finset.mem_filter] at hz
          obtain ⟨-, rfl⟩ := hz
          rfl
        · exact fun r _ => rfl
        · rintro ⟨r, o⟩ hz
          simp only [Finset.mem_filter] at hz
          obtain ⟨-, rfl⟩ := hz
          rfl
      · refine Finset.prod_nbij' (fun z => z.1.prev) (fun r => (r.next, false)) ?_ ?_ ?_ ?_ ?_
        · rintro ⟨r, o⟩ hz
          simp only [M, Finset.mem_filter, mem_bundlePoints, Bool.not_eq_true] at hz ⊢
          obtain ⟨⟨hz1, hz2⟩, rfl⟩ := hz
          refine ⟨⟨Finset.mem_univ _, ?_⟩, by rwa [Parallel.next_prev]⟩
          rw [show ((r.prev, true) : BundlePoint D j) = bundleEdge (r, false) from rfl,
            bundleSlot_bundleEdge]
          exact hcl _ hz1
        · intro r hr
          simp only [M, Finset.mem_filter, mem_bundlePoints] at hr ⊢
          refine ⟨⟨?_, hr.2⟩, Bool.false_ne_true⟩
          rw [show ((r.next, false) : BundlePoint D j) = bundleEdge (r, true) from rfl,
            bundleSlot_bundleEdge]
          exact hcl _ hr.1.2
        · rintro ⟨r, o⟩ hz
          simp only [Finset.mem_filter, Bool.not_eq_true] at hz
          obtain ⟨-, rfl⟩ := hz
          simp
        · intro r _; simp
        · rintro ⟨r, o⟩ hz
          simp only [Finset.mem_filter, Bool.not_eq_true] at hz
          obtain ⟨-, rfl⟩ := hz
          simp
    beta_reduce
    rw [hMP]
    unfold bundleWeight
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr (by simp [hperm.mem_iff]) fun r _ => ?_
    have e1 : ((r.1.1, D.outSlot r.1.1 r.1.2)) = bundleSlot ((r, true) : BundlePoint D j) := rfl
    have e2 : D.edge (bundleSlot ((r, true) : BundlePoint D j)) = bundleSlot (r.next, false) :=
      (bundleSlot_bundleEdge (r, true)).symm
    simp only [e1, e2]
    generalize decide ((r, true) ∈ t) = u, decide ((r.next, false) ∈ t) = v
    have key : capWeight A u v * (((turnWeight A v)⁻¹ : Rˣ) : R) =
        capWeight A u v * ((turnWeight A u : Rˣ) : R) := by
      cases u <;> cases v <;> simp [capWeight, turnWeight]
    generalize e r.1 = m
    set T := ((turnWeight A u : Rˣ) : R)
    set T' := (((turnWeight A u)⁻¹ : Rˣ) : R)
    have hT : T' * T = 1 := (turnWeight A u).inv_mul
    split_ifs <;>
      simp only [sub_zero, add_zero, sub_add_cancel, zpow_sub, zpow_add, zpow_one, Units.val_mul,
        mul_one, one_mul] <;>
      first
        | ring1
        | linear_combination ((turnWeight A u ^ m : Rˣ) : R) * key
        | linear_combination ((turnWeight A u ^ m : Rˣ) : R) * T' * key +
            capWeight A u v * ((turnWeight A u ^ m : Rˣ) : R) * hT
  · intro a ha b hb hab
    obtain ⟨l, hl, hal, hbl⟩ :=
      (hblk a b (mem_bundlePoints.1 ha) (mem_bundlePoints.1 hb)).1 hab
    have hMl : ∀ c : BundlePoint D j, bundleSlot c ∈ l → (c ∈ M ↔ bundleSlot c ∈ P) :=
      fun c hc => by
      simp only [M, Finset.mem_filter, mem_bundlePoints, and_iff_right_iff_imp]
      exact fun _ => List.mem_flatten.2 ⟨l, hl, hc⟩
    have hN' : ∀ c ∈ bundlePoints D j old, |q c| ≤ ∑ c ∈ bundlePoints D j old, |q c| :=
      fun c hc => Finset.single_le_sum (fun c _ => abs_nonneg (q c)) hc
    have := le_abs_self (q a); have := neg_abs_le (q a); have := hN' a ha
    have := le_abs_self (q b); have := neg_abs_le (q b); have := hN' b hb
    rcases List.mem_cons.1 hl with rfl | hl'
    · rw [hfit.lt_iff _ (List.mem_cons_self ..) a b (by simpa [or_comm] using hal)
        (by simpa [or_comm] using hbl)]
      have hqa : q a < q b ↔ IsBefore (P ++ Q) a b := hq.lt_iff _ hl0 a b hal hbl
      simp only [IsBefore, sublist_pair_append_iff hn0] at hqa
      simp only [IsBefore, sublist_pair_append_iff hn1, hMl a hal, hMl b hbl]
      have nP : ∀ {x}, x ∈ P → x ∈ Q → False := fun hx hx' => hdj hx hx'
      have sP : ∀ {x y}, List.Sublist [x, y] P → x ∈ P ∧ y ∈ P := fun h =>
        ⟨h.subset (by simp), h.subset (by simp)⟩
      have sQ : ∀ {x y}, List.Sublist [x, y] Q → x ∈ Q ∧ y ∈ Q := fun h =>
        ⟨h.subset (by simp), h.subset (by simp)⟩
      by_cases pa : bundleSlot a ∈ P <;> by_cases pb : bundleSlot b ∈ P <;>
        simp only [pa, pb, if_true, if_false]
      · constructor
        · intro h
          rcases hqa.1 (by omega) with (h' | ⟨_, h'⟩ | h') | h'
          · exact .inl (.inr (.inr h'))
          · exact (nP pb h').elim
          · exact (nP pa (sQ h').1).elim
          · exact .inr h'
        · intro h
          have : q a < q b := hqa.2 (by
            rcases h with (h' | ⟨h', _⟩ | h') | h'
            · exact (nP pa (sQ h').1).elim
            · exact (nP pa h').elim
            · exact .inl (.inl h')
            · exact .inr h')
          omega
      · refine iff_of_false (by omega) ?_
        rintro ((h' | ⟨h', _⟩ | h') | ⟨h', _⟩)
        · exact nP pa (sQ h').1
        · exact nP pa h'
        · exact pb (sP h').2
        · exact pb (h' ▸ pa)
      · refine iff_of_true (by omega) (.inl (.inr (.inl ⟨?_, trivial⟩)))
        exact (List.mem_append.1 hal).resolve_left pa
      · have aQ := (List.mem_append.1 hal).resolve_left pa
        have bQ := (List.mem_append.1 hbl).resolve_left pb
        rw [hqa]
        refine or_congr_left ?_
        constructor
        · rintro (h' | ⟨h', _⟩ | h')
          · exact absurd (sP h').1 pa
          · exact (pa h').elim
          · exact .inl h'
        · rintro (h' | ⟨_, h'⟩ | h')
          · exact .inr (.inr h')
          · exact h'.elim
          · exact absurd (sP h').1 pa
    · have hsep : ∀ c : BundlePoint D j, bundleSlot c ∈ l → bundleSlot c ∉ P := fun c hc h =>
        (List.nodup_append'.1 (List.flatten_cons ▸ hnd :)).2.2 (hPQ _ h)
          (List.mem_flatten.2 ⟨l, hl', hc⟩)
      have ha' := hsep a hal
      have hb' := hsep b hbl
      rw [if_neg (mt (hMl a hal).1 ha'), if_neg (mt (hMl b hbl).1 hb'),
        hfit.lt_iff l (List.mem_cons_of_mem _ hl') a b hal hbl, hq.lt_iff l hl a b hal hbl]

theorem isBefore_of_sublist {l l' : List (Fin D.numCrossings × Fin 4)} (hs : l.Sublist l')
    (hn : l'.Nodup) {a b : BundlePoint D j} (ha : bundleSlot a ∈ l) (hb : bundleSlot b ∈ l) :
    IsBefore l' a b ↔ IsBefore l a b := by
  refine or_congr_left ⟨fun h => ?_, fun h => h.trans hs⟩
  rw [sublist_pair_iff hn (hs.subset ha) (hs.subset hb)] at h
  rw [sublist_pair_iff (hn.sublist hs) ha hb]
  by_contra hge
  rcases eq_or_lt_of_le (not_lt.1 hge) with he | he
  · rw [(List.idxOf_inj hb).1 he] at h
    omega
  · have q2 := ((sublist_pair_iff (hn.sublist hs) hb ha).2 he).trans hs
    rw [sublist_pair_iff hn (hs.subset hb) (hs.subset ha)] at q2
    omega

/-- A vertex may be split into two that do not interlace. -/
theorem HasTurning.split {A' B' C' : List (Fin D.numCrossings × Fin 4)}
    {ls : List (List (Fin D.numCrossings × Fin 4))} {x y : Fin D.numCrossings × Fin 4}
    {e : Fin D.numCrossings × Bool → ℤ}
    (hnd : ((A' ++ x :: y :: (C' ++ B')) :: ls).flatten.Nodup)
    (h : HasTurning D A ((A' ++ x :: y :: (C' ++ B')) :: ls) e) :
    HasTurning D A ((A' ++ x :: B') :: (y :: C') :: ls) e := by
  classical
  intro j blk p hfit
  set u := A' ++ x :: B' with hu
  set v := y :: C' with hv
  set m := A' ++ x :: y :: (C' ++ B') with hm
  have hperm : (u :: v :: ls).flatten.Perm (m :: ls).flatten := by
    simp only [List.flatten_cons, hu, hv, hm, List.append_assoc, List.cons_append]
    refine List.Perm.append_left A' (List.Perm.cons x ?_)
    refine List.perm_middle.trans (List.Perm.cons y ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  have hu' : u.Sublist m := by
    refine List.Sublist.append_left ?_ A'
    exact ((List.sublist_append_right C' B').cons y).cons_cons x
  have hv' : v.Sublist m :=
    ((List.sublist_append_left C' B').cons_cons y |>.cons x).trans (List.sublist_append_right A' _)
  have hmm : m ∈ m :: ls := List.mem_cons_self ..
  have hnm : m.Nodup := (List.nodup_flatten.1 hnd).1 _ hmm
  -- a point of the first part comes before or after all of the second
  have hout : ∀ c, c ∈ u → (∀ d ∈ v, List.Sublist [c, d] m) ∨ (∀ d ∈ v, List.Sublist [d, c] m) := by
    intro c hc
    simp only [hu, List.mem_append, List.mem_cons] at hc
    have hs : m = (A' ++ [x]) ++ (v ++ B') := by simp [hm, hv]
    rcases hc with hc | rfl | hc
    · exact .inl fun d hd => hs ▸ sublist_pair_append (by simp [hc]) (by simp [hd])
    · exact .inl fun d hd => hs ▸ sublist_pair_append (by simp) (by simp [hd])
    · exact .inr fun d hd => hs ▸
        (sublist_pair_append hd hc).trans (List.sublist_append_right _ _)
  have hfm := fits_canonPlace (j := j) hnd
  set q : BundlePoint D j → ℤ := fun a => (canonPlace (m :: ls) a).2
  set b' : BundlePoint D j → ℕ := fun a => (canonPlace (m :: ls) a).1
  have hs : bundlePoints D j (u :: v :: ls) = bundlePoints D j (m :: ls) := by
    ext a
    simp only [mem_bundlePoints, hperm.mem_iff]
  have hw : bundleWeight (j := j) A (u :: v :: ls) e = bundleWeight A (m :: ls) e := by
    funext t
    simp only [bundleWeight, hperm.mem_iff]
  rw [hs, hw]
  have hsplit : ∀ a b : BundlePoint D j, bundleSlot a ∈ (m :: ls).flatten →
      bundleSlot b ∈ (m :: ls).flatten → blk a = blk b →
      ∃ l ∈ u :: v :: ls, bundleSlot a ∈ l ∧ bundleSlot b ∈ l :=
    fun a b ha hb h => (hfit.blk_iff a b (hperm.mem_iff.2 ha) (hperm.mem_iff.2 hb)).1 h
  refine (h j b' q hfm).of_refines A (fun a ha b hb hab => ?_) (fun a ha b hb hab => ?_)
    (fun a ha b hb h1 h2 =>
      hfm.eq_of_blk_eq_of_eq hnd (mem_bundlePoints.1 ha) (mem_bundlePoints.1 hb) h1 h2)
    fun a ha b hb c hc d hd hac hbd hab hne => ?_
  · obtain ⟨l, hl, hal, hbl⟩ := hsplit a b (mem_bundlePoints.1 ha) (mem_bundlePoints.1 hb) hab
    refine (hfm.blk_iff a b (mem_bundlePoints.1 ha) (mem_bundlePoints.1 hb)).2 ?_
    rcases List.mem_cons.1 hl with rfl | hl'
    · exact ⟨m, hmm, hu'.subset hal, hu'.subset hbl⟩
    rcases List.mem_cons.1 hl' with rfl | hl'
    · exact ⟨m, hmm, hv'.subset hal, hv'.subset hbl⟩
    · exact ⟨l, List.mem_cons_of_mem _ hl', hal, hbl⟩
  · obtain ⟨l, hl, hal, hbl⟩ := hsplit a b (mem_bundlePoints.1 ha) (mem_bundlePoints.1 hb) hab
    rw [hfit.lt_iff l hl a b hal hbl]
    rcases List.mem_cons.1 hl with rfl | hl'
    · rw [hfm.lt_iff m hmm a b (hu'.subset hal) (hu'.subset hbl),
        isBefore_of_sublist hu' hnm hal hbl]
    rcases List.mem_cons.1 hl' with rfl | hl'
    · rw [hfm.lt_iff m hmm a b (hv'.subset hal) (hv'.subset hbl),
        isBefore_of_sublist hv' hnm hal hbl]
    · exact hfm.lt_iff l (List.mem_cons_of_mem _ hl') a b hal hbl
  · have fa := mem_bundlePoints.1 ha
    have fb := mem_bundlePoints.1 hb
    obtain ⟨l₁, hl₁, a₁, c₁⟩ := hsplit a c fa (mem_bundlePoints.1 hc) hac
    obtain ⟨l₂, hl₂, b₂, d₂⟩ := hsplit b d fb (mem_bundlePoints.1 hd) hbd
    obtain ⟨l₀, hl₀, a₀, b₀⟩ := (hfm.blk_iff a b fa fb).1 hab
    have hl12 : l₁ ≠ l₂ := fun heq => hne ((hfit.blk_iff a b (hperm.mem_iff.2 fa)
      (hperm.mem_iff.2 fb)).2 ⟨l₁, hl₁, a₁, heq ▸ b₂⟩)
    have hother : ∀ l ∈ ls, ∀ z, z ∈ l → z ∈ m → False := fun l hl z hz hz' =>
      (List.nodup_append'.1 (List.flatten_cons ▸ hnd :)).2.2 hz' (List.mem_flatten.2 ⟨l, hl, hz⟩)
    have hin : ∀ (z : BundlePoint D j) (l : List (Fin D.numCrossings × Fin 4)), l ∈ u :: v :: ls →
        bundleSlot z ∈ l → bundleSlot z ∈ m → l = u ∨ l = v := by
      intro z l hl hz hz'
      rcases List.mem_cons.1 hl with hl | hl
      · exact .inl hl
      rcases List.mem_cons.1 hl with hl | hl
      · exact .inr hl
      · exact (hother l hl _ hz hz').elim
    rcases List.mem_cons.1 hl₀ with rfl | hl₀
    swap
    · -- both lie in an unchanged vertex
      have : ∀ (z : BundlePoint D j) (l : List (Fin D.numCrossings × Fin 4)), l ∈ u :: v :: ls →
          bundleSlot z ∈ l → bundleSlot z ∈ l₀ → l = l₀ := fun z l hl hz hz' =>
        eq_of_mem_of_mem (hperm.nodup_iff.2 hnd) hl
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl₀)) hz hz'
      exact (hl12 ((this a l₁ hl₁ a₁ a₀).trans (this b l₂ hl₂ b₂ b₀).symm)).elim
    rintro ⟨p1, p2, p3⟩
    have lt_of : ∀ z w : BundlePoint D j, List.Sublist [bundleSlot z, bundleSlot w] m → q z < q w :=
      fun z w hzw =>
        (hfm.lt_iff m hmm z w (hzw.subset (by simp)) (hzw.subset (by simp))).2 (.inl hzw)
    rcases hin a l₁ hl₁ a₁ a₀ with rfl | rfl <;> rcases hin b l₂ hl₂ b₂ b₀ with rfl | rfl
    · exact hl12 rfl
    · rcases hout _ c₁ with k | k
      · have := lt_of _ _ (k _ b₂); omega
      · have := lt_of _ _ (k _ d₂); omega
    · rcases hout _ b₂ with k | k
      · have := lt_of _ _ (k _ a₁); omega
      · have := lt_of _ _ (k _ c₁); omega
    · exact hl12 rfl

/-- Every vertex may be turned. -/
theorem exists_hasTurning_of_isRotated {ls ls' : List (List (Fin D.numCrossings × Fin 4))}
    (hrot : List.Forall₂ List.IsRotated ls ls') :
    ∀ pre : List (List (Fin D.numCrossings × Fin 4)), (pre ++ ls).flatten.Nodup →
      (∀ z ∈ (pre ++ ls).flatten, D.edge z ∈ (pre ++ ls).flatten) →
      (∃ e, HasTurning D A (pre ++ ls) e) → ∃ e, HasTurning D A (pre ++ ls') e := by
  induction hrot with
  | nil => exact fun _ _ _ h => h
  | @cons l l' ls ls' hl _ ih =>
    intro pre hnd hcl ⟨e, he⟩
    obtain ⟨k, rfl⟩ := hl
    rw [← List.rotate_mod, List.rotate_eq_drop_append_take_mod, Nat.mod_mod]
    set k' := k % l.length
    have hperm : (pre ++ l :: ls).Perm ((l.take k' ++ l.drop k') :: (pre ++ ls)) := by
      rw [List.take_append_drop]
      exact List.perm_middle
    have he' := (he.of_perm A hperm).rotate A (hperm.flatten.nodup_iff.1 hnd)
      fun z hz => hperm.flatten.mem_iff.1 (hcl z (hperm.flatten.mem_iff.2 hz))
    have hperm' : ((l.drop k' ++ l.take k') :: (pre ++ ls)).Perm
        ((pre ++ [l.drop k' ++ l.take k']) ++ ls) := by
      rw [List.append_assoc]
      exact List.perm_middle.symm
    have hflat :
        ((pre ++ [l.drop k' ++ l.take k']) ++ ls).flatten.Perm (pre ++ l :: ls).flatten := by
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.append_assoc]
      refine List.Perm.append_left _ ?_
      rw [← List.append_assoc]
      exact List.Perm.append_right _ (List.perm_append_comm.trans (by rw [List.take_append_drop]))
    simpa [List.append_assoc] using ih (pre ++ [l.drop k' ++ l.take k'])
      (hflat.nodup_iff.2 hnd)
      (fun z hz => hflat.mem_iff.2 (hcl z (hflat.mem_iff.1 hz))) ⟨_, he'.of_perm A hperm'⟩

open CodeValue in
theorem stateSlots_coe_map (l : List (Vertex D.slotEnd)) :
    stateSlots (↑(l.map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) : State D.slotEnd) =
      ↑(l.map fun v => v.slots).flatten := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, ← Multiset.cons_coe, stateSlots, Multiset.cons_bind, ← stateSlots, ih]
    rfl

open CodeValue in
/-- All vertices of a state that can be contracted to the end have turnings. -/
theorem exists_hasTurning_of_value {S : State D.slotEnd} {w : Word}
    (hv : Value D.codeEdges S w) : IsGood D.codeEdges S →
    ∀ l : List (Vertex D.slotEnd),
      (↑(l.map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) : State D.slotEnd) = S →
      ∃ e, HasTurning D A (l.map fun v => v.slots) e := by
  classical
  induction hv with
  | done l₀ h₀ =>
    intro _ l hl
    have h0 : (l.map fun v => v.slots).flatten = [] := by
      have h1 := stateSlots_coe_map (D := D) l
      rw [hl, stateSlots_coe_map] at h1
      have : (l₀.map fun v => v.slots).flatten = [] :=
        List.flatten_eq_nil_iff.2 fun m hm => by
          obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hm
          exact h₀ v hv
      rw [this] at h1
      exact Multiset.coe_eq_zero _ |>.1 h1.symm
    refine ⟨fun _ => 0, fun j blk p _ => ?_⟩
    have h1 : bundlePoints D j (l.map fun v => v.slots) = ∅ := by
      ext a
      simp [mem_bundlePoints, h0]
    rw [h1]
    exact isLoopWeight_empty A (by simp [bundleWeight, h0])
  | @step x S T w hC _ ih =>
    intro hS l hl
    have hgood := hS.of_contract hC
    have hclosed : ∀ {U : State D.slotEnd} (_ : IsGood D.codeEdges U) (m : List (Vertex D.slotEnd)),
        (↑(m.map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) : State D.slotEnd) = U →
        (m.map fun v => v.slots).flatten.Nodup ∧
          ∀ z ∈ (m.map fun v => v.slots).flatten, D.edge z ∈ (m.map fun v => v.slots).flatten := by
      rintro U hU m rfl
      have h1 := hU.nodup
      have h2 := hU.closed
      rw [stateSlots_coe_map] at h1 h2
      exact ⟨Multiset.coe_nodup.1 h1, fun z hz => h2 z hz⟩
    -- any representatives can be got from chosen ones by turning
    have finish : ∀ l₁ : List (Vertex D.slotEnd),
        (↑(l₁.map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) : State D.slotEnd) = S →
        (∃ e, HasTurning D A (l₁.map fun v => v.slots) e) →
        ∃ e, HasTurning D A (l.map fun v => v.slots) e := by
      intro l₁ h₁ hT
      have hq : ∀ (a b : List (Vertex D.slotEnd)),
          (a.map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))).Perm (b.map fun v => ⟦v⟧) →
          ∃ c : List (Vertex D.slotEnd),
            c.Perm b ∧ List.Forall₂ List.IsRotated (a.map fun v => v.slots)
            (c.map fun v => v.slots) := by
        intro a
        induction a with
        | nil =>
          intro b hb
          obtain rfl : b = [] := List.map_eq_nil_iff.1 hb.symm.eq_nil
          exact ⟨[], .refl _, .nil⟩
        | cons a as iha =>
          intro b hb
          obtain ⟨c, hc, hcq⟩ := List.mem_map.1 (hb.subset (List.mem_cons_self ..))
          obtain ⟨b₁, b₂, rfl⟩ := List.append_of_mem hc
          have hb' : (as.map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))).Perm
              ((b₁ ++ b₂).map fun v => ⟦v⟧) := by
            have := hb.trans (List.Perm.map _ (List.perm_middle (a := c)))
            rw [List.map_cons, List.map_cons, hcq] at this
            exact this.cons_inv
          obtain ⟨d, hd, hd'⟩ := iha _ hb'
          exact ⟨c :: d, (hd.cons c).trans List.perm_middle.symm,
            .cons (Vertex.Rot.isRotated (Quotient.exact hcq.symm)) hd'⟩
      obtain ⟨c, hc, hrot⟩ := hq l₁ l (Multiset.coe_eq_coe.1 (h₁.trans hl.symm))
      obtain ⟨hn, hc'⟩ := hclosed hS l₁ h₁
      obtain ⟨e, he⟩ := exists_hasTurning_of_isRotated A hrot [] hn hc' hT
      exact ⟨e, he.of_perm A (hc.map _)⟩
    cases hC with
    | join u v A' B' C' hu hv R =>
      set g := u.graft v A' x (D.codeEdges.partner x) B' C' hu hv (D.codeEdges.flip x) with hg
      let lR := R.toList.map fun q => q.out
      have hR :
          (↑(lR.map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) : State D.slotEnd) = R := by
        simp [lR, Function.comp_def]
      have hT' : (↑((g :: lR).map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) :
          State D.slotEnd) = ⟦g⟧ ::ₘ R := by
        rw [List.map_cons, ← Multiset.cons_coe, hR]
      obtain ⟨e, he⟩ := ih hgood (g :: lR) hT'
      have h₁ : (↑((u :: v :: lR).map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) :
          State D.slotEnd) = ⟦u⟧ ::ₘ ⟦v⟧ ::ₘ R := by
        rw [List.map_cons, List.map_cons, ← Multiset.cons_coe, ← Multiset.cons_coe, hR]
      refine finish (u :: v :: lR) h₁ ?_
      obtain ⟨hn, -⟩ := hclosed hS _ h₁
      obtain ⟨-, hc⟩ := hclosed hgood _ hT'
      have hgs : g.slots = A' ++ (C' ++ B') := rfl
      simp only [List.map_cons, hgs] at he hc
      simp only [List.map_cons, hu, hv, List.append_assoc, List.singleton_append] at hn ⊢
      have hp : ((A' ++ x :: D.edge x :: (C' ++ B')) :: lR.map fun v => v.slots).flatten.Perm
          ((A' ++ x :: B') :: (D.edge x :: C') :: lR.map fun v => v.slots).flatten := by
        simp only [List.flatten_cons, List.append_assoc, List.cons_append]
        refine List.Perm.append_left A' (List.Perm.cons x (List.Perm.symm ?_))
        refine List.perm_middle.trans (List.Perm.cons _ ?_)
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
      have hn' := hp.nodup_iff.2 hn
      exact ⟨_, (HasTurning.close (x := x) A (A' := A') (B' := C' ++ B') hn' hc he).split A hn'⟩
    | close v A' B' hv R =>
      set g := v.close A' x (D.codeEdges.partner x) B' hv (D.codeEdges.flip x) with hg
      let lR := R.toList.map fun q => q.out
      have hR :
          (↑(lR.map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) : State D.slotEnd) = R := by
        simp [lR, Function.comp_def]
      have hT' : (↑((g :: lR).map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) :
          State D.slotEnd) = ⟦g⟧ ::ₘ R := by
        rw [List.map_cons, ← Multiset.cons_coe, hR]
      obtain ⟨e, he⟩ := ih hgood (g :: lR) hT'
      have h₁ : (↑((v :: lR).map fun v => (⟦v⟧ : Quotient (rotSetoid D.slotEnd))) :
          State D.slotEnd) = ⟦v⟧ ::ₘ R := by
        rw [List.map_cons, ← Multiset.cons_coe, hR]
      refine finish (v :: lR) h₁ ?_
      obtain ⟨hn, -⟩ := hclosed hS _ h₁
      obtain ⟨-, hc⟩ := hclosed hgood _ hT'
      have hgs : g.slots = A' ++ B' := rfl
      simp only [List.map_cons, hgs] at he hc
      simp only [List.map_cons, hv] at hn ⊢
      exact ⟨_, HasTurning.close (x := x) A hn hc he⟩

/-- The crossings of a planar diagram have turnings. -/
theorem exists_hasTurning (hP : D.IsPlanar) :
    ∃ e, HasTurning D A ((List.finRange D.numCrossings).map D.crossingSlots) e := by
  obtain ⟨w, hw⟩ := exists_hasValue hP
  obtain ⟨e, he⟩ := exists_hasTurning_of_value A hw (codeState_isGood hP)
    ((List.finRange D.numCrossings).map D.crossingVertex ++
      List.replicate D.numFreeCircles (D.circleVertex ())) (codeState_uncoloured D).symm
  refine ⟨e, fun j blk p hf => ?_⟩
  have hls : ((List.finRange D.numCrossings).map D.crossingVertex ++
      List.replicate D.numFreeCircles (D.circleVertex ())).map (fun v => v.slots) =
      (List.finRange D.numCrossings).map D.crossingSlots ++
        List.replicate D.numFreeCircles [] := by
    rw [List.map_append, List.map_map, List.map_replicate]
    rfl
  rw [hls] at he
  have hfl : ((List.finRange D.numCrossings).map D.crossingSlots ++
      List.replicate D.numFreeCircles []).flatten =
      ((List.finRange D.numCrossings).map D.crossingSlots).flatten := by simp
  have hf' : Fits ((List.finRange D.numCrossings).map D.crossingSlots ++
      List.replicate D.numFreeCircles []) blk p := by
    refine ⟨fun a b ha hb => ?_, fun l hl a b hal hbl => ?_⟩
    · rw [hf.blk_iff a b (hfl ▸ ha) (hfl ▸ hb)]
      exact exists_congr fun l => ⟨fun h => ⟨List.mem_append_left _ h.1, h.2⟩, fun h =>
        ⟨(List.mem_append.1 h.1).resolve_right fun q => by
          simp [(List.eq_of_mem_replicate q)] at h, h.2⟩⟩
    · rcases List.mem_append.1 hl with h | h
      · exact hf.lt_iff l h a b hal hbl
      · rw [List.eq_of_mem_replicate h] at hal
        simp at hal
  have := he j blk p hf'
  have hw : bundleWeight (j := j) A ((List.finRange D.numCrossings).map D.crossingSlots ++
      List.replicate D.numFreeCircles []) e =
      bundleWeight A ((List.finRange D.numCrossings).map D.crossingSlots) e := by
    funext t
    simp only [bundleWeight, hfl]
  rw [hw] at this
  simpa only [bundlePoints, hfl] using this

end Canon.QHolonomicity
