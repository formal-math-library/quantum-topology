import Canon.Other.Proofs.Knot.Tangle.BottomTangleClosure
import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PartialCodeJoins
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Turning

/-!
# A closed braid cut open is a bottom tangle

Let a closed braid word be drawn with its strands running upwards between nested minima and
maxima, the position `0` on the outside. For each cycle of the permutation we choose a level at
which the outermost strand lies on this cycle. Pulling the outermost point at these levels down
to the bottom line gives a bottom tangle whose plain closure has the code of the closed braid.
-/

namespace Canon.BraidWord

open SlicedTangle BraidGroup BottomTangleDiagram

variable {n m : ℕ}

namespace Cut

/-- The line with `i` strands going down, `i` going up and `a` pairs of bottom end points. -/
def line (i a : ℕ) : List (TangleEnd Unit) :=
  List.replicate i ((), false) ++ (List.replicate i ((), true) ++ bottomEnds a)

theorem length_bottomEnds (a : ℕ) : (bottomEnds a).length = 2 * a := by
  simp [List.length_flatten, mul_comm]

theorem bottomEnds_succ (a : ℕ) :
    bottomEnds (a + 1) = ((), false) :: ((), true) :: bottomEnds a := by
  simp [bottomEnds, List.replicate_succ]

theorem bottomEnds_succ' (a : ℕ) :
    bottomEnds (a + 1) = bottomEnds a ++ [((), false), ((), true)] := by
  simp [bottomEnds, List.replicate_succ']

/-- The slice of the `a`-th small arc. -/
def arcSlice (a : ℕ) : Slice Unit (NoCoupon Unit) := ⟨bottomEnds a, .cup ((), false), []⟩

theorem slices_framedArcs : ∀ a : ℕ,
    (framedArcs (0 : Fin a → ℤ)).slices = (List.range a).map arcSlice
  | 0 => rfl
  | a + 1 => by
    change (((framedArc 0).whiskerRight []).comp
      ((framedArcs (0 : Fin a → ℤ)).whiskerLeft (bottomEnds 1))).slices = _
    simp only [SlicedTangle.comp, slices_whiskerLeft, slices_framedArcs a, List.map_map,
      List.range_succ_eq_map, List.map_cons]
    refine (congrArg₂ (· ++ ·) (show ((framedArc 0).whiskerRight []).slices = [arcSlice 0] from ?_)
      (List.map_congr_left fun x _ => ?_)).trans (List.singleton_append)
    · rfl
    · simp [arcSlice, Slice.whisker, bottomEnds_succ]

/-- The code of the small arcs: they join the two points of each pair. -/
structure ArcFits {t : List (TangleEnd Unit)} (a : ℕ) (p : PartialCode [] t) : Prop where
  signs : p.signs = []
  numFree : p.numFree = 0
  pairs : ∀ b < a, p.Joins (.inr (2 * b)) (.inr (2 * b + 1))

theorem exists_arcFits : ∀ a : ℕ,
    ∃ h : IsPath [] ((List.range a).map arcSlice) (bottomEnds a),
      ArcFits a ((PartialCode.initial []).addWord _ h)
  | 0 => ⟨rfl, ⟨rfl, rfl, fun b hb => absurd hb (Nat.not_lt_zero b)⟩⟩
  | a + 1 => by
    obtain ⟨h, hfit⟩ := exists_arcFits a
    have hpath : ∀ {u}, (arcSlice a).src = u →
        IsPath u [arcSlice a] (arcSlice a).tgt := fun e => ⟨e, rfl⟩
    have hsrc : (arcSlice a).src = bottomEnds a := by simp [arcSlice, Slice.src, Generator.src]
    have htgt : (arcSlice a).tgt = bottomEnds (a + 1) := by
      simp [arcSlice, Slice.tgt, Generator.tgt, bottomEnds_succ', TangleEnd.flip]
    suffices ∀ u, u = bottomEnds a → ∀ v, v = bottomEnds (a + 1) →
        ∀ (h : IsPath [] ((List.range a).map arcSlice) u),
          ArcFits a ((PartialCode.initial []).addWord _ h) → ∀ h' : IsPath u [arcSlice a] v,
            ArcFits (a + 1) (PartialCode.addWord _ h' ((PartialCode.initial []).addWord _ h)) by
      have h' : IsPath (bottomEnds a) [arcSlice a] (bottomEnds (a + 1)) := htgt ▸ hpath hsrc
      rw [List.range_succ, List.map_append, List.map_singleton]
      exact ⟨h.append h', by rw [PartialCode.addWord_append]; exact this _ rfl _ rfl h hfit h'⟩
    intro u _ v _ h hfit h'
    obtain ⟨rfl, rfl⟩ := h'
    generalize (PartialCode.initial []).addWord _ h = p at hfit
    have hl := length_bottomEnds a
    change ArcFits (a + 1) (p.addCup (bottomEnds a) [] ((), false))
    refine ⟨?_, ?_, fun b hb => ?_⟩
    · exact (PartialCode.signs_addCup _ _ _ p).1.trans hfit.signs
    · exact (PartialCode.signs_addCup _ _ _ p).2.trans hfit.numFree
    · rcases Nat.lt_or_ge b a with hb' | hb'
      · simpa [PartialCode.cupShift, hl, show b < a from hb', show 2 * b + 1 < 2 * a by omega]
          using PartialCode.joins_addCup (bottomEnds a) [] ((), false) (hfit.pairs b hb')
      · rw [show b = a by omega]
        simpa [hl] using PartialCode.joins_addCup_new (bottomEnds a) [] ((), false) p

variable (w : BraidWord n)

/-- The number of a slot. -/
def slot (x : Fin w.length × Fin 4) : PartialCode.Place := .inl (x.1.1, x.2)

/-- No letter strictly between the levels `c` and `c'` moves the position `p`. -/
def Quiet (c c' : ℕ) (p : Fin n) : Prop :=
  ∀ d : Fin w.length, c ≤ d → (d : ℕ) < c' → ¬ w.Touches d p

/-- The code below a line when the first `k` letters are drawn, `a` pairs are not yet used, and
the positions from `i` on are closed. -/
structure CodeFits {t : List (TangleEnd Unit)} (k a i : ℕ) (p : PartialCode [] t) : Prop where
  signs : p.signs = (w.take k).map Prod.snd
  mid : ∀ (c c' : Fin w.length) (q : Fin n), c < c' → (c' : ℕ) < k → w.Touches c q →
    w.Touches c' q → Quiet w (c + 1) c' q →
      p.Joins (slot w (slotOf w c true q)) (slot w (slotOf w c' false q))
  last : ∀ (c : Fin w.length) (q : Fin n), (q : ℕ) < i → (c : ℕ) < k → w.Touches c q →
    Quiet w (c + 1) k q → p.Joins (slot w (slotOf w c true q)) (.inr (2 * i - 1 - q))
  first : ∀ (c : Fin w.length) (q : Fin n), (q : ℕ) < i → (c : ℕ) < k → w.Touches c q →
    Quiet w 0 c q → p.Joins (.inr q) (slot w (slotOf w c false q))
  free : ∀ q : Fin n, (q : ℕ) < i → Quiet w 0 k q → p.Joins (.inr q) (.inr (2 * i - 1 - q))
  wrap : ∀ (c c' : Fin w.length) (q : Fin n), i ≤ (q : ℕ) → (c : ℕ) < k → (c' : ℕ) < k →
    w.Touches c q → w.Touches c' q → Quiet w (c + 1) k q → Quiet w 0 c' q →
      p.Joins (slot w (slotOf w c true q)) (slot w (slotOf w c' false q))
  pairs : ∀ b < a, p.Joins (.inr (2 * i + 2 * b)) (.inr (2 * i + 2 * b + 1))

/-- Among the letters below a level that move a position there is a last one. -/
theorem exists_last {k : ℕ} {q : Fin n} (h : ¬ Quiet w 0 k q) :
    ∃ c : Fin w.length, (c : ℕ) < k ∧ w.Touches c q ∧ Quiet w (c + 1) k q := by
  simp only [Quiet, not_forall, not_not] at h
  obtain ⟨d, -, hd, ht⟩ := h
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j : Fin w.length => (j : ℕ) < k ∧ w.Touches j q) id
    ⟨d, by simp [hd, ht]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmax
  exact ⟨c, hc.1, hc.2, fun j h₁ h₂ h₃ => absurd (Fin.le_def.1 (hmax j ⟨h₂, h₃⟩)) (by simpa using h₁)⟩

/-- A piece before the closing: the one through a bottom position of the braid, or the one at an
end point on the bottom line. -/
inductive Node (n m : ℕ)
  | pos (q : Fin n)
  | left (r : Fin m)
  | right (r : Fin m)

variable (lev : Fin m → ℕ) (start : Fin m → Fin n) (cyc : Fin n → Fin m)

/-- The component of a node. -/
def Node.label : Node n m → Fin m
  | .pos q => cyc q
  | .left r => r
  | .right r => r

/-- The node that goes on at the top of the strand starting at `q`, after `j` cuts. -/
def current (j : ℕ) (q : Fin n) : Node n m :=
  if (cyc q : ℕ) < j ∧ start (cyc q) = q then .right (cyc q) else .pos q

/-- The pieces below a line when the first `k` letters are drawn, `j` cuts are made and the
positions from `i` on are closed. -/
structure TraceFits {s t : List (TangleEnd Unit)} (k j i : ℕ) (q : StrandTrace s t) : Prop where
  exists_map : ∃ (φ : Node n m → Fin q.numPieces) (g : Fin q.numPieces → Fin m),
    Function.Surjective φ ∧ (∀ x, g (φ x) = x.label cyc) ∧
    (∀ (r : Fin m) (h : 2 * r.1 < s.length), q.bottom ⟨_, h⟩ = φ (.left r)) ∧
    (∀ (r : Fin m) (h : 2 * r.1 + 1 < s.length), q.bottom ⟨_, h⟩ = φ (.right r)) ∧
    (∀ (x : Fin n) (h : x.1 < t.length), x.1 < i → q.top ⟨_, h⟩ = φ (.pos x)) ∧
    (∀ (x : Fin n) (h : 2 * i - 1 - x.1 < t.length), x.1 < i →
      q.top ⟨_, h⟩ = φ (current start cyc j (topOf w k x))) ∧
    (∀ (r : Fin m) (h : 2 * i + 2 * (r.1 - j) < t.length), j ≤ r.1 →
      q.top ⟨_, h⟩ = φ (.left r)) ∧
    (∀ (r : Fin m) (h : 2 * i + 2 * (r.1 - j) + 1 < t.length), j ≤ r.1 →
      q.top ⟨_, h⟩ = φ (.right r)) ∧
    (∀ r : Fin m, r.1 < j → φ (.left r) = φ (.pos (start r))) ∧
    ∀ x : Fin n, i ≤ x.1 → φ (.pos x) = φ (current start cyc j (topOf w k x))

/-- There is a word of slices from the bottom end points to `t` with the given properties of the
code and the trace. -/
def Reaches (t : List (TangleEnd Unit)) (p₀ : PartialCode [] (bottomEnds m))
    (P : ∀ u, PartialCode [] u → StrandTrace (bottomEnds m) u → Prop) : Prop :=
  ∃ (v : List (Slice Unit (NoCoupon Unit))) (h : IsPath (bottomEnds m) v t),
    P t (p₀.addWord v h) ((StrandTrace.initial _).addWord v h)

theorem Reaches.extend {t u : List (TangleEnd Unit)} {p₀ : PartialCode [] (bottomEnds m)}
    {P Q : ∀ u, PartialCode [] u → StrandTrace (bottomEnds m) u → Prop} (h : Reaches t p₀ P)
    (x : Slice Unit (NoCoupon Unit)) (hx : x.src = t) (hu : x.tgt = u)
    (step : ∀ p q, P x.src p q → Q x.tgt (PartialCode.addSlice x p) (StrandTrace.addSlice x q)) :
    Reaches u p₀ Q := by
  subst hx hu
  obtain ⟨v, hv, hP⟩ := h
  have h' : IsPath x.src [x] x.tgt := ⟨rfl, rfl⟩
  refine ⟨v ++ [x], hv.append h', ?_⟩
  rw [PartialCode.addWord_append v [x] hv h', StrandTrace.addWord_append v [x] hv h']
  exact step _ _ hP

/-- The slice of a minimum. -/
def cupSlice (m i : ℕ) : Slice Unit (NoCoupon Unit) :=
  ⟨List.replicate i ((), false), .cup ((), false), List.replicate i ((), true) ++ bottomEnds m⟩

/-- The slice of a letter, with `a` pairs at the right. -/
def letterSlice (n : ℕ) (e : Fin (n - 1) × Bool) (a : ℕ) : Slice Unit (NoCoupon Unit) :=
  ⟨List.replicate n ((), false) ++ List.replicate (n - 2 - e.1) ((), true),
    .crossing ((), true) ((), true) e.2, List.replicate e.1 ((), true) ++ bottomEnds a⟩

/-- The slice of a cut, with `a` pairs left at the right. -/
def cutSlice (n a : ℕ) : Slice Unit (NoCoupon Unit) :=
  ⟨List.replicate n ((), false) ++ List.replicate (n - 1) ((), true), .cap ((), true),
    ((), true) :: bottomEnds a⟩

/-- The slice of a maximum. -/
def capSlice (i : ℕ) : Slice Unit (NoCoupon Unit) :=
  ⟨List.replicate i ((), false), .cap ((), false), List.replicate i ((), true)⟩

theorem replicate_succ_down (i : ℕ) : List.replicate (i + 1) (((), false) : TangleEnd Unit) =
    List.replicate i ((), false) ++ [((), false)] :=
  List.replicate_succ'

theorem src_letterSlice (e : Fin (n - 1) × Bool) (a : ℕ) : (letterSlice n e a).src = line n a := by
  have : List.replicate n (((), true) : TangleEnd Unit) = List.replicate (n - 2 - e.1) ((), true) ++
      ([((), true), ((), true)] ++ List.replicate e.1 ((), true)) := by
    rw [show [((), true), ((), true)] = List.replicate 2 (((), true) : TangleEnd Unit) from rfl,
      ← List.replicate_add, ← List.replicate_add]
    congr 1
    have := e.1.isLt
    omega
  simp [letterSlice, Slice.src, Generator.src, line, this]

theorem tgt_letterSlice (e : Fin (n - 1) × Bool) (a : ℕ) : (letterSlice n e a).tgt = line n a :=
  src_letterSlice e a

theorem src_cutSlice (hn : 0 < n) (a : ℕ) : (cutSlice n a).src = line n (a + 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
  simp [cutSlice, Slice.src, Generator.src, line, bottomEnds_succ, TangleEnd.flip,
    List.replicate_succ' (n := n) (a := (((), true) : TangleEnd Unit))]

theorem tgt_cutSlice (hn : 0 < n) (a : ℕ) : (cutSlice n a).tgt = line n a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one.2 hn
  simp [cutSlice, Slice.tgt, Generator.tgt, line,
    List.replicate_succ' (n := n) (a := (((), true) : TangleEnd Unit))]

theorem src_capSlice (i : ℕ) : (capSlice i).src = line (i + 1) 0 := by
  rw [line, replicate_succ_down]
  simp [capSlice, Slice.src, Generator.src, bottomEnds, TangleEnd.flip, List.replicate_succ]

theorem tgt_capSlice (i : ℕ) : (capSlice i).tgt = line i 0 := by
  simp [capSlice, Slice.tgt, Generator.tgt, line]

theorem src_cupSlice (i : ℕ) : (cupSlice m i).src = line i m := by
  simp [cupSlice, Slice.src, Generator.src, line]

theorem tgt_cupSlice (i : ℕ) : (cupSlice m i).tgt = line (i + 1) m := by
  rw [line, replicate_succ_down]
  simp [cupSlice, Slice.tgt, Generator.tgt, TangleEnd.flip, List.replicate_succ]

theorem slot_slotOf_eq (c : Fin w.length) (o : Bool) (q : Fin n) :
    slot w (slotOf w c o q) = .inl (c.1, slotAt (w.get c).2 o (decide (q = right (w.get c).1))) :=
  rfl

theorem codeFits_letter (c : Fin w.length) (e : Fin (n - 1)) (b : Bool) (hwc : w.get c = (e, b))
    (a : ℕ) {p : PartialCode [] (letterSlice n (e, b) a).src} (hp : CodeFits w c a n p) :
    CodeFits w (c + 1) a n (PartialCode.addSlice (letterSlice n (e, b) a) p) ∧
      (PartialCode.addSlice (letterSlice n (e, b) a) p).numFree = p.numFree := by
  refine ⟨?_, PartialCode.numFree_addCrossing _ _ _ _ _ p⟩
  have he := e.isLt
  have hlen : (List.replicate n (((), false) : TangleEnd Unit) ++
      List.replicate (n - 2 - e) ((), true)).length = 2 * n - 2 - e := by
    simp
    omega
  have hnum : p.1 = c.1 := by
    have := congrArg List.length hp.signs
    simpa [PartialCode.signs, c.isLt.le] using this
  change CodeFits w (c + 1) a n (p.addCrossing
    (List.replicate n ((), false) ++ List.replicate (n - 2 - e) ((), true))
    (List.replicate e ((), true) ++ bottomEnds a) ((), true) ((), true) b)
  set f := PartialCode.crossingShift (2 * n - 2 - e) c.1 (firstSlot ((), true) ((), true) b)
    with hf
  have step : ∀ {x y}, p.Joins x y →
      (p.addCrossing (List.replicate n ((), false) ++ List.replicate (n - 2 - e) ((), true))
        (List.replicate e ((), true) ++ bottomEnds a) ((), true) ((), true) b).Joins (f x) (f y) :=
    fun h => by
      have := PartialCode.joins_addCrossing (List.replicate n ((), false) ++
        List.replicate (n - 2 - e) ((), true)) (List.replicate e ((), true) ++ bottomEnds a)
        ((), true) ((), true) b h
      rwa [hlen, hnum] at this
  have fslot : ∀ x, f (slot w x) = slot w x := fun x => rfl
  have htouch : ∀ q, w.Touches c q ↔ q = left e ∨ q = right e := fun q => by
    simp only [Touches, hwc]
  have fS : ∀ q : Fin n, f (.inr (2 * n - 1 - q.1)) =
      if w.Touches c q then slot w (slotOf w c false q) else .inr (2 * n - 1 - q.1) := by
    intro q
    have := q.isLt
    by_cases hq : w.Touches c q
    · rw [if_pos hq, slot_slotOf_eq, hwc]
      rcases (htouch q).1 hq with rfl | rfl
      · simp only [hf, PartialCode.crossingShift, left, right, Fin.ext_iff]
        rw [if_neg (by omega), if_pos (by omega)]
        cases b <;> simp [firstSlot, slotAt]
        decide
      · simp only [hf, PartialCode.crossingShift, right]
        rw [if_pos (by omega)]
        cases b <;> simp [firstSlot, slotAt]
    · rw [if_neg hq]
      have hq' := not_or.1 fun h => hq ((htouch q).2 h)
      simp only [left, right, Fin.ext_iff] at hq'
      simp only [hf, PartialCode.crossingShift]
      rw [if_neg (by omega), if_neg (by omega)]
  have fC : ∀ q : Fin n, f (.inr q.1) = .inr q.1 := fun q => by
    have := q.isLt
    simp only [hf, PartialCode.crossingShift]
    rw [if_neg (by omega), if_neg (by omega)]
  have quiet : ∀ {x : ℕ} {q : Fin n}, Quiet w x (c + 1) q → Quiet w x c q :=
    fun h d h₁ h₂ => h d h₁ (by omega)
  have quiet' : ∀ {x : ℕ} {q : Fin n}, x ≤ c.1 → Quiet w x (c + 1) q → ¬ w.Touches c q :=
    fun hx h => h c hx (Nat.lt_succ_self _)
  refine ⟨?_, fun d d' q hd hd' ht ht' hq => ?_, fun d q hi hd ht hq => ?_,
    fun d q hi hd ht hq => ?_, fun q hi hq => ?_, fun d d' q hi => absurd hi (not_le.2 q.isLt),
    fun b' hb' => ?_⟩
  · refine (PartialCode.signs_addCrossing _ _ _ _ _ p).trans ?_
    refine (congrArg (· ++ _) hp.signs).trans ?_
    rw [List.take_succ_eq_append_getElem c.isLt]
    have : (w[(c : ℕ)]).2 = b := congrArg Prod.snd hwc
    rw [List.map_append, List.map_singleton, this]
    cases b <;> rfl
  · rcases Nat.lt_or_ge d'.1 c.1 with hlt | hge
    · simpa only [fslot] using step (hp.mid d d' q hd hlt ht ht' hq)
    · obtain rfl : d' = c := Fin.ext (by omega)
      have := step (hp.last d q q.isLt (by exact hd) ht hq)
      rwa [fslot, fS, if_pos ht'] at this
  · rcases Nat.lt_or_ge d.1 c.1 with hlt | hge
    · have := step (hp.last d q hi hlt ht (quiet hq))
      rwa [fslot, fS, if_neg (quiet' (by omega) hq)] at this
    · obtain rfl : d = c := Fin.ext (by omega)
      have hnew := PartialCode.joins_addCrossing_left (List.replicate n ((), false) ++
        List.replicate (n - 2 - e) ((), true)) (List.replicate e ((), true) ++ bottomEnds a)
        ((), true) ((), true) b p
      rw [hlen, hnum] at hnew
      rw [slot_slotOf_eq, hwc]
      rcases (htouch q).1 ht with rfl | rfl
      · rw [show slotAt b true (decide (left e = right e)) = 1 - firstSlot ((), true) ((), true) b
          by cases b <;> simp [firstSlot, slotAt, left, right, Fin.ext_iff],
          show 2 * n - 1 - (left e).1 = 2 * n - 2 - e + 1 by simp [left]; omega]
        exact hnew.2.symm
      · rw [show slotAt b true (decide (right e = right e)) = 2 - firstSlot ((), true) ((), true) b
          by cases b <;> simp [firstSlot, slotAt],
          show 2 * n - 1 - (right e).1 = 2 * n - 2 - e by simp [right]; omega]
        exact hnew.1.symm
  · rcases Nat.lt_or_ge d.1 c.1 with hlt | hge
    · simpa only [fslot, fC] using step (hp.first d q hi hlt ht hq)
    · obtain rfl : d = c := Fin.ext (by omega)
      have := step (hp.free q hi hq)
      rwa [fC, fS, if_pos ht] at this
  · have := step (hp.free q hi (quiet hq))
    rwa [fC, fS, if_neg (quiet' (Nat.zero_le _) hq)] at this
  · have := step (hp.pairs b' hb')
    simp only [hf, PartialCode.crossingShift] at this
    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this

theorem codeFits_cut (k a : ℕ) (hn : 0 < n) {p : PartialCode [] (cutSlice n a).src}
    (hp : CodeFits w k (a + 1) n p) :
    CodeFits w k a n (PartialCode.addSlice (cutSlice n a) p) ∧
      (PartialCode.addSlice (cutSlice n a) p).numFree = p.numFree := by
  have hlen : (List.replicate n (((), false) : TangleEnd Unit) ++
      List.replicate (n - 1) ((), true)).length = 2 * n - 1 := by
    simp
    omega
  set l := List.replicate n (((), false) : TangleEnd Unit) ++ List.replicate (n - 1) ((), true)
  set r := (((), true) : TangleEnd Unit) :: bottomEnds a
  change CodeFits w k a n (p.addCap l r ((), true)) ∧ (p.addCap l r ((), true)).numFree = _
  have kept : ∀ {x y}, p.Joins x y → x ≠ .inr (2 * n - 1) → x ≠ .inr (2 * n) →
      y ≠ .inr (2 * n - 1) → y ≠ .inr (2 * n) → (p.addCap l r ((), true)).Joins
        (PartialCode.capShift (2 * n - 1) x) (PartialCode.capShift (2 * n - 1) y) := by
    intro x y h h₁ h₂ h₃ h₄
    rw [← hlen]
    refine PartialCode.joins_addCap_of_kept l r ((), true) h ?_ ?_ ?_ ?_ <;> rw [hlen]
    exacts [h₁, by rwa [show 2 * n - 1 + 1 = 2 * n by omega], h₃,
      by rwa [show 2 * n - 1 + 1 = 2 * n by omega]]
  have bridge : ∀ {x}, p.Joins x (.inr (2 * n - 1)) → x ≠ .inr (2 * n - 1) → x ≠ .inr (2 * n) →
      (p.addCap l r ((), true)).Joins (PartialCode.capShift (2 * n - 1) x) (.inr (2 * n - 1)) := by
    intro x h h₁ h₂
    have h' := hp.pairs 0 (Nat.succ_pos a)
    simp only [Nat.mul_zero, Nat.add_zero] at h'
    have := PartialCode.joins_addCap_of_bridge l r ((), true) (y := .inr (2 * n + 1))
      (hlen.symm ▸ h) (by rw [hlen, show 2 * n - 1 + 1 = 2 * n by omega]; exact h')
      (hlen.symm ▸ h₁) (by rwa [hlen, show 2 * n - 1 + 1 = 2 * n by omega])
      (by rw [hlen]; simp; omega) (by rw [hlen]; simp; omega)
    rw [hlen] at this
    simpa [PartialCode.capShift, show ¬ 2 * n + 1 < 2 * n - 1 by omega,
      show 2 * n + 1 - 2 = 2 * n - 1 by omega] using this
  have toS : ∀ {x} (q : Fin n), p.Joins x (.inr (2 * n - 1 - q.1)) → x ≠ .inr (2 * n - 1) →
      x ≠ .inr (2 * n) → PartialCode.capShift (2 * n - 1) x = x →
      (p.addCap l r ((), true)).Joins x (.inr (2 * n - 1 - q.1)) := by
    intro x q h h₁ h₂ hx
    rcases Nat.eq_zero_or_pos q.1 with h0 | h0
    · simp only [h0, Nat.sub_zero] at h ⊢
      simpa [hx] using bridge h h₁ h₂
    · have := q.isLt
      have := kept h h₁ h₂ (by simp; omega) (by simp; omega)
      rw [hx] at this
      simpa [PartialCode.capShift, show 2 * n - 1 - q.1 < 2 * n - 1 by omega] using this
  refine ⟨⟨?_, fun c c' q h h' t t' hq => ?_, fun c q hi h t hq => ?_, fun c q hi h t hq => ?_,
    fun q hi hq => ?_, fun c c' q hi => absurd hi (not_le.2 q.isLt), fun b hb => ?_⟩, ?_⟩
  · exact (PartialCode.signs_addCap _ _ _ p).trans hp.signs
  · exact kept (hp.mid c c' q h h' t t' hq) (by simp [slot]) (by simp [slot]) (by simp [slot])
      (by simp [slot])
  · exact toS q (hp.last c q hi h t hq) (by simp [slot]) (by simp [slot]) rfl
  · have := q.isLt
    have := kept (hp.first c q hi h t hq) (by simp; omega) (by simp; omega) (by simp [slot])
      (by simp [slot])
    simpa [PartialCode.capShift, slot, show q.1 < 2 * n - 1 by omega] using this
  · have := q.isLt
    exact toS q (hp.free q hi hq) (by simp; omega) (by simp; omega)
      (by simp [PartialCode.capShift, show q.1 < 2 * n - 1 by omega])
  · have := kept (hp.pairs (b + 1) (by omega)) (by simp; omega) (by simp)
      (by simp; omega) (by simp; omega)
    simp only [PartialCode.capShift, Sum.map_inr] at this
    rwa [if_neg (by omega), if_neg (by omega),
      show 2 * n + 2 * (b + 1) - 2 = 2 * n + 2 * b by omega,
      show 2 * n + 2 * (b + 1) + 1 - 2 = 2 * n + 2 * b + 1 by omega] at this
  · by_cases hq : Quiet w 0 k ⟨0, hn⟩
    · refine PartialCode.numFree_addCap_of_joins_ne l r ((), true) (y := .inr 0) ?_ ?_ ?_
      · have := (hp.free ⟨0, hn⟩ hn hq).symm
        simp only [Nat.sub_zero] at this
        rw [hlen]
        exact this
      · simp [hlen]; omega
      · simp
    · obtain ⟨c, hc, ht, hc'⟩ := exists_last w hq
      refine PartialCode.numFree_addCap_of_joins_ne l r ((), true)
        (y := slot w (slotOf w c true ⟨0, hn⟩)) ?_ ?_ ?_
      · have := (hp.last c ⟨0, hn⟩ hn hc ht hc').symm
        simp only [Nat.sub_zero] at this
        rw [hlen]
        exact this
      · simp [slot]
      · simp [slot]

theorem codeFits_cup (i : ℕ) {p : PartialCode [] (cupSlice m i).src} (hp : CodeFits w 0 m i p) :
    CodeFits w 0 m (i + 1) (PartialCode.addSlice (cupSlice m i) p) ∧
      (PartialCode.addSlice (cupSlice m i) p).numFree = p.numFree := by
  set l := List.replicate i (((), false) : TangleEnd Unit)
  set r := List.replicate i (((), true) : TangleEnd Unit) ++ bottomEnds m
  have hl : l.length = i := List.length_replicate
  change CodeFits w 0 m (i + 1) (p.addCup l r ((), false)) ∧
    (p.addCup l r ((), false)).numFree = _
  refine ⟨⟨(PartialCode.signs_addCup _ _ _ p).1.trans hp.signs,
    fun c c' q _ h => absurd h (Nat.not_lt_zero _), fun c q _ h => absurd h (Nat.not_lt_zero _),
    fun c q _ h => absurd h (Nat.not_lt_zero _), fun q hi hq => ?_,
    fun c c' q _ h => absurd h (Nat.not_lt_zero _), fun b hb => ?_⟩,
    (PartialCode.signs_addCup _ _ _ p).2⟩
  · rcases Nat.lt_or_ge q.1 i with hlt | hge
    · have := PartialCode.joins_addCup l r ((), false) (hp.free q hlt hq)
      simp only [PartialCode.cupShift, hl, Sum.map_inr] at this
      rwa [if_pos hlt, if_neg (by omega),
        show 2 * i - 1 - q.1 + 2 = 2 * (i + 1) - 1 - q.1 by omega] at this
    · have := PartialCode.joins_addCup_new l r ((), false) p
      rw [hl] at this
      rw [show 2 * (i + 1) - 1 - q.1 = i + 1 by omega, show q.1 = i by omega]
      exact this
  · have := PartialCode.joins_addCup l r ((), false) (hp.pairs b hb)
    simp only [PartialCode.cupShift, hl, Sum.map_inr] at this
    rwa [if_neg (by omega), if_neg (by omega),
      show 2 * i + 2 * b + 2 = 2 * (i + 1) + 2 * b by omega,
      show 2 * i + 2 * b + 1 + 2 = 2 * (i + 1) + 2 * b + 1 by omega] at this

/-- No letter at all moves the position `q`. -/
def IsUntouched (q : Fin n) : Prop := ∀ c, ¬ w.Touches c q

theorem quiet_length_iff {q : Fin n} : Quiet w 0 w.length q ↔ IsUntouched w q :=
  ⟨fun h c => h c (Nat.zero_le _) c.isLt, fun h c _ _ => h c⟩

/-- Among the letters that move a position there is a first one. -/
theorem exists_first {q : Fin n} (h : ¬ IsUntouched w q) :
    ∃ c : Fin w.length, w.Touches c q ∧ Quiet w 0 c q := by
  simp only [IsUntouched, not_forall, not_not] at h
  obtain ⟨c, hc, hmin⟩ := exists_isFirst h
  exact ⟨c, hc, fun d _ hd => hmin d hd⟩

theorem codeFits_cap (i : ℕ) (hi : i < n) {p : PartialCode [] (capSlice i).src}
    (hp : CodeFits w w.length 0 (i + 1) p) :
    CodeFits w w.length 0 i (PartialCode.addSlice (capSlice i) p) ∧
      (IsUntouched w ⟨i, hi⟩ →
        (PartialCode.addSlice (capSlice i) p).numFree = p.numFree + 1) ∧
      (¬ IsUntouched w ⟨i, hi⟩ →
        (PartialCode.addSlice (capSlice i) p).numFree = p.numFree) := by
  set l := List.replicate i (((), false) : TangleEnd Unit)
  set r := List.replicate i (((), true) : TangleEnd Unit)
  have hl : l.length = i := List.length_replicate
  change CodeFits w w.length 0 i (p.addCap l r ((), false)) ∧
    (_ → (p.addCap l r ((), false)).numFree = _) ∧ (_ → (p.addCap l r ((), false)).numFree = _)
  have kept : ∀ {x y}, p.Joins x y → x ≠ .inr i → x ≠ .inr (i + 1) → y ≠ .inr i →
      y ≠ .inr (i + 1) → (p.addCap l r ((), false)).Joins
        (PartialCode.capShift i x) (PartialCode.capShift i y) := by
    intro x y h h₁ h₂ h₃ h₄
    rw [← hl]
    refine PartialCode.joins_addCap_of_kept l r ((), false) h ?_ ?_ ?_ ?_ <;> rw [hl] <;>
      assumption
  have hS : 2 * (i + 1) - 1 - i = i + 1 := by omega
  refine ⟨⟨(PartialCode.signs_addCap _ _ _ p).trans hp.signs,
    fun c c' q h h' t t' hq => ?_, fun c q hq h t hc => ?_, fun c q hq h t hc => ?_,
    fun q hq hc => ?_, fun c c' q hq h h' t t' hc hc' => ?_,
    fun b hb => absurd hb (Nat.not_lt_zero b)⟩, fun hu => ?_, fun hu => ?_⟩
  · exact kept (hp.mid c c' q h h' t t' hq) (by simp [slot]) (by simp [slot]) (by simp [slot])
      (by simp [slot])
  · have := kept (hp.last c q (by omega) h t hc) (by simp [slot]) (by simp [slot])
      (by simp; omega) (by simp; omega)
    simp only [PartialCode.capShift, slot, Sum.map_inr, Sum.map_inl, _root_.id] at this
    rwa [if_neg (by omega), show 2 * (i + 1) - 1 - q.1 - 2 = 2 * i - 1 - q.1 by omega] at this
  · have := kept (hp.first c q (by omega) h t hc) (by simp; omega) (by simp; omega)
      (by simp [slot]) (by simp [slot])
    simp only [PartialCode.capShift, slot, Sum.map_inr, Sum.map_inl, _root_.id] at this
    rwa [if_pos hq] at this
  · have := kept (hp.free q (by omega) hc) (by simp; omega) (by simp; omega)
      (by simp; omega) (by simp; omega)
    simp only [PartialCode.capShift, Sum.map_inr] at this
    rwa [if_pos hq, if_neg (by omega),
      show 2 * (i + 1) - 1 - q.1 - 2 = 2 * i - 1 - q.1 by omega] at this
  · rcases Nat.lt_or_ge i q.1 with hlt | hge
    · exact kept (hp.wrap c c' q hlt h h' t t' hc hc') (by simp [slot]) (by simp [slot])
        (by simp [slot]) (by simp [slot])
    · obtain rfl : i = q.1 := by omega
      have h₁ := (hp.first c' q (Nat.lt_succ_self _) h' t' hc').symm
      have h₂ := (hp.last c q (Nat.lt_succ_self _) h t hc).symm
      rw [hS] at h₂
      have := PartialCode.joins_addCap_of_bridge l r ((), false) (by rw [hl]; exact h₁)
        (by rw [hl]; exact h₂) (by simp [slot]) (by simp [slot]) (by simp [slot]) (by simp [slot])
      exact this.symm
  · have h := hp.free ⟨i, hi⟩ (Nat.lt_succ_self i) ((quiet_length_iff w).2 hu)
    simp only [hS] at h
    exact PartialCode.numFree_addCap_of_joins l r ((), false) (by rw [hl]; exact h)
  · obtain ⟨c, ht, hc⟩ := exists_first w hu
    have h := hp.first c ⟨i, hi⟩ (Nat.lt_succ_self i) c.isLt ht hc
    exact PartialCode.numFree_addCap_of_joins_ne l r ((), false) (by rw [hl]; exact h)
      (by simp [slot]) (by simp [slot])

section Trace

variable {w lev start cyc}

theorem label_current (j : ℕ) (q : Fin n) :
    (current start cyc j q).label cyc = cyc q := by
  unfold current
  split <;> rfl

/-- After the minima the pieces are numbered by the nodes. -/
structure CupFits {t : List (TangleEnd Unit)} (i : ℕ) (q : StrandTrace (bottomEnds m) t) :
    Prop where
  numPieces : q.numPieces = 2 * m + i
  bottom : ∀ x, (q.bottom x).1 = x.1
  topPos : ∀ (x : ℕ) (h : x < t.length), x < i → (q.top ⟨x, h⟩).1 = 2 * m + x
  topUp : ∀ (x : ℕ) (h : 2 * i - 1 - x < t.length), x < i → (q.top ⟨_, h⟩).1 = 2 * m + x
  topEnd : ∀ (x : ℕ) (h : 2 * i + x < t.length), (q.top ⟨_, h⟩).1 = x

theorem cupFits_initial : CupFits 0 (StrandTrace.initial (bottomEnds m)) :=
  ⟨length_bottomEnds m, fun _ => rfl, fun x _ h => absurd h (Nat.not_lt_zero x),
    fun x _ h => absurd h (Nat.not_lt_zero x), fun x _ => Nat.zero_add x⟩

theorem cupFits_cup (i : ℕ) {q : StrandTrace (bottomEnds m) (cupSlice m i).src}
    (hq : CupFits i q) : CupFits (i + 1) (StrandTrace.addSlice (cupSlice m i) q) := by
  set l := List.replicate i (((), false) : TangleEnd Unit)
  set r := List.replicate i (((), true) : TangleEnd Unit) ++ bottomEnds m
  have hl : l.length = i := List.length_replicate
  change CupFits (i + 1) (q.addCup l r ((), false))
  refine ⟨congrArg (· + 1) hq.numPieces, fun x => hq.bottom x, fun x h hx => ?_,
    fun x h hx => ?_, fun x h => ?_⟩
  all_goals show Fin.val (dite _ _ _) = _
  · rcases Nat.lt_or_ge x i with hlt | hge
    · refine (congrArg Fin.val (dif_pos (Or.inl (by simp only; omega)))).trans ?_
      simp only [Fin.val_castSucc, StrandTrace.beside, hl, if_pos hlt]
      exact hq.topPos x _ hlt
    · exact (congrArg Fin.val (dif_neg (by simp only; omega))).trans
        (hq.numPieces.trans (by omega))
  · rcases Nat.lt_or_ge x i with hlt | hge
    · refine (congrArg Fin.val (dif_pos (Or.inr (by simp only; omega)))).trans ?_
      simp only [Fin.val_castSucc, StrandTrace.beside, hl,
        if_neg (show ¬ 2 * (i + 1) - 1 - x < i by omega), List.length_nil, List.length_cons,
        show 2 * (i + 1) - 1 - x - (0 + 1 + 1) + 0 = 2 * i - 1 - x by omega]
      exact hq.topUp x _ hlt
    · exact (congrArg Fin.val (dif_neg (by simp only; omega))).trans
        (hq.numPieces.trans (by omega))
  · refine (congrArg Fin.val (dif_pos (Or.inr (by simp only; omega)))).trans ?_
    simp only [Fin.val_castSucc, StrandTrace.beside, hl,
      if_neg (show ¬ 2 * (i + 1) + x < i by omega), List.length_nil, List.length_cons,
      show 2 * (i + 1) + x - (0 + 1 + 1) + 0 = 2 * i + x by omega]
    exact hq.topEnd x _

theorem traceFits_of_cupFits {q : StrandTrace (bottomEnds m) (line n m)}
    (hq : CupFits n q) : TraceFits w start cyc 0 0 n q := by
  have hN := hq.numPieces
  refine ⟨fun x => match x with
      | .pos x => ⟨2 * m + x, by omega⟩
      | .left r => ⟨2 * r, by omega⟩
      | .right r => ⟨2 * r + 1, by omega⟩,
    fun x => if h : x.1 < 2 * m then ⟨x.1 / 2, by omega⟩
      else cyc ⟨x.1 - 2 * m, by omega⟩, fun x => ?_, fun x => ?_,
    fun r h => Fin.ext (hq.bottom _), fun r h => Fin.ext (hq.bottom _),
    fun x h hx => Fin.ext (hq.topPos _ h hx), fun x h hx => ?_,
    fun r h _ => Fin.ext ((hq.topEnd _ h).trans ?_),
    fun r h _ => Fin.ext ((hq.topEnd (2 * (r.1 - 0) + 1) h).trans ?_),
    fun r h => absurd h (Nat.not_lt_zero _), fun x h => absurd h (not_le.2 x.isLt)⟩
  · by_cases h : x.1 < 2 * m
    · rcases Nat.even_or_odd' x.1 with ⟨b, hb | hb⟩
      · exact ⟨.left ⟨b, by omega⟩, Fin.ext hb.symm⟩
      · exact ⟨.right ⟨b, by omega⟩, Fin.ext hb.symm⟩
    · exact ⟨.pos ⟨x.1 - 2 * m, by omega⟩, Fin.ext (by simp; omega)⟩
  · cases x with
    | pos x => simp [Node.label]
    | left r => simp [Node.label, show 2 * r.1 < 2 * m by omega]
    | right r =>
      simp [Node.label, show 2 * r.1 + 1 < 2 * m by omega]
      exact Fin.ext (by simp; omega)
  · refine Fin.ext ((hq.topUp _ h hx).trans ?_)
    rw [topOf_zero]
    simp [current]
  · simp
  · simp

theorem traceFits_letter (j : ℕ) (c : Fin w.length) (e : Fin (n - 1)) (b : Bool)
    (hwc : w.get c = (e, b)) (a : ℕ) {s : List (TangleEnd Unit)}
    {q : StrandTrace s (letterSlice n (e, b) a).src}
    (hq : TraceFits w start cyc c j n q) :
    TraceFits w start cyc (c + 1) j n (StrandTrace.addSlice (letterSlice n (e, b) a) q) := by
  obtain ⟨φ, g, hsur, hlab, hbl, hbr, hC, hS, hL, hR, hcut, -⟩ := hq
  have he := e.isLt
  have hlen : (List.replicate n (((), false) : TangleEnd Unit) ++
      List.replicate (n - 2 - e) ((), true)).length = 2 * n - 2 - e := by
    simp
    omega
  have hsrc : (letterSlice n (e, b) a).src.length = 2 * n + 2 * a := by
    simp [src_letterSlice, line]
    omega
  have htgt : (letterSlice n (e, b) a).tgt.length = 2 * n + 2 * a := by
    simp [tgt_letterSlice, line]
    omega
  have htop : ∀ (y : ℕ) (h : y < (letterSlice n (e, b) a).tgt.length),
      ∃ h', (StrandTrace.addSlice (letterSlice n (e, b) a) q).top ⟨y, h⟩ =
        q.top ⟨if y = 2 * n - 2 - e then y + 1
          else if y = 2 * n - 2 - e + 1 then y - 1 else y, h'⟩ := by
    intro y h
    refine ⟨by split_ifs <;> omega, (StrandTrace.top_addCrossing _ _ _ _ q y h).trans ?_⟩
    exact congrArg q.top (Fin.ext (by simp only [letterSlice, hlen]))
  refine ⟨φ, g, hsur, hlab, hbl, hbr, fun x h hx => ?_, fun x h hx => ?_, fun r h hr => ?_,
    fun r h hr => ?_, hcut, fun x h => absurd h (not_le.2 x.isLt)⟩
  all_goals refine (htop _ _).choose_spec.trans ?_
  · refine (congrArg q.top (Fin.ext ?_)).trans (hC x (by omega) hx)
    simp only
    rw [if_neg (by omega), if_neg (by omega)]
  · rw [topOf_succ, hwc]
    rcases Classical.em (x = left e ∨ x = right e) with (rfl | rfl) | hne
    · rw [Equiv.swap_apply_left]
      refine (congrArg q.top (Fin.ext ?_)).trans (hS (right e) (by omega) (right e).isLt)
      have hl : (left e).1 = e.1 := rfl
      have hr : (right e).1 = e.1 + 1 := rfl
      simp only
      rw [if_neg (by omega), if_pos (by omega)]
      omega
    · rw [Equiv.swap_apply_right]
      refine (congrArg q.top (Fin.ext ?_)).trans (hS (left e) (by omega) (left e).isLt)
      have hl : (left e).1 = e.1 := rfl
      have hr : (right e).1 = e.1 + 1 := rfl
      simp only
      rw [if_pos (by omega)]
      omega
    · rw [not_or] at hne
      rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2]
      refine (congrArg q.top (Fin.ext ?_)).trans (hS x (by omega) hx)
      simp only [left, right, Fin.ext_iff] at hne
      simp only
      rw [if_neg (by omega), if_neg (by omega)]
  · refine (congrArg q.top (Fin.ext ?_)).trans (hL r (by omega) hr)
    simp only
    rw [if_neg (by omega), if_neg (by omega)]
  · refine (congrArg q.top (Fin.ext ?_)).trans (hR r (by omega) hr)
    simp only
    rw [if_neg (by omega), if_neg (by omega)]

theorem current_succ {j : Fin m} {x : Fin n} (hx : x ≠ start j) :
    current start cyc (j + 1) x = current start cyc j x := by
  unfold current
  refine if_congr ⟨fun ⟨h, h'⟩ => ⟨?_, h'⟩, fun ⟨h, h'⟩ => ⟨by omega, h'⟩⟩ rfl rfl
  rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
  · exact h
  · exact absurd (h'.symm.trans (congrArg start (Fin.ext h))) hx

theorem traceFits_cut (hs : ∀ r, cyc (start r) = r) (j : Fin m) (k : ℕ) (hn : 0 < n)
    (hj : start j = topOf w k ⟨0, hn⟩) {s : List (TangleEnd Unit)}
    {q : StrandTrace s (cutSlice n (m - (j + 1))).src}
    (hq : TraceFits w start cyc k j n q) :
    TraceFits w start cyc k (j + 1) n (StrandTrace.addSlice (cutSlice n (m - (j + 1))) q) := by
  obtain ⟨φ, g, hsur, hlab, hbl, hbr, hC, hS, hL, hR, hcut, -⟩ := hq
  set l := List.replicate n (((), false) : TangleEnd Unit) ++ List.replicate (n - 1) ((), true)
  set r := (((), true) : TangleEnd Unit) :: bottomEnds (m - (j + 1))
  have hlen : l.length = 2 * n - 1 := by
    simp [l]
    omega
  have hjm := j.isLt
  have hcur : current start cyc j (start j) = Node.pos (start j) := by
    simp [current, hs]
  have h0 : q.top (StrandTrace.middle l [((), true), ((), false)] r ⟨0, by simp⟩) =
      φ (.pos (start j)) := by
    rw [← hcur, hj]
    refine Eq.trans (congrArg q.top (Fin.ext ?_)) (hS ⟨0, hn⟩ ?_ hn)
    · simp [StrandTrace.middle, hlen]
    · simp [cutSlice, Slice.src, Generator.src]; omega
  have h1 : q.top (StrandTrace.middle l [((), true), ((), false)] r ⟨1, by simp⟩) =
      φ (.left j) := by
    refine Eq.trans (congrArg q.top (Fin.ext ?_)) (hL j ?_ le_rfl)
    · simp [StrandTrace.middle, hlen]; omega
    · simp [cutSlice, Slice.src, Generator.src]; omega
  obtain ⟨ψ, g', hψ, hg', hψe, hψb, hψt⟩ := StrandTrace.exists_addCap_map l r ((), true) q g (by
    refine (congrArg g h0).trans ((hlab _).trans (Eq.symm ((congrArg g h1).trans ?_)))
    rw [hlab]
    exact (hs j).symm)
  have hψj : ψ (φ (.left j)) = ψ (φ (.pos (start j))) := by
    rw [← h0, ← h1]
    exact hψe.symm
  refine ⟨ψ ∘ φ, g', hψ.comp hsur, fun x => (hg' _).trans (hlab x),
    fun r h => (hψb _).trans (congrArg ψ (hbl r h)),
    fun r h => (hψb _).trans (congrArg ψ (hbr r h)),
    fun x h hx => (hψt _).trans ?_, fun x h hx => (hψt _).trans ?_,
    fun r h hr => (hψt _).trans ?_, fun r h hr => (hψt _).trans ?_,
    fun r hr => ?_, fun x h => absurd h (not_le.2 x.isLt)⟩
  · refine congrArg ψ ((congrArg q.top (Fin.ext ?_)).trans (hC x ?_ hx))
    · simp [StrandTrace.beside, hlen, show x.1 < 2 * n - 1 by omega]
    · simp [cutSlice, Slice.src, Generator.src]; omega
  · by_cases hx0 : x.1 = 0
    · obtain rfl : x = ⟨0, hn⟩ := Fin.ext hx0
      rw [← hj, show current start cyc (j + 1) (start j) = Node.right j by simp [current, hs]]
      refine congrArg ψ ((congrArg q.top (Fin.ext ?_)).trans (hR j ?_ le_rfl))
      · simp [StrandTrace.beside, hlen]; omega
      · simp [cutSlice, Slice.src, Generator.src]; omega
    · have hne : topOf w k x ≠ start j := fun e => hx0 (congrArg Fin.val
        ((Equiv.injective (toPerm (ofWord (w.take k)))) (e.trans hj)))
      rw [current_succ hne]
      refine congrArg ψ ((congrArg q.top (Fin.ext ?_)).trans (hS x ?_ hx))
      · simp [StrandTrace.beside, hlen, show 2 * n - 1 - x.1 < 2 * n - 1 by omega]
      · simp [cutSlice, Slice.src, Generator.src]; omega
  · refine congrArg ψ ((congrArg q.top (Fin.ext ?_)).trans (hL r ?_ (by omega)))
    · simp [StrandTrace.beside, hlen,
        show ¬ 2 * n + 2 * (r.1 - (j + 1)) < 2 * n - 1 by omega]
      omega
    · simp [cutSlice, Slice.src, Generator.src]; omega
  · refine congrArg ψ ((congrArg q.top (Fin.ext ?_)).trans (hR r ?_ (by omega)))
    · simp [StrandTrace.beside, hlen,
        show ¬ 2 * n + 2 * (r.1 - (j + 1)) + 1 < 2 * n - 1 by omega]
      omega
    · simp [cutSlice, Slice.src, Generator.src]; omega
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h | h
    · exact congrArg ψ (hcut r h)
    · rw [show r = j from Fin.ext h]
      exact hψj

theorem traceFits_cap (i : ℕ) (hi : i < n)
    (hcyc : cyc (topOf w w.length ⟨i, hi⟩) = cyc ⟨i, hi⟩) {s : List (TangleEnd Unit)}
    {q : StrandTrace s (capSlice i).src}
    (hq : TraceFits w start cyc w.length m (i + 1) q) :
    TraceFits w start cyc w.length m i (StrandTrace.addSlice (capSlice i) q) := by
  obtain ⟨φ, g, hsur, hlab, hbl, hbr, hC, hS, -, -, hcut, hclosed⟩ := hq
  set l := List.replicate i (((), false) : TangleEnd Unit)
  set r := List.replicate i (((), true) : TangleEnd Unit)
  have hlen : l.length = i := List.length_replicate
  have h0 : q.top (StrandTrace.middle l [((), false), ((), true)] r ⟨0, by simp⟩) =
      φ (.pos ⟨i, hi⟩) := by
    refine Eq.trans (congrArg q.top (Fin.ext ?_)) (hC ⟨i, hi⟩ ?_ (Nat.lt_succ_self i))
    · simp [StrandTrace.middle, hlen]
    · simp [capSlice, Slice.src, Generator.src]
  have h1 : q.top (StrandTrace.middle l [((), false), ((), true)] r ⟨1, by simp⟩) =
      φ (current start cyc m (topOf w w.length ⟨i, hi⟩)) := by
    refine Eq.trans (congrArg q.top (Fin.ext ?_)) (hS ⟨i, hi⟩ ?_ (Nat.lt_succ_self i))
    · simp [StrandTrace.middle, hlen]; omega
    · simp [capSlice, Slice.src, Generator.src]; omega
  obtain ⟨ψ, g', hψ, hg', hψe, hψb, hψt⟩ := StrandTrace.exists_addCap_map l r ((), false) q g (by
    refine (congrArg g h0).trans ((hlab _).trans (Eq.symm ((congrArg g h1).trans ?_)))
    rw [hlab, label_current, hcyc]
    rfl)
  refine ⟨ψ ∘ φ, g', hψ.comp hsur, fun x => (hg' _).trans (hlab x),
    fun r h => (hψb _).trans (congrArg ψ (hbl r h)),
    fun r h => (hψb _).trans (congrArg ψ (hbr r h)),
    fun x h hx => (hψt _).trans ?_, fun x h hx => (hψt _).trans ?_,
    fun r h hr => absurd hr (not_le.2 r.isLt), fun r h hr => absurd hr (not_le.2 r.isLt),
    fun r hr => congrArg ψ (hcut r hr), fun x hx => ?_⟩
  · refine congrArg ψ ((congrArg q.top (Fin.ext ?_)).trans (hC x ?_ (by omega)))
    · simp [StrandTrace.beside, hlen, hx]
    · simp [capSlice, Slice.src, Generator.src]; omega
  · refine congrArg ψ ((congrArg q.top (Fin.ext ?_)).trans (hS x ?_ (by omega)))
    · simp [StrandTrace.beside, hlen, show ¬ 2 * i - 1 - x.1 < i by omega]; omega
    · simp [capSlice, Slice.src, Generator.src]; omega
  · rcases Nat.lt_or_ge i x.1 with h | h
    · exact congrArg ψ (hclosed x h)
    · obtain rfl : x = ⟨i, hi⟩ := Fin.ext (by simp; omega)
      exact (congrArg ψ h0).symm.trans (hψe.trans (congrArg ψ h1))

variable (w lev start cyc)

/-- The state after `i` minima. -/
def AfterCups (i : ℕ) (u : List (TangleEnd Unit)) (p : PartialCode [] u)
    (q : StrandTrace (bottomEnds m) u) : Prop :=
  CodeFits w 0 m i p ∧ p.numFree = 0 ∧ CupFits i q

/-- The state after `k` letters and `j` cuts. -/
def AfterLetters (k j : ℕ) (u : List (TangleEnd Unit)) (p : PartialCode [] u)
    (q : StrandTrace (bottomEnds m) u) : Prop :=
  CodeFits w k (m - j) n p ∧ p.numFree = 0 ∧ TraceFits w start cyc k j n q

open Classical in
/-- The number of positions from `i` on that no letter moves. -/
noncomputable def numClosedFree (i : ℕ) : ℕ :=
  (Finset.univ.filter fun q : Fin n => i ≤ q.1 ∧ IsUntouched w q).card

/-- The state when the positions from `i` on are closed. -/
def AfterCaps (i : ℕ) (u : List (TangleEnd Unit)) (p : PartialCode [] u)
    (q : StrandTrace (bottomEnds m) u) : Prop :=
  CodeFits w w.length 0 i p ∧ p.numFree = numClosedFree w i ∧
    TraceFits w start cyc w.length m i q

/-- The code below the bottom line: the small arcs alone. -/
def arcsCode (m : ℕ) : PartialCode [] (bottomEnds m) :=
  (PartialCode.initial []).addWord _ (exists_arcFits m).fst

theorem reaches_cups : ∀ i, Reaches (line i m) (arcsCode m) (AfterCups (m := m) w i)
  | 0 => by
    have h := (exists_arcFits m).snd
    exact ⟨[], rfl, ⟨h.signs.trans (by simp), fun c c' q _ h => absurd h (Nat.not_lt_zero _),
      fun c q h => absurd h (Nat.not_lt_zero _), fun c q h => absurd h (Nat.not_lt_zero _),
      fun q h => absurd h (Nat.not_lt_zero _), fun c c' q _ h => absurd h (Nat.not_lt_zero _),
      fun b hb => by
        simp only [Nat.mul_zero, Nat.zero_add]
        exact h.pairs b hb⟩,
      h.numFree, cupFits_initial⟩
  | i + 1 => (reaches_cups i).extend (cupSlice m i) (src_cupSlice i) (tgt_cupSlice i)
    fun _ _ ⟨hc, hf, hq⟩ => ⟨(codeFits_cup w i hc).1, (codeFits_cup w i hc).2.trans hf,
      cupFits_cup i hq⟩

/-- The number of cuts below the level `k`. -/
def numCuts (k : ℕ) : ℕ := (Finset.univ.filter fun r => lev r < k).card

variable {lev}

theorem numCuts_eq (hlev : StrictMono lev) (r : Fin m) : numCuts lev (lev r) = r := by
  rw [numCuts, show (Finset.univ.filter fun r' => lev r' < lev r) = Finset.Iio r by
    ext; simp [hlev.lt_iff_lt], Fin.card_Iio]

theorem numCuts_succ_eq (hlev : StrictMono lev) (r : Fin m) :
    numCuts lev (lev r + 1) = r + 1 := by
  rw [numCuts, show (Finset.univ.filter fun r' => lev r' < lev r + 1) = Finset.Iic r by
    ext; simp [hlev.le_iff_le], Fin.card_Iic]

theorem numCuts_succ_eq_of_ne {k : ℕ} (h : ∀ r, lev r ≠ k) :
    numCuts lev (k + 1) = numCuts lev k :=
  congrArg Finset.card (Finset.filter_congr fun r _ => by
    have := h r
    omega)

variable (hlev : StrictMono lev) (hstart : ∀ r, ∃ h : 0 < n, topOf w (lev r) ⟨0, h⟩ = start r)
  (hs : ∀ r, cyc (start r) = r)
include hlev hstart hs

theorem reaches_letters : ∀ k, k ≤ w.length →
    Reaches (line n (m - numCuts lev (k + 1))) (arcsCode m)
      (AfterLetters w start cyc k (numCuts lev (k + 1))) := by
  have cut : ∀ k, Reaches (line n (m - numCuts lev k)) (arcsCode m)
      (AfterLetters w start cyc k (numCuts lev k)) →
      Reaches (line n (m - numCuts lev (k + 1))) (arcsCode m)
        (AfterLetters w start cyc k (numCuts lev (k + 1))) := by
    intro k hk
    by_cases h : ∃ r, lev r = k
    · obtain ⟨r, rfl⟩ := h
      obtain ⟨hn, hr⟩ := hstart r
      have := r.isLt
      rw [numCuts_succ_eq hlev]
      rw [numCuts_eq hlev, show m - r.1 = m - (r + 1) + 1 by omega] at hk
      refine hk.extend (cutSlice n (m - (r + 1))) (src_cutSlice hn _) (tgt_cutSlice hn _)
        fun p q ⟨hc, hf, hq⟩ => ?_
      have hc' : CodeFits w (lev r) (m - (r + 1) + 1) n p :=
        show m - r.1 = m - (r + 1) + 1 by omega ▸ hc
      exact ⟨(codeFits_cut w _ _ hn hc').1, (codeFits_cut w _ _ hn hc').2.trans hf,
        traceFits_cut hs r _ hn hr.symm hq⟩
    · rwa [numCuts_succ_eq_of_ne fun r e => h ⟨r, e⟩]
  intro k
  induction k with
  | zero =>
    intro _
    refine cut 0 ?_
    have h0 : numCuts lev 0 = 0 := by simp [numCuts]
    rw [h0]
    obtain ⟨v, hv, hc, hf, hq⟩ := reaches_cups (m := m) w n
    refine ⟨v, hv, ⟨hc, hf, ?_⟩⟩
    exact traceFits_of_cupFits hq
  | succ k ih =>
    intro hk
    refine cut (k + 1) ?_
    refine (ih (by omega)).extend (letterSlice n (w.get ⟨k, hk⟩) (m - numCuts lev (k + 1)))
      (src_letterSlice _ _) (tgt_letterSlice _ _) fun p q ⟨hc, hf, hq⟩ => ?_
    exact ⟨(codeFits_letter w ⟨k, hk⟩ _ _ rfl _ hc).1,
      (codeFits_letter w ⟨k, hk⟩ _ _ rfl _ hc).2.trans hf,
      traceFits_letter _ ⟨k, hk⟩ _ _ rfl _ hq⟩

variable (hle : ∀ r, lev r ≤ w.length)
  (hcyc : ∀ p q, cyc p = cyc q ↔ (toPerm (ofWord w)).SameCycle p q)
include hle hcyc

theorem reaches_caps : ∀ i, i ≤ n →
    Reaches (line (n - i) 0) (arcsCode m) (AfterCaps w start cyc (n - i))
  | 0, _ => by
    have hm : numCuts lev (w.length + 1) = m := by
      rw [numCuts, Finset.filter_true_of_mem fun r _ => Nat.lt_succ_of_le (hle r)]
      simp
    have h := reaches_letters w start cyc hlev hstart hs w.length le_rfl
    rw [hm, Nat.sub_self] at h
    obtain ⟨v, hv, hc, hf, hq⟩ := h
    refine ⟨v, hv, by rwa [Nat.sub_self] at hc, hf.trans ?_, hq⟩
    classical
    simp only [numClosedFree, Nat.sub_zero]
    rw [Finset.filter_false_of_mem fun q _ h => absurd h.1 (not_le.2 q.isLt)]
    rfl
  | i + 1, hi => by
    have h := reaches_caps i (by omega)
    rw [show n - i = n - (i + 1) + 1 by omega] at h
    refine h.extend (capSlice (n - (i + 1))) (src_capSlice _) (tgt_capSlice _)
      fun p q ⟨hc, hf, hq⟩ => ?_
    have hlt : n - (i + 1) < n := by omega
    refine ⟨(codeFits_cap w _ hlt hc).1, ?_, traceFits_cap _ hlt ?_ hq⟩
    · classical
      unfold numClosedFree at hf ⊢
      by_cases hu : IsUntouched w ⟨_, hlt⟩
      · rw [(codeFits_cap w _ hlt hc).2.1 hu, hf, ← Finset.card_insert_of_notMem
          (a := ⟨n - (i + 1), hlt⟩) (by simp)]
        congr 1
        ext x
        simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨h, h'⟩)
          exacts [⟨le_rfl, hu⟩, ⟨by omega, h'⟩]
        · rintro ⟨h, h'⟩
          by_cases hx : x.1 = n - (i + 1)
          exacts [Or.inl (Fin.ext hx), Or.inr ⟨by omega, h'⟩]
      · rw [(codeFits_cap w _ hlt hc).2.2 hu, hf]
        congr 1
        refine Finset.filter_congr fun x _ => ⟨fun ⟨h, h'⟩ => ⟨by omega, h'⟩, fun ⟨h, h'⟩ => ?_⟩
        refine ⟨?_, h'⟩
        by_contra hx
        exact hu ((Fin.ext (show x.1 = n - (i + 1) by omega) : x = ⟨_, hlt⟩) ▸ h')
    · rw [topOf_length]
      exact (hcyc _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))

end Trace

end Cut

open Cut in
/-- The closure of a braid word is the plain closure of a bottom tangle: choose for each cycle
of its permutation a level at which the outermost strand lies on that cycle. -/
theorem exists_bottomTangle_isIso (w : BraidWord n) (lev : Fin m → ℕ) (hlev : StrictMono lev)
    (hle : ∀ r, lev r ≤ w.length) (start : Fin m → Fin n)
    (hstart : ∀ r, ∃ h : 0 < n, topOf w (lev r) ⟨0, h⟩ = start r) (cyc : Fin n → Fin m)
    (hcyc : ∀ p q, cyc p = cyc q ↔ (toPerm (ofWord w)).SameCycle p q)
    (hs : ∀ r, cyc (start r) = r) :
    ∃ T : BottomTangleDiagram m, (T.framedClosure 0).linkDiagram.IsIso w.closureDiagram := by
  have h := reaches_caps w start cyc hlev hstart hs hle hcyc n le_rfl
  rw [Nat.sub_self] at h
  obtain ⟨v, hv, hc, hf, ⟨φ, g, hsur, hlab, hbl, hbr, -, -, -, -, hcut, hclosed⟩⟩ := h
  have hv' : IsPath (bottomEnds m) v [] := hv
  have hclosed' : ∀ x : Fin n, φ (.pos x) =
      φ (current start cyc m (toPerm (ofWord w) x)) := fun x => by
    rw [hclosed x (Nat.zero_le _), topOf_length]
  have hstep : ∀ (i : ℕ) (x : Fin n), 0 < i →
      (toPerm (ofWord w) ^ i) x = start (cyc x) → φ (.pos x) = φ (.right (cyc x)) := by
    intro i
    induction i with
    | zero => exact fun x h => absurd h (Nat.lt_irrefl 0)
    | succ i ih =>
      intro x _ hx
      rw [pow_succ, Equiv.Perm.mul_apply] at hx
      have he : cyc (toPerm (ofWord w) x) = cyc x :=
        (hcyc _ _).2 (Equiv.Perm.sameCycle_apply_left.2 (.refl _ _))
      rw [hclosed' x]
      by_cases hst : start (cyc (toPerm (ofWord w) x)) = toPerm (ofWord w) x
      · rw [current, if_pos ⟨(cyc _).isLt, hst⟩, he]
      · rw [current, if_neg fun h => hst h.2, ← he]
        refine ih _ (Nat.pos_of_ne_zero fun hi => ?_) (by rw [he]; exact hx)
        subst hi
        exact hst (by rw [he]; exact hx.symm)
  have hright : ∀ x : Fin n, φ (.pos x) = φ (.right (cyc x)) := fun x => by
    obtain ⟨i, hi, -, hix⟩ := ((hcyc x (start (cyc x))).1 (hs _).symm).exists_pow_eq''
    exact hstep i x hi hix
  refine ⟨⟨⟨v, hv'⟩, ?_, fun r => ?_⟩, ?_⟩
  · refine ⟨fun r r' hrr => ?_, fun z => ?_⟩
    · exact (hlab (.right r)).symm.trans
        ((congrArg g ((hbr r _).symm.trans (hrr.trans (hbr r' _)))).trans (hlab (.right r')))
    · obtain ⟨x, rfl⟩ := hsur z
      refine ⟨x.label cyc, (hbr _ _).trans ?_⟩
      cases x with
      | pos x => exact (hright x).symm
      | left r => exact ((hcut r r.isLt).trans ((hright _).trans (congrArg (fun r => φ (Node.right r)) (hs r)))).symm
      | right r => rfl
  · exact (hbl r _).trans ((hcut r r.isLt).trans ((hright _).trans
      ((congrArg (fun r => φ (Node.right r)) (hs r)).trans (hbr r _).symm)))
  · have key : ∀ (ws : List (Slice Unit (NoCoupon Unit))) (h : IsPath [] ws []),
        ws = (List.range m).map arcSlice ++ v →
          (PartialCode.initial []).addWord ws h = (arcsCode m).addWord v hv' := by
      rintro ws h rfl
      exact PartialCode.addWord_append _ v (exists_arcFits m).fst hv' _
    have E := congrArg (· ++ v) (slices_framedArcs m)
    refine linkDiagram_isIso_of_joins _ _ ((congrArg PartialCode.signs (key _ _ E)).trans ?_)
      ((congrArg PartialCode.numFree (key _ _ E)).trans ?_)
      fun x => (congrArg (fun P => PartialCode.Joins P _ _) (key _ _ E)).mpr ?_
    · refine hc.signs.trans ?_
      rw [List.take_length]
      exact List.ext_getElem (by simp [closureDiagram]) fun _ _ _ => by simp [closureDiagram]
    · refine hf.trans ?_
      simp only [numClosedFree, closureDiagram, IsUntouched, Nat.zero_le, true_and]
    · have hout : ∀ (c : Fin w.length) (q : Fin n), w.Touches c q →
          PartialCode.Joins ((arcsCode m).addWord v hv') (slot w (slotOf w c true q))
            (slot w (slotOf w (w.nextCrossing q c) false q)) := fun c q h => by
        have hn := w.touches_nextCrossing h
        rcases nextCrossing_spec h with ⟨hlt, hb⟩ | ⟨ha, hb⟩
        · exact hc.mid c _ q hlt (Fin.isLt _) h hn fun d h₁ h₂ =>
            hb d (Fin.lt_def.2 h₁) (Fin.lt_def.2 h₂)
        · exact hc.wrap c _ q (Nat.zero_le _) c.isLt (Fin.isLt _) h hn
            (fun d h₁ _ => ha d (Fin.lt_def.2 h₁)) fun d _ h₂ => hb d (Fin.lt_def.2 h₂)
      suffices ∀ y : Fin w.length × Fin 4,
          PartialCode.Joins ((arcsCode m).addWord v hv') (slot w y) (slot w (w.closureEdge y)) from
        this x
      intro y
      have ht := w.touches_slotPos y
      cases ho : w.slotIsOut y
      · have he : w.slotIsOut (w.closureEdge y) = true := by rw [slotIsOut_closureEdge, ho]; rfl
        have := hout _ _ (w.touches_slotPos (w.closureEdge y))
        rw [← edge_slotOf_out (w.touches_slotPos (w.closureEdge y)), ← he, slotOf_slotPos] at this
        have hy : w.closureDiagram.edge (w.closureEdge y) = y := w.closureEdge_closureEdge y
        rw [hy] at this
        exact this.symm
      · have := hout _ _ ht
        rw [← edge_slotOf_out ht, ← ho, slotOf_slotPos] at this
        exact this

end Canon.BraidWord
