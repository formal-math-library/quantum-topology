import Canon.Other.Proofs.Lemmas.Braid.Traced.ClosureSlices
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureState
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlotVertex

/-!
# The value of the cut diagram

The crossings of the cut diagram are joined to the nested minima letter by letter, from the last
one to the first, each becoming a crossing of two downward strands, and the pairs that are left
are closed by nested maxima: the cut diagram has the sliced diagram of the closed word as a value.
-/

namespace Canon

open SlicedTangle CodeValue

namespace SlicedTangle

universe u

variable {κ : Type u}

open Generator in
/-- A crossing attached by its lower left end, then closed up with the strand to the right, puts
it on top of the two strands. -/
theorem wordIsotopic_crossingWord_graft (x y : TangleEnd κ) (o : Bool) :
    WordIsotopic [x, y] [y, x]
      ((crossingWord y x.flip !o).map (Slice.whisker · [x] [y]) ++
        [⟨[], cap x, [y, x, y.flip, y]⟩, ⟨[y, x], cap y.flip, []⟩])
      [⟨[], crossing x y o, []⟩] := by
  have e₁ := ((wordIsotopic_crossing_cap (Coupon := NoCoupon κ) x y o).symm.whisker []
    [x, y.flip, y]).cast (s' := [x, y, x.flip, x, y.flip, y]) (t' := [y, x, y.flip, y])
    (by simp) (by simp) |>.appendLeft (u := [x, y])
    (v := [⟨[x], cup y, [y]⟩, ⟨[x, y], cup x.flip, [y.flip, y]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
    (u := [y, x]) (v := [⟨[y, x], cap y.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have e₂ := ((wordIsotopic_comm (Coupon := NoCoupon κ) (s := [x, y]) (t := [y, x])
    (w := [⟨[], crossing x y o, []⟩]) (s' := []) (t' := [x.flip, x])
    (v := [⟨[], cup x.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).symm.whisker []
    [y.flip, y]).cast (s' := [x, y, y.flip, y]) (t' := [y, x, x.flip, x, y.flip, y])
    (by simp) (by simp) |>.appendLeft (u := [x, y]) (v := [⟨[x], cup y, [y]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
    (u := [y, x]) (v := [⟨[y], cap x, [x, y.flip, y]⟩, ⟨[y, x], cap y.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have e₃ := (wordIsotopic_cup_cap_left (Coupon := NoCoupon κ) x [y] [y.flip, y]).cast
    (s' := [y, x, y.flip, y]) (t' := [y, x, y.flip, y]) (by simp) (by simp) |>.appendLeft
    (u := [x, y]) (v := [⟨[x], cup y, [y]⟩, ⟨[], crossing x y o, [y.flip, y]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) |>.appendRight
    (u := [y, x]) (v := [⟨[y, x], cap y.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have e₄ := (wordIsotopic_comm (Coupon := NoCoupon κ) (s := [x, y]) (t := [y, x])
    (w := [⟨[], crossing x y o, []⟩]) (s' := [y.flip, y]) (t' := [])
    (v := [⟨[], cap y.flip, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]) []).cast
    (s' := [x, y, y.flip, y]) (t' := [y, x]) (by simp) (by simp) |>.appendLeft (u := [x, y])
    (v := [⟨[x], cup y, [y]⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  have e₅ := (wordIsotopic_cup_cap_right (Coupon := NoCoupon κ) y [x] []).cast (s' := [x, y])
    (t' := [x, y]) (by simp) (by simp) |>.appendRight (u := [y, x])
    (v := [⟨[], crossing x y o, []⟩])
    (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
  simp only [List.map_cons, List.map_nil, Slice.whisker, List.append_nil, List.nil_append,
    List.cons_append] at e₁ e₂ e₃ e₄ e₅
  simp only [crossingWord, cupsWord, List.map_cons, List.map_nil, Slice.whisker, List.nil_append,
    List.cons_append, TangleEnd.flip_flip]
  exact e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))

end SlicedTangle

namespace BraidWord

variable {n : ℕ} (w : BraidWord n)

/-- The letters before the `k`th that touch a position. -/
def touchingBefore (k : ℕ) (p : Fin n) : List (Fin w.length) :=
  ((List.finRange w.length).take k).filter fun c => w.Touches c p

theorem touchingBefore_succ (c : Fin w.length) (p : Fin n) :
    w.touchingBefore (c + 1) p =
      if w.Touches c p then w.touchingBefore c p ++ [c] else w.touchingBefore c p := by
  have h : (List.finRange w.length).take (c + 1) = (List.finRange w.length).take c ++ [c] := by
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  rw [touchingBefore, h, List.filter_append]
  split_ifs with hc <;> simp [touchingBefore, hc]

theorem touching_eq_split {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    ∃ l, w.touching p = w.touchingBefore c p ++ c :: l := by
  refine ⟨((List.finRange w.length).drop (c + 1)).filter fun d => w.Touches d p, ?_⟩
  have hd : (List.finRange w.length).drop c = c :: (List.finRange w.length).drop (c + 1) := by
    rw [List.drop_eq_getElem_cons (by simp)]
    simp
  conv_lhs => rw [touching, ← List.take_append_drop (c : ℕ) (List.finRange w.length), hd]
  simp [touchingBefore, h]

/-- The end that meets a position from below when the letters from the `k`th on are joined to the
nested minima. -/
def frontSlot (k : ℕ) (p : Fin n) : w.CutSlot :=
  w.cutEdge ((w.touchingBefore k p).getLast?.elim (.inr (p, true)) (.inl ∘ w.slotOn p true))

theorem cutEnd_frontSlot (k : ℕ) (p : Fin n) : w.cutEnd (w.frontSlot k p) = ((), false) := by
  rw [frontSlot, w.cutEnd_cutEdge]
  cases (w.touchingBefore k p).getLast? with
  | none => rfl
  | some d =>
    show TangleEnd.flip ((), w.slotIsOut (w.slotOn p true d)) = _
    rw [w.slotIsOut_slotOn]
    rfl

theorem frontSlot_zero (p : Fin n) : w.frontSlot 0 p = w.cutEdge (.inr (p, true)) := by
  simp [frontSlot, touchingBefore]

theorem frontSlot_length (p : Fin n) : w.frontSlot w.length p = .inr (p, false) := by
  have hb : w.touchingBefore w.length p = w.touching p := by
    rw [touchingBefore, List.take_of_length_le (by simp)]
    rfl
  rw [frontSlot, hb]
  cases h : (w.touching p).getLast? with
  | none => simp [cutEdge, List.getLast?_eq_none_iff.1 h]
  | some c =>
    simp [cutEdge, h, slotIsOut_slotOn,
      w.slotPos_slotOn (w.mem_touching.1 (List.mem_of_getLast? h))]

theorem frontSlot_succ_of_not_touches {c : Fin w.length} {p : Fin n} (h : ¬w.Touches c p) :
    w.frontSlot (c + 1) p = w.frontSlot c p := by
  rw [frontSlot, w.touchingBefore_succ, if_neg h, ← frontSlot]

theorem frontSlot_succ {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    w.frontSlot (c + 1) p = w.cutEdge (.inl (w.slotOn p true c)) := by
  simp [frontSlot, w.touchingBefore_succ, h]

theorem frontSlot_eq {c : Fin w.length} {p : Fin n} (h : w.Touches c p) :
    w.frontSlot c p = .inl (w.slotOn p false c) := by
  obtain ⟨l, hl⟩ := w.touching_eq_split h
  rw [frontSlot]
  cases hd : (w.touchingBefore c p).getLast? with
  | none =>
    have hh : (w.touching p).head? = some c := by simp [hl, List.getLast?_eq_none_iff.1 hd]
    simp [cutEdge, hh]
  | some d =>
    obtain ⟨A, hA⟩ := List.getLast?_eq_some_iff.1 hd
    have hn := w.nodup_touching p
    rw [hl, hA] at hn
    have ht : w.Touches d p := w.mem_touching.1 (by simp [hl, hA])
    have hnext : w.nextCrossing p d = c := by
      show (w.touching p).formPerm d = c
      have hlt : A.length + 1 < (w.touching p).length := by simp [hl, hA]
      have := List.formPerm_apply_lt_getElem _ (w.nodup_touching p) A.length hlt
      simpa [hl, hA] using this
    have hlast : (w.touching p).getLast? ≠ some d := by
      rw [hl, hA]
      intro he
      have hm : d ∈ c :: l := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil c l)] at he
        exact List.mem_of_getLast? he
      exact (List.nodup_append.1 hn).2.2 d (by simp) d hm rfl
    simp [cutEdge, slotIsOut_slotOn, w.slotPos_slotOn ht, hlast, closureEdge_eq, hnext]

/-- The slots of the vertex that the letters from the `k`th on and the nested minima give. -/
def frontSlots (k : ℕ) : List w.CutSlot :=
  (List.finRange n).map (w.frontSlot k) ++ (List.finRange n).reverse.map fun p => .inr (p, true)

theorem map_cutEnd_frontSlot (k : ℕ) (l : List (Fin n)) :
    (l.map (w.frontSlot k)).map w.cutEnd = List.replicate l.length ((), false) := by
  simp [Function.comp_def, cutEnd_frontSlot, List.map_const']

theorem map_cutEnd_inr (l : List (Fin n)) :
    (l.map fun p => (Sum.inr (p, true) : w.CutSlot)).map w.cutEnd =
      List.replicate l.length ((), true) := by
  simp [Function.comp_def, cutEnd, List.map_const']

theorem map_cutEnd_frontSlots (k : ℕ) :
    (w.frontSlots k).map w.cutEnd =
      List.replicate n ((), false) ++ List.replicate n ((), true) := by
  rw [frontSlots, List.map_append, map_cutEnd_frontSlot, map_cutEnd_inr]
  simp

/-- The crossings of the letters before the `k`th. -/
def crossingsBefore (k : ℕ) : State w.cutEnd :=
  renameState (e := w.cutEnd) (f := w.closureDiagram.slotEnd) Sum.inl (fun _ => rfl)
    ↑(((List.finRange w.length).take k).map fun c =>
      (⟦w.closureDiagram.crossingVertex c⟧ : Quotient (rotSetoid w.closureDiagram.slotEnd)))

theorem crossingsBefore_succ (c : Fin w.length) (s : Fin 4) :
    w.crossingsBefore (c + 1) =
      ((w.closureDiagram.slotVertex c s).rename (e := w.cutEnd) Sum.inl fun _ => rfl).cls ::ₘ
        w.crossingsBefore c := by
  have h : (List.finRange w.length).take (c + 1) = (List.finRange w.length).take c ++ [c] := by
    rw [List.take_succ_eq_append_getElem (by simp)]
    simp
  rw [crossingsBefore, h]
  refine (congrArg (renameState _ _)
    (Multiset.coe_eq_coe.2 ((List.perm_append_singleton c _).map _))).trans ?_
  refine (Multiset.map_cons (renameClass _ _) (⟦w.closureDiagram.crossingVertex c⟧ :
    Quotient (rotSetoid w.closureDiagram.slotEnd))
    (Multiset.ofList (((List.finRange w.length).take c).map fun d =>
      (⟦w.closureDiagram.crossingVertex d⟧ :
        Quotient (rotSetoid w.closureDiagram.slotEnd))))).trans
    (congrArg₂ (· ::ₘ ·) ?_ rfl)
  exact congrArg (renameClass (e := w.cutEnd) (f := w.closureDiagram.slotEnd) Sum.inl fun _ => rfl)
    (w.closureDiagram.cls_crossingVertex c s)

/-- The positions left and right of a generator and those apart from them. -/
theorem exists_positions (i : Fin (n - 1)) :
    ∃ P Q : List (Fin n), List.finRange n = P ++ BraidGroup.left i :: BraidGroup.right i :: Q ∧
      P.length = i ∧ Q.length = n - 2 - i ∧
      ∀ p ∈ P ++ Q, p ≠ BraidGroup.left i ∧ p ≠ BraidGroup.right i := by
  have hi := i.isLt
  have h : List.finRange n = (List.finRange n).take i ++
      BraidGroup.left i :: BraidGroup.right i :: (List.finRange n).drop (i + 1 + 1) := by
    conv_lhs => rw [← List.take_append_drop (i : ℕ) (List.finRange n)]
    rw [List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega)]
    simp [BraidGroup.left, BraidGroup.right]
  refine ⟨_, _, h, by simp; omega, by simp; omega, fun p hp => ?_⟩
  have hn := List.nodup_finRange n
  rw [h, List.perm_middle.nodup_iff, List.nodup_cons] at hn
  have hn' := hn.2
  rw [List.perm_middle.nodup_iff, List.nodup_cons] at hn'
  refine ⟨fun e => hn.1 ?_, fun e => hn'.1 (e ▸ hp)⟩
  simp only [List.mem_append, List.mem_cons] at hp ⊢
  rw [← e]
  tauto

/-- One letter joined to the nested minima and the letters after it. -/
theorem exists_contract_letter (c : Fin w.length) (V : Vertex w.cutEnd)
    (hV : V.slots = w.frontSlots (c + 1)) :
    ∃ V' : Vertex w.cutEnd, V'.slots = w.frontSlots c ∧
      PlainIsotopic [] (List.replicate n ((), false) ++ List.replicate n ((), true)) V'.word
        (V.word ++ [closureLetterSlice n (w.get c)]) ∧
      ∀ {v : Word}, Value w.cutEdges (V'.cls ::ₘ w.crossingsBefore c) v →
        Value w.cutEdges (V.cls ::ₘ w.crossingsBefore (c + 1)) v := by
  obtain ⟨P, Q, hfin, hP, hQ, hPQ⟩ := exists_positions (w.get c).1
  set l := BraidGroup.left (w.get c).1 with hl
  set r := BraidGroup.right (w.get c).1 with hr
  have tl : w.Touches c l := .inl rfl
  have tr : w.Touches c r := .inr rfl
  have same : ∀ p ∈ P ++ Q, w.frontSlot (c + 1) p = w.frontSlot c p := fun p hp =>
    w.frontSlot_succ_of_not_touches fun ht => ht.elim (hPQ p hp).1 (hPQ p hp).2
  have hlr : decide (l = BraidGroup.right (w.get c).1) = false := by simp [hl, left_ne_right]
  let s := slotAt (w.get c).2 true false
  let TL : w.CutSlot := .inl (w.slotOn l false c)
  let TR : w.CutSlot := .inl (w.slotOn r false c)
  let BL : w.CutSlot := .inl (w.slotOn l true c)
  let BR : w.CutSlot := .inl (w.slotOn r true c)
  let X : Vertex w.cutEnd :=
    (w.closureDiagram.slotVertex c s).rename (e := w.cutEnd) Sum.inl fun _ => rfl
  have corners : ∀ b : Bool, slotAt b true false + 3 = slotAt b false false ∧
      slotAt b true false + 2 = slotAt b false true ∧
      slotAt b true false + 1 = slotAt b true true ∧
      ((slotAt b true false : ℕ) % 2 == 0) = !b := by decide
  obtain ⟨k₁, k₂, k₃, hpar⟩ := corners (w.get c).2
  have hX : X.slots = [BL, TL, TR, BR] := by
    show [Sum.inl (c, s), Sum.inl (c, s + 3), Sum.inl (c, s + 2), Sum.inl (c, s + 1)] = _
    simp only [s, k₁, k₂, k₃, BL, TL, TR, BR, slotOn, hlr]
    rw [hr, decide_eq_true (rfl : BraidGroup.right (w.get c).1 = _)]
  have ends : ∀ (p : Fin n) (o : Bool), w.cutEnd (.inl (w.slotOn p o c)) = ((), o) := fun p o =>
    congrArg (Prod.mk ()) (w.slotIsOut_slotOn p o c)
  let A := P.map (w.frontSlot (c + 1))
  let B := Q.map (w.frontSlot (c + 1)) ++
    (List.finRange n).reverse.map fun p => (Sum.inr (p, true) : w.CutSlot)
  let x := w.frontSlot (c + 1) l
  let y := w.frontSlot (c + 1) r
  have hxp : w.cutEdges.partner x = BL := by
    show w.cutEdge x = BL
    rw [show x = w.cutEdge BL from w.frontSlot_succ tl, w.cutEdge_cutEdge]
  have hyp : w.cutEdges.partner BR = y := (w.frontSlot_succ tr).symm
  have hu : V.slots = (A ++ [x]) ++ y :: B := by
    rw [hV, frontSlots]
    conv_lhs => enter [1, 2]; rw [hfin]
    simp [A, B, x, y]
  have hv : X.slots = w.cutEdges.partner x :: [TL, TR, BR] := by rw [hxp, hX]
  let U := V.graft X A x (w.cutEdges.partner x) (y :: B) [TL, TR, BR] hu hv (w.cutEdges.flip x)
  have hU : U.slots = (A ++ [TL, TR]) ++ BR :: w.cutEdges.partner BR :: B := by
    simp [U, Vertex.graft, Vertex.close, hyp]
  let W := U.close (A ++ [TL, TR]) BR (w.cutEdges.partner BR) B hU (w.cutEdges.flip BR)
  refine ⟨W, ?_, ?_, fun {v} h => ?_⟩
  · have hA : A = P.map (w.frontSlot c) :=
      List.map_congr_left fun p hp => same p (List.mem_append_left _ hp)
    have hB : Q.map (w.frontSlot (c + 1)) = Q.map (w.frontSlot c) :=
      List.map_congr_left fun p hp => same p (List.mem_append_right _ hp)
    rw [frontSlots]
    conv_rhs => enter [1, 2]; rw [hfin]
    simp [W, Vertex.close, hA, B, hB, TL, TR, w.frontSlot_eq tl, w.frontSlot_eq tr]
  · have eA : A.map w.cutEnd = List.replicate (w.get c).1 ((), false) := by
      rw [map_cutEnd_frontSlot, hP]
    have eB : B.map w.cutEnd =
        List.replicate (n - 2 - (w.get c).1) ((), false) ++ List.replicate n ((), true) := by
      rw [List.map_append, map_cutEnd_frontSlot, map_cutEnd_inr, hQ]
      simp
    have ex : w.cutEnd x = ((), false) := w.cutEnd_frontSlot _ _
    have ey : w.cutEnd y = ((), false) := w.cutEnd_frontSlot _ _
    have hw : X.word = crossingWord ((), false) (TangleEnd.flip ((), false)) !(w.get c).2 := by
      show crossingWord (w.closureDiagram.slotEnd (c, s + 3)) (w.closureDiagram.slotEnd (c, s))
        ((s : ℕ) % 2 == 0) = _
      have e₁ : w.closureDiagram.slotEnd (c, s + 3) = ((), false) :=
        (congrArg w.cutEnd (show (Sum.inl (c, s + 3) : w.CutSlot) = TL by
          simp only [s, k₁, TL, slotOn, hlr])).trans (ends l false)
      have e₂ : w.closureDiagram.slotEnd (c, s) = ((), true) :=
        (congrArg w.cutEnd (show (Sum.inl (c, s) : w.CutSlot) = BL by
          simp only [s, BL, slotOn, hlr])).trans (ends l true)
      rw [e₁, e₂, show ((s : ℕ) % 2 == 0) = !(w.get c).2 from hpar]
      rfl
    have hg := (((wordIsotopic_crossingWord_graft (κ := Unit) ((), false) ((), false)
      (w.get c).2).whisker (A.map w.cutEnd) (B.map w.cutEnd)).cast
      (s' := (w.frontSlots (c + 1)).map w.cutEnd)
      (t' := List.replicate n ((), false) ++ List.replicate n ((), true))
      (by rw [← hV, hu]; simp [ex, ey])
      (by rw [← map_cutEnd_frontSlots w (c + 1), ← hV, hu]; simp [ex, ey])).plain
    have := (PlainIsotopic.refl V.isPath).append (hg.cast (by rw [hV]) rfl)
    simpa [W, U, Vertex.graft, Vertex.close, Vertex.insert, hw, hX, hxp, hyp, ex, ey, eA, eB, BL,
      BR, TL, TR, ends, closureLetterSlice, Slice.whisker, TangleEnd.flip, Function.comp_def]
      using this
  · rw [w.crossingsBefore_succ c s]
    exact .step x (.join V X A (y :: B) [TL, TR, BR] hu hv _)
      (.step BR (.close U (A ++ [TL, TR]) B hU _) h)

/-- With no crossing left, the pairs are closed from the middle outwards. -/
theorem value_closePairs (ps : List (Fin n)) (V : Vertex w.cutEnd)
    (hV : V.slots = ps.map (w.frontSlot 0) ++ ps.reverse.map fun p => .inr (p, true)) :
    Value w.cutEdges (V.cls ::ₘ 0)
      (V.word ++ capsWord (List.replicate ps.length ((), false))) := by
  induction ps using List.reverseRecOn generalizing V with
  | nil =>
    have h := Value.done (G := w.cutEdges) [V] (by simpa using hV)
    simpa [capsWord] using h
  | append_singleton ps p ih =>
    have hp : w.cutEdges.partner (w.frontSlot 0 p) = .inr (p, true) := by
      show w.cutEdge (w.frontSlot 0 p) = _
      rw [frontSlot_zero, w.cutEdge_cutEdge]
    have hs : V.slots = ps.map (w.frontSlot 0) ++ w.frontSlot 0 p ::
        w.cutEdges.partner (w.frontSlot 0 p) :: ps.reverse.map fun q => .inr (q, true) := by
      rw [hV, hp]
      simp
    have h := ih (V.close _ _ _ _ hs (w.cutEdges.flip _)) rfl
    have := Value.step (G := w.cutEdges) _ (Contract.close V _ _ hs 0) h
    simpa [Vertex.close, map_cutEnd_frontSlot, map_cutEnd_inr, cutEnd_frontSlot,
      -List.map_map, List.replicate_succ', capsWord_append, capsWord, Slice.whisker,
      dualEnds_replicate] using this

/-- The letters that are still to be joined are joined one after another. -/
theorem exists_value_front {k : ℕ} (hk : k ≤ w.length) (V : Vertex w.cutEnd)
    (hV : V.slots = w.frontSlots k)
    (hw : PlainIsotopic [] (List.replicate n ((), false) ++ List.replicate n ((), true)) V.word
      (cupsWord (List.replicate n ((), false)) ++
        (w.drop k).reverse.map (closureLetterSlice n))) :
    ∃ v, Value w.cutEdges (V.cls ::ₘ w.crossingsBefore k) v ∧
      PlainIsotopic [] [] v w.closureSlices := by
  induction k generalizing V with
  | zero =>
    refine ⟨V.word ++ capsWord (List.replicate n ((), false)), ?_, ?_⟩
    · have h := w.value_closePairs (List.finRange n) V hV
      rw [List.length_finRange] at h
      exact h
    have hcaps : IsPath (Coupon := NoCoupon Unit)
        (List.replicate n ((), false) ++ List.replicate n ((), true))
        (capsWord (List.replicate n ((), false))) [] :=
      dualEnds_replicate n ▸ isPath_capsWord _
    simpa [closureSlices] using hw.append (PlainIsotopic.refl hcaps)
  | succ k ih =>
    obtain ⟨V', hs, hi, hstep⟩ := w.exists_contract_letter ⟨k, hk⟩ V hV
    have hslice : IsPath (List.replicate n (((), false) : CodeValue.End) ++
        List.replicate n ((), true)) [closureLetterSlice n (w.get ⟨k, hk⟩)]
        (List.replicate n ((), false) ++ List.replicate n ((), true)) := by
      simpa using isPath_closureLetterSlices [w.get ⟨k, hk⟩]
    obtain ⟨v, hv, iv⟩ := ih (by omega) V' hs (by
      refine hi.trans ?_
      have hd : (w.drop k).reverse.map (closureLetterSlice n) =
          (w.drop (k + 1)).reverse.map (closureLetterSlice n) ++
            [closureLetterSlice n (w.get ⟨k, hk⟩)] := by
        rw [List.drop_eq_getElem_cons hk, List.reverse_cons, List.map_append]
        rfl
      rw [hd, ← List.append_assoc]
      exact hw.append (PlainIsotopic.refl hslice))
    exact ⟨v, hstep hv, iv⟩

/-- The cut diagram has the sliced diagram of the closed word as a value. -/
theorem exists_value_cutState :
    ∃ v, CodeValue.Value w.cutEdges w.cutState v ∧
      SlicedTangle.PlainIsotopic [] [] v w.closureSlices := by
  have hs : w.cutVertex.slots = w.frontSlots w.length := by
    simp [cutVertex, frontSlots, frontSlot_length]
  have hc : w.crossingsBefore w.length = w.cutCrossings := by
    rw [crossingsBefore, List.take_of_length_le (by simp)]
    rfl
  rw [cutState, ← hc]
  refine w.exists_value_front le_rfl _ hs ?_
  have hp := w.cutVertex.isPath
  rw [hs, map_cutEnd_frontSlots] at hp
  simpa [cutVertex] using PlainIsotopic.refl hp

end BraidWord

end Canon
