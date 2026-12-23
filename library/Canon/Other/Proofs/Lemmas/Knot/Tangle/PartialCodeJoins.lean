import Canon.Other.Proofs.Lemmas.Knot.Tangle.PieceBound

/-!
# The code of a sliced diagram, by numbers of places

Below a line of a sliced diagram without bottom points a place is a slot of a crossing or a point
of the line. With the places named by numbers we record which pairs the partial code joins, and
how each slice acts on these pairs. In the same way a maximum acts on the pieces of a strand
trace by a map that identifies the two pieces at its ends and no others.
-/

namespace Canon.SlicedTangle

universe u

variable {κ : Type u}

namespace PartialCode

/-- A slot of a crossing or a point of a line, by numbers. -/
abbrev Place : Type := (ℕ × Fin 4) ⊕ ℕ

/-- The number of a place. -/
def place {c m : ℕ} : (Fin c × Fin 4) ⊕ (Fin 0 ⊕ Fin m) → Place
  | .inl x => .inl (x.1.1, x.2)
  | .inr (.inl i) => i.elim0
  | .inr (.inr j) => .inr j.1

theorem place_injective {c m : ℕ} : Function.Injective (place (c := c) (m := m)) := by
  rintro (⟨i, q⟩ | x | j) (⟨i', q'⟩ | x' | j') h <;> (try exact Fin.elim0 ‹Fin 0›) <;>
    simp_all [place, Fin.val_inj]

variable {t : List (TangleEnd κ)}

/-- The code joins the places with the numbers `x` and `y`. -/
def Joins (p : PartialCode ([] : List (TangleEnd κ)) t) (x y : Place) : Prop :=
  ∃ a, place a = x ∧ place (p.2.2.2.1 a) = y

/-- The signs of the crossings of a partial code, in their order. -/
def signs {s : List (TangleEnd κ)} (p : PartialCode s t) : List Bool := List.ofFn p.2.1

/-- The number of free circles of a partial code. -/
def numFree {s : List (TangleEnd κ)} (p : PartialCode s t) : ℕ := p.2.2.1

theorem Joins.symm {p : PartialCode ([] : List (TangleEnd κ)) t} {x y : Place}
    (h : p.Joins x y) : p.Joins y x := by
  obtain ⟨a, rfl, rfl⟩ := h
  exact ⟨_, rfl, by rw [p.2.2.2.2.1]⟩

theorem Joins.unique {p : PartialCode ([] : List (TangleEnd κ)) t} {x y y' : Place}
    (h : p.Joins x y) (h' : p.Joins x y') : y = y' := by
  obtain ⟨a, ha, rfl⟩ := h
  obtain ⟨b, hb, rfl⟩ := h'
  rw [place_injective (ha.trans hb.symm)]

/-- The new number of an old place when a crossing is put on the points `l` and `l + 1`: these
points become the lower slots of the crossing number `c`. -/
def crossingShift (l c : ℕ) (k : Fin 4) : Place → Place
  | .inr j => if j = l then .inl (c, 3 - k) else if j = l + 1 then .inl (c, 0 - k) else .inr j
  | .inl x => .inl x

/-- The new number of an old place when two points are put in at `l`. -/
def cupShift (l : ℕ) : Place → Place := Sum.map _root_.id fun j => if j < l then j else j + 2

/-- The new number of an old place when the points `l` and `l + 1` are taken away. -/
def capShift (l : ℕ) : Place → Place := Sum.map _root_.id fun j => if j < l then j else j - 2

variable (l r : List (TangleEnd κ)) (a b : TangleEnd κ)

theorem signs_addCrossing {s : List (TangleEnd κ)} (o : Bool)
    (p : PartialCode s (l ++ ([a, b] ++ r))) :
    (p.addCrossing l r a b o).signs = p.signs ++ [crossingIsPositive a b o] := by
  obtain ⟨c, sgn, n, σ⟩ := p
  change List.ofFn (Fin.snoc sgn (crossingIsPositive a b o) : Fin (c + 1) → Bool) = _
  rw [List.ofFn_succ_last]
  simp [signs]

theorem numFree_addCrossing {s : List (TangleEnd κ)} (o : Bool)
    (p : PartialCode s (l ++ ([a, b] ++ r))) :
    (p.addCrossing l r a b o).numFree = p.numFree := by
  obtain ⟨c, sgn, n, σ⟩ := p
  rfl

theorem joins_addCrossing (o : Bool)
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))} {x y : Place}
    (h : p.Joins x y) :
    (p.addCrossing l r a b o).Joins (crossingShift l.length p.1 (firstSlot a b o) x)
      (crossingShift l.length p.1 (firstSlot a b o) y) := by
  obtain ⟨c, sgn, n, σ⟩ := p
  obtain ⟨z, rfl, rfl⟩ := h
  let e := (sideEquiv l [b, a] r).trans (crossingEquiv (A := Fin l.length ⊕ Fin r.length)
    (B := Fin ([] : List (TangleEnd κ)).length) (c := c) (firstSlot a b o))
  have key : ∀ w, place (e.symm (Sum.inl (sideEquiv l [a, b] r w))) =
      crossingShift l.length c (firstSlot a b o) (place w) := by
    intro w
    obtain ⟨v, rfl⟩ := (sideEquiv l [a, b] r).symm.surjective w
    rcases v with (v | v | i | i) | i <;> (try exact v.elim0)
    · simp [e, sideEquiv, crossingEquiv, place, crossingShift]
    · simp [e, sideEquiv, crossingEquiv, splitEquiv, place, crossingShift, i.2.ne,
        (Nat.lt_succ_of_lt i.2).ne]
    · simp [e, sideEquiv, crossingEquiv, splitEquiv, place, crossingShift,
        show 2 + i.1 ≠ 1 by omega]
    · fin_cases i <;> simp [e, sideEquiv, crossingEquiv, splitEquiv, place, crossingShift]
  refine ⟨e.symm (Sum.inl (sideEquiv l [a, b] r z)), key z, ?_⟩
  refine Eq.trans (congrArg place ?_) (key (σ.1 z))
  change e.symm (Sum.map _ _ (e (e.symm _))) = _
  simp [Pairing.relabel]

theorem joins_addCrossing_left (o : Bool)
    (p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))) :
    (p.addCrossing l r a b o).Joins (.inr l.length) (.inl (p.1, 2 - firstSlot a b o)) ∧
    (p.addCrossing l r a b o).Joins (.inr (l.length + 1)) (.inl (p.1, 1 - firstSlot a b o)) := by
  obtain ⟨c, sgn, n, σ⟩ := p
  let e := (sideEquiv l [b, a] r).trans (crossingEquiv (A := Fin l.length ⊕ Fin r.length)
    (B := Fin ([] : List (TangleEnd κ)).length) (c := c) (firstSlot a b o))
  refine ⟨⟨e.symm (Sum.inr (Sum.inr 0)), ?_, ?_⟩, ⟨e.symm (Sum.inr (Sum.inr 1)), ?_, ?_⟩⟩ <;>
    first
      | (simp [e, sideEquiv, crossingEquiv, splitEquiv, place]; done)
      | (change place (e.symm (Sum.map _ _ (e (e.symm _)))) = _
         simp [Pairing.fresh]
         simp [e, sideEquiv, crossingEquiv, place])

theorem signs_addCup {s : List (TangleEnd κ)} (p : PartialCode s (l ++ ([] ++ r))) :
    (p.addCup l r a).signs = p.signs ∧ (p.addCup l r a).numFree = p.numFree := by
  obtain ⟨c, sgn, n, σ⟩ := p
  exact ⟨rfl, rfl⟩

theorem joins_addCup {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([] ++ r))} {x y : Place}
    (h : p.Joins x y) :
    (p.addCup l r a).Joins (cupShift l.length x) (cupShift l.length y) := by
  obtain ⟨c, sgn, n, σ⟩ := p
  obtain ⟨z, rfl, rfl⟩ := h
  let e := (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (TangleEnd κ)).length)
    l [a, a.flip] r).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let g := (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (TangleEnd κ)).length)
    l [] r).trans (Equiv.sumEmpty _ (Fin 0))
  have key : ∀ w, place (e.symm (Sum.inl (g w))) = cupShift l.length (place w) := by
    intro w
    obtain ⟨v, rfl⟩ := g.symm.surjective w
    rw [g.apply_symm_apply]
    rcases v with v | v | i | i <;> (try exact v.elim0)
    · simp [e, g, sideEquiv, place, cupShift]
    · simp [e, g, sideEquiv, splitEquiv, place, cupShift]
    · simp [e, g, sideEquiv, splitEquiv, place, cupShift]
      omega
  refine ⟨e.symm (Sum.inl (g z)), key z, ?_⟩
  refine Eq.trans (congrArg place ?_) (key (σ.1 z))
  change e.symm (Sum.map _ _ (e (e.symm _))) = _
  simp [Pairing.relabel, g]

theorem joins_addCup_new (p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([] ++ r))) :
    (p.addCup l r a).Joins (.inr l.length) (.inr (l.length + 1)) := by
  obtain ⟨c, sgn, n, σ⟩ := p
  let e := (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (TangleEnd κ)).length)
    l [a, a.flip] r).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  refine ⟨e.symm (Sum.inr (Sum.inl 0)), ?_, ?_⟩
  · simp [e, sideEquiv, splitEquiv, place]
    rfl
  · change place (e.symm (Sum.map _ _ (e (e.symm _)))) = _
    simp [Pairing.fresh]
    simp [e, sideEquiv, splitEquiv, place]
    rfl

theorem signs_addCap {s : List (TangleEnd κ)} (p : PartialCode s (l ++ ([a, a.flip] ++ r))) :
    (p.addCap l r a).signs = p.signs := by
  obtain ⟨c, sgn, n, σ⟩ := p
  rfl

theorem numFree_addCap_of_joins
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))}
    (h : p.Joins (.inr l.length) (.inr (l.length + 1))) :
    (p.addCap l r a).numFree = p.numFree + 1 := by
  obtain ⟨c, sgn, n, σ⟩ := p
  obtain ⟨z, hz, hz'⟩ := h
  have h0 : z = (sideEquiv l [a, a.flip] r).symm (Sum.inr 0) :=
    place_injective (hz.trans (by simp [sideEquiv, splitEquiv, place]))
  have h1 : σ.1 z = (sideEquiv l [a, a.flip] r).symm (Sum.inr 1) :=
    place_injective (hz'.trans (by simp [sideEquiv, splitEquiv, place]))
  change n + (if Pairing.joins _ then 1 else 0) = n + 1
  rw [h0] at h1
  simp [Pairing.joins, Pairing.relabel, h1]

theorem numFree_addCap_of_joins_ne
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))} {y : Place}
    (h : p.Joins (.inr l.length) y) (hy : y ≠ .inr l.length) (hy' : y ≠ .inr (l.length + 1)) :
    (p.addCap l r a).numFree = p.numFree := by
  obtain ⟨c, sgn, n, σ⟩ := p
  obtain ⟨z, hz, rfl⟩ := h
  have h0 : z = (sideEquiv l [a, a.flip] r).symm (Sum.inr 0) :=
    place_injective (hz.trans (by simp [sideEquiv, splitEquiv, place]))
  change n + (if Pairing.joins _ then 1 else 0) = n
  rcases hw : sideEquiv l [a, a.flip] r (σ.1 z) with w | i
  · rw [h0] at hw
    simp [Pairing.joins, Pairing.relabel, hw]
  · have : σ.1 z = (sideEquiv l [a, a.flip] r).symm (Sum.inr i) := by
      rw [← hw, Equiv.symm_apply_apply]
    rw [this] at hy hy'
    fin_cases i <;> simp [sideEquiv, splitEquiv, place] at hy hy'

/-- The old place of a place that stays at a maximum. -/
theorem exists_kept {c : ℕ} (w : (Fin c × Fin 4) ⊕
      (Fin ([] : List (TangleEnd κ)).length ⊕ Fin (l ++ ([a, a.flip] ++ r)).length))
    (h : place w ≠ .inr l.length) (h' : place w ≠ .inr (l.length + 1)) :
    ∃ v, sideEquiv l [a, a.flip] r w = Sum.inl v := by
  obtain ⟨v | i, rfl⟩ := (sideEquiv l [a, a.flip] r).symm.surjective w
  · exact ⟨v, Equiv.apply_symm_apply _ _⟩
  · fin_cases i <;> simp [sideEquiv, splitEquiv, place] at h h'

theorem place_capShift {c : ℕ}
    (v : (Fin c × Fin 4) ⊕ (Fin ([] : List (TangleEnd κ)).length ⊕
      (Fin l.length ⊕ Fin r.length))) :
    place (((sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (TangleEnd κ)).length)
        l [] r).trans (Equiv.sumEmpty _ (Fin 0))).symm v) =
      capShift l.length (place ((sideEquiv l [a, a.flip] r).symm (Sum.inl v))) := by
  rcases v with v | v | i | i <;> (try exact v.elim0)
  · simp [sideEquiv, place, capShift]
  · simp [sideEquiv, splitEquiv, place, capShift]
  · simp [sideEquiv, splitEquiv, place, capShift]
    omega

theorem joins_addCap_of_kept {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))}
    {x y : Place} (h : p.Joins x y) (hx : x ≠ .inr l.length) (hx' : x ≠ .inr (l.length + 1))
    (hy : y ≠ .inr l.length) (hy' : y ≠ .inr (l.length + 1)) :
    (p.addCap l r a).Joins (capShift l.length x) (capShift l.length y) := by
  obtain ⟨c, sgn, n, σ⟩ := p
  obtain ⟨z, rfl, rfl⟩ := h
  obtain ⟨v, hv⟩ := exists_kept l r a z hx hx'
  obtain ⟨v', hv'⟩ := exists_kept l r a (σ.1 z) hy hy'
  have hz := (Equiv.eq_symm_apply _).2 hv
  have hz' := (Equiv.eq_symm_apply _).2 hv'
  refine ⟨_, (place_capShift l r a v).trans (by rw [← hz]),
    Eq.trans (congrArg place ?_) ((place_capShift l r a v').trans (by rw [← hz']))⟩
  let f := (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (TangleEnd κ)).length)
    l [] r).trans (Equiv.sumEmpty _ (Fin 0))
  change f.symm (Pairing.contractFun _ (f (f.symm v))) = f.symm v'
  rw [Equiv.apply_symm_apply]
  refine congrArg f.symm ?_
  simp [Pairing.contractFun, Pairing.relabel, ← hz, hv']

theorem joins_addCap_of_bridge
    {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))} {x y : Place}
    (h : p.Joins x (.inr l.length)) (h' : p.Joins (.inr (l.length + 1)) y)
    (hx : x ≠ .inr l.length) (hx' : x ≠ .inr (l.length + 1))
    (hy : y ≠ .inr l.length) (hy' : y ≠ .inr (l.length + 1)) :
    (p.addCap l r a).Joins (capShift l.length x) (capShift l.length y) := by
  obtain ⟨c, sgn, n, σ⟩ := p
  obtain ⟨z, rfl, hz⟩ := h
  obtain ⟨z', hz', rfl⟩ := h'
  obtain ⟨v, hv⟩ := exists_kept l r a z hx hx'
  obtain ⟨v', hv'⟩ := exists_kept l r a (σ.1 z') hy hy'
  have hw : σ.1 z = (sideEquiv l [a, a.flip] r).symm (Sum.inr 0) :=
    place_injective (hz.trans (by simp [sideEquiv, splitEquiv, place]))
  have hw' : z' = (sideEquiv l [a, a.flip] r).symm (Sum.inr 1) :=
    place_injective (hz'.trans (by simp [sideEquiv, splitEquiv, place]))
  have e := (Equiv.eq_symm_apply _).2 hv
  have e' := (Equiv.eq_symm_apply _).2 hv'
  refine ⟨_, (place_capShift l r a v).trans (by rw [← e]),
    Eq.trans (congrArg place ?_) ((place_capShift l r a v').trans (by rw [← e']))⟩
  let f := (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (TangleEnd κ)).length)
    l [] r).trans (Equiv.sumEmpty _ (Fin 0))
  change f.symm (Pairing.contractFun _ (f (f.symm v))) = f.symm v'
  rw [Equiv.apply_symm_apply]
  refine congrArg f.symm ?_
  rw [hw'] at hv'
  simp [Pairing.contractFun, Pairing.relabel, ← e, hw, hv']

theorem addWord_append {s : List (TangleEnd κ)} :
    ∀ {t u v : List (TangleEnd κ)} (w w' : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
      (h' : IsPath u w' v) (p : PartialCode s t),
      addWord (w ++ w') (h.append h') p = addWord w' h' (addWord w h p)
  | _, _, _, [], _, h, _, _ => by cases h; rfl
  | _, _, _, x :: w, w', h, h', p => addWord_append w w' h.2 h' _

end PartialCode

/-- The code of a closed diagram is a given diagram when the signs, the free circles and the
partners of all slots are the same. -/
theorem linkDiagram_isIso_of_joins (d : SlicedTangle κ (NoCoupon κ) [] []) (D : LinkDiagram)
    (hsigns : ((PartialCode.initial []).addWord d.slices d.isPath).signs =
      List.ofFn D.isPositive)
    (hfree : ((PartialCode.initial []).addWord d.slices d.isPath).numFree = D.numFreeCircles)
    (hjoins : ∀ x : Fin D.numCrossings × Fin 4,
      ((PartialCode.initial []).addWord d.slices d.isPath).Joins (.inl (x.1.1, x.2))
        (.inl ((D.edge x).1.1, (D.edge x).2))) :
    d.linkDiagram.IsIso D := by
  suffices key : ∀ V : VirtualTangleDiagram _, V = d.code → V.toLinkDiagram.IsIso D from
    key _ rfl
  intro V hV
  unfold code at hV
  split at hV
  rename_i c sgn m σ heq
  rw [heq] at hsigns hfree hjoins
  subst hV
  obtain rfl : c = D.numCrossings := by simpa [PartialCode.signs] using congrArg List.length hsigns
  obtain rfl : sgn = D.isPositive := List.ofFn_injective hsigns
  refine ⟨hfree, Equiv.refl _, fun _ => rfl, fun x => ?_⟩
  obtain ⟨z, hz, hz'⟩ := hjoins x
  obtain rfl : z = Sum.inl x := PartialCode.place_injective hz
  have h : σ.1 (Sum.inl x) = Sum.inl (D.edge x) := PartialCode.place_injective hz'
  change Equiv.sumEmpty _ (Fin 0)
    (Sum.map _root_.id (stripBoundaryEquiv 0 0) (σ.1 (Sum.inl x))) = D.edge x
  rw [h]
  rfl

namespace StrandTrace

variable {s : List (TangleEnd κ)}

theorem addWord_append :
    ∀ {t u v : List (TangleEnd κ)} (w w' : List (Slice κ (NoCoupon κ))) (h : IsPath t w u)
      (h' : IsPath u w' v) (q : StrandTrace s t),
      addWord (w ++ w') (h.append h') q = addWord w' h' (addWord w h q)
  | _, _, _, [], _, h, _, _ => by cases h; rfl
  | _, _, _, x :: w, w', h, h', q => addWord_append w w' h.2 h' _

/-- The piece at a point above a crossing is that at the same point below, or at the other one of
its two ends. -/
theorem top_addCrossing (l r : List (TangleEnd κ)) (a b : TangleEnd κ)
    (q : StrandTrace s (l ++ ([a, b] ++ r))) (x : ℕ) (h : x < (l ++ ([b, a] ++ r)).length) :
    (q.addCrossing l r a b).top ⟨x, h⟩ =
      q.top ⟨if x = l.length then x + 1 else if x = l.length + 1 then x - 1 else x, by
        simp at h ⊢
        split_ifs <;> omega⟩ := by
  show ite _ _ _ = _
  by_cases h₁ : x = l.length
  · exact (if_pos h₁).trans (congrArg q.top (Fin.ext (by simp [middle, h₁])))
  by_cases h₂ : x = l.length + 1
  · exact (if_neg h₁).trans ((if_pos h₂).trans
      (congrArg q.top (Fin.ext (by simp [middle, h₂]))))
  · exact (if_neg h₁).trans ((if_neg h₂).trans (congrArg q.top (Fin.ext (by simp [h₁, h₂]))))

/-- A maximum maps the pieces onto those above it, takes the two pieces at its ends to one, and
respects every labelling of the pieces which gives these two the same label. -/
theorem exists_addCap_map (l r : List (TangleEnd κ)) (a : TangleEnd κ) {α : Type*}
    (q : StrandTrace s (l ++ ([a, a.flip] ++ r))) (g : Fin q.numPieces → α)
    (hg : g (q.top (middle l [a, a.flip] r ⟨0, by simp⟩)) =
      g (q.top (middle l [a, a.flip] r ⟨1, by simp⟩))) :
    ∃ (ψ : Fin q.numPieces → Fin (q.addCap l r a).numPieces)
      (g' : Fin (q.addCap l r a).numPieces → α),
      Function.Surjective ψ ∧ (∀ i, g' (ψ i) = g i) ∧
      ψ (q.top (middle l [a, a.flip] r ⟨0, by simp⟩)) =
        ψ (q.top (middle l [a, a.flip] r ⟨1, by simp⟩)) ∧
      (∀ i, (q.addCap l r a).bottom i = ψ (q.bottom i)) ∧
      ∀ j, (q.addCap l r a).top j =
        ψ (q.top (beside l [] [a, a.flip] r j (by have := j.2; simp; omega))) := by
  obtain ⟨_ | n, top, bottom⟩ := q
  · exact (top (middle l [a, a.flip] r ⟨0, by simp⟩)).elim0
  by_cases h : top (middle l [a, a.flip] r ⟨0, by simp⟩) =
      top (middle l [a, a.flip] r ⟨1, by simp⟩)
  · rw [show addCap l r a ⟨n + 1, top, bottom⟩ =
      ⟨n + 1, fun j => top (beside l [] [a, a.flip] r j (by have := j.2; simp; omega)), bottom⟩
      from dif_pos h]
    exact ⟨_root_.id, g, Function.surjective_id, fun _ => rfl, h, fun _ => rfl, fun _ => rfl⟩
  · rw [show addCap l r a ⟨n + 1, top, bottom⟩ =
      ⟨n, fun j => absorb _ _ h
          (top (beside l [] [a, a.flip] r j (by have := j.2; simp; omega))),
        fun j => absorb _ _ h (bottom j)⟩ from dif_neg h]
    refine ⟨absorb _ _ h,
      fun i => g ((top (middle l [a, a.flip] r ⟨1, by simp⟩)).succAbove i),
      absorb_surjective _ _ h, fun i => ?_,
      (absorb_self_left _ _ h).symm, fun _ => rfl, fun _ => rfl⟩
    show g (Fin.succAbove _ (absorb _ _ h i)) = g i
    rw [succAbove_absorb]
    split_ifs with hi
    · exact hi ▸ hg
    · rfl

end StrandTrace

end Canon.SlicedTangle
