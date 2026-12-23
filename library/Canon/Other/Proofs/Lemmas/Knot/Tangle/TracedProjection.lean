import Canon.Other.Proofs.Lemmas.Knot.ProjectionComponents
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Labels
import Canon.Other.Proofs.Lemmas.Knot.Tangle.StrandThreads
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Traced
import Mathlib.Data.List.GetD

/-!
# A traced closed word is a diagram of the link

When a closed word is traced along a link whose shadow is immersed, so that the crossings of the
word lie over distinct points of the plane and are all the double points, and every component has
one, the code of the word is a diagram of the link: below each line every strand of the code runs
along the link through no double point.

## Main result

* `Canon.SlicedTangle.Traced.isProjectionOf`
-/

noncomputable section

namespace Canon

open Set

private abbrev E := EuclideanSpace ℝ (Fin 3)

theorem Link.Leads.exists_of_loop {L : Link} {p : E} (h : L.Leads p p) (hp : L.IsSimplePoint p) :
    ∃ i, ∀ u, ¬ L.IsDoublePoint (i, u) := by
  obtain ⟨i, s, t, hst, hs, ht, hfree⟩ := h
  obtain ⟨-, k, hk⟩ := L.eq_imp _ _ _ _ (hs.trans ht.symm)
  refine ⟨i, fun u hu => ?_⟩
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
    have h0 : (0 : ℝ) < (k : ℝ) := by linarith
    exact_mod_cast (Int.cast_pos.1 h0 : (0 : ℤ) < k)
  have h₁ := Int.floor_le (u - s)
  have h₂ := Int.lt_floor_add_one (u - s)
  rcases h₁.eq_or_lt with h | h
  · exact hp i u (by rw [show u = s + (⌊u - s⌋ : ℤ) by linarith, L.curve_add_int, hs]) hu
  · refine hfree (u + (-⌊u - s⌋ : ℤ)) ⟨by push_cast; linarith, by push_cast; linarith⟩ ?_
    rwa [L.isDoublePoint_iff_of_eq_add_int]

/-- Placing the crossings of a diagram on a link with all its other properties, the free circles
are as many as the components without crossing when the diagram has as many components as the
link. -/
theorem LinkDiagram.numFreeCircles_eq_of_numComponents_eq {D : LinkDiagram} {L : Link}
    (hL : L.IsGeneric) {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hinj : Function.Injective strand)
    (hrange : ∀ p, p ∈ Set.range strand ↔ p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ L.IsDoublePoint p)
    (hc : ∀ c, L.shadow (strand (c, true)).1 (strand (c, true)).2 =
        L.shadow (strand (c, false)).1 (strand (c, false)).2 ∧
      L.curve (strand (c, false)).1 (strand (c, false)).2 2 <
        L.curve (strand (c, true)).1 (strand (c, true)).2 2 ∧
      (D.isPositive c = true ↔
        0 < Link.planeCross (deriv (L.shadow (strand (c, true)).1) (strand (c, true)).2)
          (deriv (L.shadow (strand (c, false)).1) (strand (c, false)).2)))
    (hedge : ∀ c b, ∃ c' b', D.edge (c, D.outSlot c b) = (c', D.inSlot c' b') ∧
      (strand (c', b')).1 = (strand (c, b)).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (strand (c, b)).2 + δ = (strand (c', b')).2 + k) ∧
        ∀ u ∈ Set.Ioo (strand (c, b)).2 ((strand (c, b)).2 + δ),
          ¬ L.IsDoublePoint ((strand (c, b)).1, u))
    (hn : D.numComponents = L.numComponents) :
    D.numFreeCircles = Nat.card {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i} := by
  let D' : LinkDiagram :=
    { D with numFreeCircles := Nat.card {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i} }
  have h := IsProjectionOf.numComponents_eq (D := D')
    ⟨hL, strand, hinj, hrange, hc, hedge, rfl⟩
  exact Nat.add_left_cancel (hn.trans h.symm)

namespace SlicedTangle

universe u

variable {κ : Type u}

namespace PartialCode

variable {t : List (TangleEnd κ)}

/-- Whether a slot is one of the upper strand. -/
def slotIsUpper (q : Fin 4) : Bool := ![false, true, false, true] q

/-- The point of a place: that of a crossing or that of a point of the line. -/
def placePoint (P : List E) (X : List (E × E)) : Place → E
  | .inl (c, q) => if slotIsUpper q then (X.getD c 0).1 else (X.getD c 0).2
  | .inr j => P.getD j 0

/-- Whether the strand leaves a place. -/
def placeOut (sg : List Bool) (t : List (TangleEnd κ)) : Place → Bool
  | .inl (c, q) => ![false, sg.getD c false, true, !sg.getD c false] q
  | .inr j => !((t.map Prod.snd).getD j true)

/-- A number that is that of a place of the code. -/
def IsPlace (p : PartialCode ([] : List (TangleEnd κ)) t) : Place → Prop
  | .inl x => x.1 < p.1
  | .inr j => j < t.length

theorem exists_place {p : PartialCode ([] : List (TangleEnd κ)) t} {x : Place} (h : p.IsPlace x) :
    ∃ a, place (c := p.1) (m := t.length) a = x := by
  rcases x with ⟨c, q⟩ | j
  · exact ⟨.inl (⟨c, h⟩, q), rfl⟩
  · exact ⟨.inr (.inr ⟨j, h⟩), rfl⟩

theorem IsPlace.exists_joins {p : PartialCode ([] : List (TangleEnd κ)) t} {x : Place}
    (h : p.IsPlace x) : ∃ y, p.Joins x y :=
  let ⟨a, ha⟩ := exists_place h
  ⟨_, a, ha, rfl⟩

theorem Joins.isPlace {p : PartialCode ([] : List (TangleEnd κ)) t} {x y : Place}
    (h : p.Joins x y) : p.IsPlace x := by
  obtain ⟨a, rfl, -⟩ := h
  rcases a with x | x | x
  · exact x.1.2
  · exact x.elim0
  · exact x.2

theorem Joins.placeOut_eq {p : PartialCode ([] : List (TangleEnd κ)) t} {x y : Place}
    (h : p.Joins x y) : placeOut p.signs t y = !placeOut p.signs t x := by
  obtain ⟨a, rfl, rfl⟩ := h
  have key : ∀ b, placeOut p.signs t (place b) =
      Sum.elim (slotLeaves p.2.1) (Sum.elim (fun i => !downwards ([] : List (TangleEnd κ)) i)
        (downwards t)) b := by
    rintro (⟨c, q⟩ | i | j)
    · simp [placeOut, place, slotLeaves, signs]
    · exact i.elim0
    · simp [placeOut, place, downwards]
  rw [key, key]
  exact p.2.2.2.2.2 a

end PartialCode

open PartialCode

variable (L : Link)

/-- The code of the part below a line is drawn on the link by the points of the line and of the
crossings. -/
structure IsTraced {t : List (TangleEnd κ)} (p : PartialCode ([] : List (TangleEnd κ)) t)
    (P : List E) (X : List (E × E)) : Prop where
  num : p.1 = X.length
  length : P.length = t.length
  free : (∀ i, ∃ u, L.IsDoublePoint (i, u)) → p.numFree = 0
  crossings : ∀ x ∈ X, x.1 ∈ L.image ∧ x.2 ∈ L.image ∧ groundPoint x.1 = groundPoint x.2 ∧
    x.2 2 < x.1 2
  sign : ∀ c, c < X.length → ∀ i u j w, L.curve i u = (X.getD c 0).1 →
    L.curve j w = (X.getD c 0).2 →
      if p.signs.getD c false then 0 < Link.planeCross (deriv (L.shadow i) u) (deriv (L.shadow j) w)
      else Link.planeCross (deriv (L.shadow i) u) (deriv (L.shadow j) w) < 0
  leads : ∀ x y, p.Joins x y →
    L.DirLeads (placeOut p.signs t x) (placePoint P X x) (placePoint P X y)

variable {L}

theorem _root_.Canon.Link.Leads.mem_image {p q : E} (h : L.Leads p q) :
    p ∈ L.image ∧ q ∈ L.image := by
  obtain ⟨i, s, t, -, rfl, rfl, -⟩ := h
  exact ⟨mem_iUnion.2 ⟨i, s, rfl⟩, mem_iUnion.2 ⟨i, t, rfl⟩⟩

theorem _root_.Canon.Link.DirLeads.mem_image {d : Bool} {p q : E} (h : L.DirLeads d p q) :
    p ∈ L.image ∧ q ∈ L.image := by
  cases d
  exacts [(Link.Leads.mem_image h).symm, Link.Leads.mem_image h]

/-- A run between two places, both of which move along their strands. -/
theorem dirLeads_of_moves {β : Bool} {x y x' y' : E}
    (hx : x' = x ∨ L.IsSimplePoint x ∧ L.DirLeads β x' x)
    (h : L.DirLeads β x y) (hy : y' = y ∨ L.IsSimplePoint y ∧ L.DirLeads (!β) y' y) :
    L.DirLeads β x' y' := by
  have h₁ : L.DirLeads β x' y := by
    rcases hx with rfl | ⟨hs, hm⟩
    exacts [h, hm.trans h hs]
  rcases hy with rfl | ⟨hs, hm⟩
  · exact h₁
  · have hm' := hm.symm
    rw [Bool.not_not] at hm'
    exact h₁.trans hm' hs

/-- The places below a slice are carried to places above it, each strand that leaves such a place
running back to it. -/
theorem IsTraced.leads_of_shift {t t' : List (TangleEnd κ)}
    {p : PartialCode ([] : List (TangleEnd κ)) t} {p' : PartialCode ([] : List (TangleEnd κ)) t'}
    {P P' : List E} {X X' : List (E × E)} (h : IsTraced L p P X) (f : Place → Place) {x y : Place}
    (hxy : p.Joins x y) (hout : placeOut p'.signs t' (f x) = placeOut p.signs t x)
    (hmove : ∀ z, z = x ∨ z = y → placePoint P' X' (f z) = placePoint P X z ∨
      L.IsSimplePoint (placePoint P X z) ∧
        L.DirLeads (placeOut p.signs t z) (placePoint P' X' (f z)) (placePoint P X z)) :
    L.DirLeads (placeOut p'.signs t' (f x)) (placePoint P' X' (f x))
      (placePoint P' X' (f y)) := by
  rw [hout]
  refine dirLeads_of_moves (hmove x (.inl rfl)) (h.leads x y hxy) ?_
  rw [← hxy.placeOut_eq]
  exact hmove y (.inr rfl)

/-- The slots of a crossing by their strands. -/
theorem slots_upper_out (a b : TangleEnd κ) (o : Bool) :
    let k := firstSlot a b o
    let s := crossingIsPositive a b o
    (slotIsUpper (3 - k) = o ∧ slotIsUpper (1 - k) = o ∧ slotIsUpper (0 - k) = !o ∧
      slotIsUpper (2 - k) = !o) ∧
    ![false, s, true, !s] (3 - k) = !a.2 ∧ ![false, s, true, !s] (0 - k) = !b.2 := by
  obtain ⟨_, x⟩ := a
  obtain ⟨_, y⟩ := b
  cases x <;> cases y <;> cases o <;>
    simp [crossingIsPositive, firstSlot, slotIsUpper]

variable {P Q : List E} {l r : List (TangleEnd κ)} {a b : TangleEnd κ} {o : Bool}

theorem getD_beside {Pl Pm Pr : List E} (j : ℕ) :
    (Pl ++ (Pm ++ Pr)).getD j 0 = if j < Pl.length then Pl.getD j 0
      else if j < Pl.length + Pm.length then Pm.getD (j - Pl.length) 0
      else Pr.getD (j - (Pl.length + Pm.length)) 0 := by
  split_ifs with h₁ h₂
  · exact List.getD_append _ _ _ _ h₁
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
    congr 1
    omega

theorem TracedStrands.getD {l : List (TangleEnd κ)} {P Q : List E}
    (h : TracedStrands L l P Q) {i : ℕ} (hi : i < l.length) :
    L.Moves ((l.map Prod.snd).getD i true) (P.getD i 0) (Q.getD i 0) := by
  obtain ⟨hP, hQ⟩ := h.length
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (hP ▸ hi),
    List.getD_eq_getElem _ _ (hQ ▸ hi), List.getElem_map]
  exact h.getElem i hi (hP ▸ hi) (hQ ▸ hi)

/-- The points beside the middle of a slice move along their strands. -/
theorem moves_beside {Pl Pm Pr Ql Qm Qr : List E} {mid : List (TangleEnd κ)}
    (hs : ∀ p ∈ Pl ++ (Pm ++ Pr), L.IsSimplePoint p) (hl : TracedStrands L l Pl Ql)
    (hr : TracedStrands L r Pr Qr) (hm : Pm.length = mid.length) {j : ℕ}
    (hj : j < l.length ∨ l.length + mid.length ≤ j ∧ j < (l ++ (mid ++ r)).length) :
    (Ql ++ (Qm ++ Qr)).getD (if j < l.length then j else j - mid.length + Qm.length) 0 =
        (Pl ++ (Pm ++ Pr)).getD j 0 ∨
      L.IsSimplePoint ((Pl ++ (Pm ++ Pr)).getD j 0) ∧
        L.DirLeads (!(((l ++ (mid ++ r)).map Prod.snd).getD j true))
          ((Ql ++ (Qm ++ Qr)).getD (if j < l.length then j else j - mid.length + Qm.length) 0)
          ((Pl ++ (Pm ++ Pr)).getD j 0) := by
  obtain ⟨hPl, hQl⟩ := hl.length
  obtain ⟨hPr, -⟩ := hr.length
  have hmem : L.IsSimplePoint ((Pl ++ (Pm ++ Pr)).getD j 0) := by
    have hlt : j < (Pl ++ (Pm ++ Pr)).length := by
      simp only [List.length_append] at hj ⊢
      omega
    rw [List.getD_eq_getElem _ _ hlt]
    exact hs _ (List.getElem_mem _)
  suffices h : L.Moves (((l ++ (mid ++ r)).map Prod.snd).getD j true)
      ((Pl ++ (Pm ++ Pr)).getD j 0)
      ((Ql ++ (Qm ++ Qr)).getD (if j < l.length then j else j - mid.length + Qm.length) 0) from
    h.imp (fun e => e.symm) fun e => ⟨hmem, e.symm⟩
  rcases hj with hj | ⟨hj, hj'⟩
  · rw [if_pos hj, getD_beside, getD_beside, if_pos (hPl ▸ hj), if_pos (hQl ▸ hj),
      List.map_append, List.getD_append _ _ _ _ (by simpa using hj)]
    exact hl.getD hj
  · rw [if_neg (by omega), getD_beside, getD_beside, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), List.map_append, List.map_append,
      List.getD_append_right _ _ _ _ (by simp; omega),
      List.getD_append_right _ _ _ _ (by simp; omega)]
    simp only [List.length_map]
    have := hr.getD (i := j - (l.length + mid.length)) (by simp at hj'; omega)
    rw [show j - l.length - mid.length = j - (l.length + mid.length) by omega,
      show j - (Pl.length + Pm.length) = j - (l.length + mid.length) by omega,
      show j - mid.length + Qm.length - (Ql.length + Qm.length) =
        j - (l.length + mid.length) by omega]
    exact this

variable {X Y : List (E × E)}

theorem IsTraced.addCrossing {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, b] ++ r))}
    (h : IsTraced L p P X) (hx : TracedSlice L ⟨l, .crossing a b o, r⟩ P Q Y) :
    IsTraced L (p.addCrossing l r a b o) Q (X ++ Y) := by
  obtain ⟨hs, Pl, Pm, Pr, Ql, Qm, Qr, rfl, rfl, hl, hr, pa, pb, qa, qb, xa, xb, rfl, rfl, rfl,
    ⟨hpa, hqa⟩, ⟨hpb, hqb⟩, hplane, hz, hturn⟩ := hx
  change TracedStrands L l Pl Ql at hl
  change TracedStrands L r Pr Qr at hr
  obtain ⟨hPl, hQl⟩ := hl.length
  obtain ⟨hPr, hQr⟩ := hr.length
  have hnum' : (p.addCrossing l r a b o).1 = p.1 + 1 := by
    obtain ⟨c, sgn, n, σ⟩ := p
    rfl
  have hsig := signs_addCrossing l r a b o p
  have hlen : p.signs.length = X.length := by simp [signs, h.num]
  have hnew : ((X ++ [if o then (xa, xb) else (xb, xa)]).getD X.length 0) =
      if o then (xa, xb) else (xb, xa) := by
    rw [List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
    rfl
  have hlast : (p.signs ++ [crossingIsPositive a b o]).getD X.length false =
      crossingIsPositive a b o := by
    rw [List.getD_append_right _ _ _ _ hlen.le, hlen, Nat.sub_self]
    rfl
  set Q' := Ql ++ ([qb, qa] ++ Qr) with hQ'
  set X' := X ++ [if o then (xa, xb) else (xb, xa)] with hX'
  have hQ0 : Q'.getD l.length 0 = qb := by
    rw [hQ', getD_beside, if_neg (by omega), if_pos (by simp; omega), hQl, Nat.sub_self]
    rfl
  have hQ1 : Q'.getD (l.length + 1) 0 = qa := by
    rw [hQ', getD_beside, if_neg (by omega), if_pos (by simp; omega), hQl,
      Nat.add_sub_cancel_left]
    rfl
  have hP0 : (Pl ++ ([pa, pb] ++ Pr)).getD l.length 0 = pa := by
    rw [getD_beside, if_neg (by omega), if_pos (by simp; omega), hPl, Nat.sub_self]
    rfl
  have hP1 : (Pl ++ ([pa, pb] ++ Pr)).getD (l.length + 1) 0 = pb := by
    rw [getD_beside, if_neg (by omega), if_pos (by simp; omega), hPl, Nat.add_sub_cancel_left]
    rfl
  have hsim : ∀ q ∈ [pa, pb], L.IsSimplePoint q := fun q hq =>
    hs q (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hq)))
  obtain ⟨⟨u3, u1, u0, u2⟩, o3, o0⟩ := slots_upper_out a b o
  have xpoint : ∀ q, placePoint Q' X' (.inl (p.1, q)) =
      if slotIsUpper q == o then xa else xb := fun q => by
    simp only [placePoint, h.num, hnew]
    cases slotIsUpper q <;> cases o <;> simp
  have tl : ∀ (t₁ t₂ : TangleEnd κ), ((l ++ ([t₁, t₂] ++ r)).map Prod.snd).getD l.length true =
      t₁.2 ∧ ((l ++ ([t₁, t₂] ++ r)).map Prod.snd).getD (l.length + 1) true = t₂.2 := by
    intro t₁ t₂
    simp [List.getD_eq_getElem?_getD]
  -- the places below are carried along
  have move : ∀ x, p.IsPlace x →
      let x' := crossingShift l.length p.1 (firstSlot a b o) x
      placeOut (p.addCrossing l r a b o).signs (l ++ ([b, a] ++ r)) x' =
        placeOut p.signs (l ++ ([a, b] ++ r)) x ∧
      (placePoint Q' X' x' = placePoint (Pl ++ ([pa, pb] ++ Pr)) X x ∨
        L.IsSimplePoint (placePoint (Pl ++ ([pa, pb] ++ Pr)) X x) ∧
          L.DirLeads (placeOut p.signs (l ++ ([a, b] ++ r)) x) (placePoint Q' X' x')
            (placePoint (Pl ++ ([pa, pb] ++ Pr)) X x)) := by
    rintro (⟨c, q⟩ | j) hx
    · change c < p.1 at hx
      simp only [crossingShift, placeOut, placePoint, hsig]
      rw [List.getD_append _ _ _ _ (by rw [hlen, ← h.num]; exact hx),
        hX', List.getD_append _ _ _ _ (by rw [← h.num]; exact hx)]
      exact ⟨rfl, .inl rfl⟩
    · change j < (l ++ ([a, b] ++ r)).length at hx
      by_cases h₁ : j = l.length
      · subst h₁
        simp only [crossingShift, if_true, placeOut, hsig, h.num, hlast, o3]
        refine ⟨by rw [(tl a b).1], .inr ⟨?_, ?_⟩⟩
        · simp only [placePoint, hP0]
          exact hsim pa (by simp)
        · rw [(tl a b).1, ← h.num, xpoint, u3]
          simp only [beq_self_eq_true, if_true, placePoint, hP0]
          exact hpa.symm
      by_cases h₂ : j = l.length + 1
      · subst h₂
        simp only [crossingShift, if_neg h₁, if_true, placeOut, hsig, h.num, hlast, o0]
        refine ⟨by rw [(tl a b).2], .inr ⟨?_, ?_⟩⟩
        · simp only [placePoint, hP1]
          exact hsim pb (by simp)
        · rw [(tl a b).2, ← h.num, xpoint, u0]
          simp only [placePoint, hP1]
          cases o <;> exact hpb.symm
      · have hj : j < l.length ∨ l.length + 2 ≤ j := by omega
        simp only [crossingShift, if_neg h₁, if_neg h₂, placeOut, placePoint]
        refine ⟨?_, ?_⟩
        · rcases hj with hj | hj
          · simp only [List.map_append]
            rw [List.getD_append _ _ _ _ (by simpa using hj),
              List.getD_append _ _ _ _ (by simpa using hj)]
          · simp only [List.map_append]
            rw [List.getD_append_right _ _ _ _ (by simp; omega),
              List.getD_append_right _ _ _ _ (by simp; omega),
              List.getD_append_right _ _ _ _ (by simp; omega),
              List.getD_append_right _ _ _ _ (by simp; omega)]
            simp
        · have := moves_beside (Qm := [qb, qa]) (fun q hq => hs q (List.mem_append_left _ hq)) hl
            hr (mid := [a, b]) rfl
            (hj.imp _root_.id fun h' => ⟨h', hx⟩)
          rwa [show (if j < l.length then j else j - [a, b].length + [qb, qa].length) = j by
            simp only [List.length_cons, List.length_nil]; split_ifs <;> omega] at this
  refine ⟨by rw [hnum', h.num, List.length_append]; rfl, by simp [hQ', hQl, hQr],
    fun hex => by rw [numFree_addCrossing]; exact h.free hex, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact h.crossings x hx
    · obtain rfl := List.mem_singleton.1 hx
      cases o
      · exact ⟨hpb.mem_image.2, hpa.mem_image.2, hplane.symm, hz⟩
      · exact ⟨hpa.mem_image.2, hpb.mem_image.2, hplane, hz⟩
  · intro c hc i u j w hu hw
    rw [hsig]
    rcases (show c < X.length ∨ c = X.length by
      have : c < X.length + 1 := by simpa [hX'] using hc
      omega) with hc | rfl
    · rw [hX', List.getD_append _ _ _ _ hc] at hu hw
      rw [List.getD_append _ _ _ _ (hlen ▸ hc)]
      exact h.sign c hc i u j w hu hw
    · rw [hnew] at hu hw
      rw [hlast]
      have key : ∀ u v : ℝ × ℝ, Link.planeCross u v = -Link.planeCross v u := fun u v => by
        simp [Link.planeCross]; ring
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨b₁, b₂⟩ := b
      cases o
      · have := hturn j w i u hw hu
        rw [key] at this
        cases a₂ <;> cases b₂ <;> simp [crossingIsPositive] at this ⊢ <;> linarith
      · have := hturn i u j w hu hw
        cases a₂ <;> cases b₂ <;> simpa [crossingIsPositive] using this
  · -- the pairs above
    have flipped : ∀ x y, (p.addCrossing l r a b o).Joins x y →
        L.DirLeads (placeOut (p.addCrossing l r a b o).signs (l ++ ([b, a] ++ r)) x)
          (placePoint Q' X' x) (placePoint Q' X' y) →
        L.DirLeads (placeOut (p.addCrossing l r a b o).signs (l ++ ([b, a] ++ r)) y)
          (placePoint Q' X' y) (placePoint Q' X' x) := fun x y hxy hd => by
      rw [hxy.placeOut_eq]
      exact hd.symm
    obtain ⟨j0, j1⟩ := joins_addCrossing_left l r a b o p
    have d0 : L.DirLeads (placeOut (p.addCrossing l r a b o).signs (l ++ ([b, a] ++ r))
        (.inr l.length)) (placePoint Q' X' (.inr l.length))
        (placePoint Q' X' (.inl (p.1, 2 - firstSlot a b o))) := by
      rw [xpoint, u2]
      simp only [placeOut, placePoint, hQ0, (tl b a).1]
      cases o <;> exact hqb.symm
    have d1 : L.DirLeads (placeOut (p.addCrossing l r a b o).signs (l ++ ([b, a] ++ r))
        (.inr (l.length + 1))) (placePoint Q' X' (.inr (l.length + 1)))
        (placePoint Q' X' (.inl (p.1, 1 - firstSlot a b o))) := by
      rw [xpoint, u1]
      simp only [placeOut, placePoint, hQ1, (tl b a).2, beq_self_eq_true, if_true]
      exact hqa.symm
    intro x' y' hxy
    have old : ∀ x, p.IsPlace x → crossingShift l.length p.1 (firstSlot a b o) x = x' →
        L.DirLeads (placeOut (p.addCrossing l r a b o).signs (l ++ ([b, a] ++ r)) x')
          (placePoint Q' X' x') (placePoint Q' X' y') := by
      rintro x hx rfl
      obtain ⟨y, hy⟩ := hx.exists_joins
      rw [hxy.unique (joins_addCrossing l r a b o hy)]
      refine h.leads_of_shift _ hy (move x hx).1 fun z hz => ?_
      rcases hz with rfl | rfl
      exacts [(move z hx).2, (move z hy.symm.isPlace).2]
    rcases x' with ⟨c, q⟩ | j
    · have hc : c < p.1 + 1 := hnum' ▸ hxy.isPlace
      rcases (show c < p.1 ∨ c = p.1 by omega) with hc | rfl
      · exact old (.inl (c, q)) hc rfl
      obtain ⟨z, rfl⟩ : ∃ z, q = z - firstSlot a b o :=
        ⟨q + firstSlot a b o, (add_sub_cancel_right q (firstSlot a b o)).symm⟩
      fin_cases z
      · refine old (.inr (l.length + 1)) (by simp [IsPlace]) ?_
        simp [crossingShift]
      · rw [hxy.unique j1.symm]
        exact flipped _ _ j1 d1
      · rw [hxy.unique j0.symm]
        exact flipped _ _ j0 d0
      · refine old (.inr l.length) (by simp [IsPlace]) ?_
        simp [crossingShift]
    · by_cases h₁ : j = l.length
      · subst h₁
        rw [hxy.unique j0]
        exact d0
      by_cases h₂ : j = l.length + 1
      · subst h₂
        rw [hxy.unique j1]
        exact d1
      · have hj := hxy.isPlace
        exact old (.inr j) (by simpa [IsPlace] using hj) (by simp [crossingShift, h₁, h₂])

theorem IsTraced.addCup {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([] ++ r))}
    (h : IsTraced L p P X) (hx : TracedSlice L ⟨l, .cup a, r⟩ P Q Y) :
    IsTraced L (p.addCup l r a) Q (X ++ Y) := by
  obtain ⟨hs, Pl, Pm, Pr, Ql, Qm, Qr, rfl, rfl, hl, hr, qa, qb, rfl, rfl, rfl, -, hq⟩ := hx
  change TracedStrands L l Pl Ql at hl
  change TracedStrands L r Pr Qr at hr
  obtain ⟨hPl, hQl⟩ := hl.length
  obtain ⟨hPr, hQr⟩ := hr.length
  have hnum' : (p.addCup l r a).1 = p.1 := by
    obtain ⟨c, sgn, n, σ⟩ := p
    rfl
  obtain ⟨hsig, hfree⟩ := signs_addCup l r a p
  rw [List.append_nil]
  set Q' := Ql ++ ([qa, qb] ++ Qr) with hQ'
  have hQ0 : Q'.getD l.length 0 = qa := by
    rw [hQ', getD_beside, if_neg (by omega), if_pos (by simp; omega), hQl, Nat.sub_self]
    rfl
  have hQ1 : Q'.getD (l.length + 1) 0 = qb := by
    rw [hQ', getD_beside, if_neg (by omega), if_pos (by simp; omega), hQl,
      Nat.add_sub_cancel_left]
    rfl
  have move : ∀ x, p.IsPlace x →
      placeOut (p.addCup l r a).signs (l ++ ([a, a.flip] ++ r)) (cupShift l.length x) =
        placeOut p.signs (l ++ ([] ++ r)) x ∧
      (placePoint Q' X (cupShift l.length x) = placePoint (Pl ++ ([] ++ Pr)) X x ∨
        L.IsSimplePoint (placePoint (Pl ++ ([] ++ Pr)) X x) ∧
          L.DirLeads (placeOut p.signs (l ++ ([] ++ r)) x) (placePoint Q' X (cupShift l.length x))
            (placePoint (Pl ++ ([] ++ Pr)) X x)) := by
    rintro (⟨c, q⟩ | j) hx
    · simp only [cupShift, Sum.map_inl, id_eq, placeOut, placePoint, hsig, true_or, and_self]
    · change j < (l ++ ([] ++ r)).length at hx
      have hj : j < l.length ∨ l.length ≤ j := lt_or_ge j l.length
      simp only [cupShift, Sum.map_inr, placeOut, placePoint]
      refine ⟨?_, ?_⟩
      · rcases hj with hj | hj
        · simp only [List.map_append, if_pos hj]
          rw [List.getD_append _ _ _ _ (by simpa using hj),
            List.getD_append _ _ _ _ (by simpa using hj)]
        · simp only [List.map_append, if_neg (not_lt.2 hj)]
          rw [List.getD_append_right _ _ _ _ (by simp; omega),
            List.getD_append_right _ _ _ _ (by simp; omega),
            List.getD_append_right _ _ _ _ (by simp; omega),
            List.getD_append_right _ _ _ _ (by simp)]
          simp [show j + 2 - l.length - 2 = j - l.length by omega]
      · have := moves_beside (Qm := [qa, qb]) (fun q hq => hs q (List.mem_append_left _ hq)) hl
          hr (mid := []) rfl (hj.imp _root_.id fun h' => ⟨by simpa using h', hx⟩)
        simpa [hQ'] using this
  refine ⟨hnum'.trans h.num, by
    simp [hQ', hQl, hQr], fun hex => hfree.trans (h.free hex), h.crossings,
    hsig ▸ h.sign, ?_⟩
  intro x' y' hxy
  have j0 := joins_addCup_new l r a p
  have tl : ((l ++ ([a, a.flip] ++ r)).map Prod.snd).getD l.length true = a.2 := by
    simp [List.getD_eq_getElem?_getD]
  have d0 : L.DirLeads (placeOut (p.addCup l r a).signs (l ++ ([a, a.flip] ++ r)) (.inr l.length))
      (placePoint Q' X (.inr l.length)) (placePoint Q' X (.inr (l.length + 1))) := by
    simp only [placeOut, placePoint, hQ0, hQ1, tl]
    exact hq.symm
  have old : ∀ x, p.IsPlace x → cupShift l.length x = x' →
      L.DirLeads (placeOut (p.addCup l r a).signs (l ++ ([a, a.flip] ++ r)) x')
        (placePoint Q' X x') (placePoint Q' X y') := by
    rintro x hx rfl
    obtain ⟨y, hy⟩ := hx.exists_joins
    rw [hxy.unique (joins_addCup l r a hy)]
    refine h.leads_of_shift _ hy (move x hx).1 fun z hz => ?_
    rcases hz with rfl | rfl
    exacts [(move z hx).2, (move z hy.symm.isPlace).2]
  have hpl := hxy.isPlace
  rcases x' with ⟨c, q⟩ | j
  · refine old (.inl (c, q)) ?_ rfl
    change c < p.1
    rw [← hnum']
    exact hpl
  · change j < (l ++ ([a, a.flip] ++ r)).length at hpl
    simp only [List.length_append, List.length_cons, List.length_nil] at hpl
    by_cases h₁ : j = l.length
    · subst h₁
      rw [hxy.unique j0]
      exact d0
    by_cases h₂ : j = l.length + 1
    · subst h₂
      rw [hxy.unique j0.symm, j0.placeOut_eq]
      exact d0.symm
    rcases (show j < l.length ∨ l.length + 2 ≤ j by omega) with hj | hj
    · exact old (.inr j) (by simp [IsPlace]; omega) (by simp [cupShift, hj])
    · refine old (.inr (j - 2)) (by simp [IsPlace]; omega) ?_
      simp [cupShift, show ¬ j - 2 < l.length by omega]
      omega

theorem IsTraced.addCap {p : PartialCode ([] : List (TangleEnd κ)) (l ++ ([a, a.flip] ++ r))}
    (h : IsTraced L p P X)
    (hx : TracedSlice L ⟨l, .cap a, r⟩ P Q Y) : IsTraced L (p.addCap l r a) Q (X ++ Y) := by
  obtain ⟨hs, Pl, Pm, Pr, Ql, Qm, Qr, rfl, rfl, hl, hr, pa, pb, rfl, rfl, rfl, -, hp⟩ := hx
  change TracedStrands L l Pl Ql at hl
  change TracedStrands L r Pr Qr at hr
  obtain ⟨hPl, hQl⟩ := hl.length
  obtain ⟨hPr, hQr⟩ := hr.length
  have hnum' : (p.addCap l r a).1 = p.1 := by
    obtain ⟨c, sgn, n, σ⟩ := p
    rfl
  have hsig := signs_addCap l r a p
  rw [List.append_nil]
  set P' := Pl ++ ([pa, pb] ++ Pr) with hP'
  set Q' := Ql ++ ([] ++ Qr) with hQ'
  have hP0 : P'.getD l.length 0 = pa := by
    rw [hP', getD_beside, if_neg (by omega), if_pos (by simp; omega), hPl, Nat.sub_self]
    rfl
  have hP1 : P'.getD (l.length + 1) 0 = pb := by
    rw [hP', getD_beside, if_neg (by omega), if_pos (by simp; omega), hPl, Nat.add_sub_cancel_left]
    rfl
  have hsim : ∀ q ∈ [pa, pb], L.IsSimplePoint q := fun q hq =>
    hs q (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hq)))
  have tl : ((l ++ ([a, a.flip] ++ r)).map Prod.snd).getD l.length true = a.2 ∧
      ((l ++ ([a, a.flip] ++ r)).map Prod.snd).getD (l.length + 1) true = !a.2 := by
    simp [List.getD_eq_getElem?_getD, TangleEnd.flip]
  -- the strand over the maximum
  have hcap : ∀ {x z : Place}, p.Joins x (.inr l.length) → p.Joins (.inr (l.length + 1)) z →
      L.DirLeads (placeOut p.signs (l ++ ([a, a.flip] ++ r)) x) (placePoint P' X x)
        (placePoint P' X z) := fun {x z} h₀ h₁ => by
    have e : placeOut p.signs (l ++ ([a, a.flip] ++ r)) x = a.2 := by
      have := h₀.placeOut_eq
      simp only [placeOut, tl.1] at this
      exact Bool.not_inj this.symm
    have d₀ := h.leads _ _ h₀
    have d₁ := h.leads _ _ h₁
    simp only [placeOut, tl.2, Bool.not_not, placePoint, hP1] at d₁
    simp only [placePoint, hP0] at d₀
    rw [e] at d₀ ⊢
    exact (d₀.trans hp (hsim pa (by simp))).trans d₁ (hsim pb (by simp))
  have nofree : (∀ i, ∃ u, L.IsDoublePoint (i, u)) →
      ¬ p.Joins (.inr l.length) (.inr (l.length + 1)) := fun hex h₀ => by
    have d := h.leads _ _ h₀
    simp only [placeOut, tl.1, placePoint, hP0, hP1] at d
    have hpa : L.IsSimplePoint pa := hsim pa (by simp)
    have hpb : L.IsSimplePoint pb := hsim pb (by simp)
    obtain ⟨i, hi⟩ : ∃ i, ∀ u, ¬ L.IsDoublePoint (i, u) := by
      cases ha : a.2 <;> rw [ha] at d hp
      · exact Link.Leads.exists_of_loop (Link.Leads.trans (q := pa) hp d hpa) hpb
      · exact Link.Leads.exists_of_loop (Link.Leads.trans (q := pb) hp d hpb) hpa
    obtain ⟨u, hu⟩ := hex i
    exact hi u hu
  obtain ⟨y₀, hy₀⟩ := (show p.IsPlace (.inr l.length) by simp [IsPlace]).exists_joins
  have hy₀l : y₀ ≠ .inr l.length := fun e => by
    have := hy₀.placeOut_eq
    rw [e] at this
    cases placeOut p.signs (l ++ ([a, a.flip] ++ r)) (.inr l.length) <;> simp at this
  have move : ∀ x, p.IsPlace x → x ≠ .inr l.length → x ≠ .inr (l.length + 1) →
      placeOut (p.addCap l r a).signs (l ++ ([] ++ r)) (capShift l.length x) =
        placeOut p.signs (l ++ ([a, a.flip] ++ r)) x ∧
      (placePoint Q' X (capShift l.length x) = placePoint P' X x ∨
        L.IsSimplePoint (placePoint P' X x) ∧
          L.DirLeads (placeOut p.signs (l ++ ([a, a.flip] ++ r)) x)
            (placePoint Q' X (capShift l.length x)) (placePoint P' X x)) := by
    rintro (⟨c, q⟩ | j) hx h₁ h₂
    · simp only [capShift, Sum.map_inl, id_eq, placeOut, placePoint, hsig, true_or, and_self]
    · change j < (l ++ ([a, a.flip] ++ r)).length at hx
      simp only [ne_eq, Sum.inr.injEq] at h₁ h₂
      have hj : j < l.length ∨ l.length + 2 ≤ j := by omega
      simp only [capShift, Sum.map_inr, placeOut, placePoint]
      refine ⟨?_, ?_⟩
      · rcases hj with hj | hj
        · simp only [List.map_append, if_pos hj]
          rw [List.getD_append _ _ _ _ (by simpa using hj),
            List.getD_append _ _ _ _ (by simpa using hj)]
        · simp only [List.map_append, if_neg (show ¬ j < l.length by omega)]
          rw [List.getD_append_right _ _ _ _ (by simp; omega),
            List.getD_append_right _ _ _ _ (by simp),
            List.getD_append_right _ _ _ _ (by simp; omega),
            List.getD_append_right _ _ _ _ (by simp; omega)]
          simp [show j - 2 - l.length = j - l.length - 2 by omega]
      · have := moves_beside (Qm := []) (fun q hq => hs q (List.mem_append_left _ hq)) hl hr
          (mid := [a, a.flip]) rfl (hj.imp _root_.id fun h' => ⟨h', hx⟩)
        simpa [hQ', hP'] using this
  refine ⟨hnum'.trans h.num, by simp [hQ', hQl, hQr],
    fun hex => (numFree_addCap_of_joins_ne l r a hy₀ hy₀l
      fun e => nofree hex (e ▸ hy₀)).trans (h.free hex), h.crossings,
    hsig ▸ h.sign, ?_⟩
  intro x' y' hxy
  obtain ⟨x, hx, hxl, hxr, rfl⟩ : ∃ x, p.IsPlace x ∧ x ≠ .inr l.length ∧
      x ≠ .inr (l.length + 1) ∧ capShift l.length x = x' := by
    have hpl := hxy.isPlace
    rcases x' with ⟨c, q⟩ | j
    · refine ⟨.inl (c, q), ?_, by simp, by simp, rfl⟩
      change c < p.1
      rw [← hnum']
      exact hpl
    · change j < (l ++ ([] ++ r)).length at hpl
      simp only [List.length_append, List.length_nil] at hpl
      refine ⟨.inr (if j < l.length then j else j + 2), ?_, ?_, ?_, ?_⟩
      · simp only [IsPlace, List.length_append, List.length_cons, List.length_nil]
        split_ifs <;> omega
      · simp only [ne_eq, Sum.inr.injEq]
        split_ifs <;> omega
      · simp only [ne_eq, Sum.inr.injEq]
        split_ifs <;> omega
      · simp only [capShift, Sum.map_inr, Sum.inr.injEq]
        split_ifs <;> omega
  obtain ⟨y, hy⟩ := hx.exists_joins
  -- the partner below, possibly over the maximum
  obtain ⟨z, hzl, hzr, hjoin, hlead, hz, hflip⟩ : ∃ z, z ≠ .inr l.length ∧
      z ≠ .inr (l.length + 1) ∧
      (p.addCap l r a).Joins (capShift l.length x) (capShift l.length z) ∧
      L.DirLeads (placeOut p.signs (l ++ ([a, a.flip] ++ r)) x) (placePoint P' X x)
        (placePoint P' X z) ∧ p.IsPlace z ∧
      placeOut p.signs (l ++ ([a, a.flip] ++ r)) z =
        !placeOut p.signs (l ++ ([a, a.flip] ++ r)) x := by
    obtain ⟨y₁, hy₁⟩ := (show p.IsPlace (.inr (l.length + 1)) by simp [IsPlace]).exists_joins
    have hy₁r : y₁ ≠ .inr (l.length + 1) := fun e => by
      have := hy₁.placeOut_eq
      rw [e] at this
      cases placeOut p.signs (l ++ ([a, a.flip] ++ r)) (.inr (l.length + 1)) <;> simp at this
    have ol : placeOut p.signs (l ++ ([a, a.flip] ++ r)) (.inr l.length) = !a.2 := by
      simp only [placeOut, tl.1]
    have or' : placeOut p.signs (l ++ ([a, a.flip] ++ r)) (.inr (l.length + 1)) = a.2 := by
      simp only [placeOut, tl.2, Bool.not_not]
    have e₀ := hy₀.placeOut_eq
    have e₁ := hy₁.placeOut_eq
    rw [ol, Bool.not_not] at e₀
    rw [or'] at e₁
    by_cases hyl : y = .inr l.length
    · subst hyl
      obtain rfl := hy₀.unique hy.symm
      have hy₁l : y₁ ≠ .inr l.length := fun e => hxr ((e ▸ hy₁).symm.unique hy.symm).symm
      refine ⟨y₁, hy₁l, hy₁r, joins_addCap_of_bridge l r a hy hy₁ hxl hxr hy₁l hy₁r,
        hcap hy hy₁, hy₁.symm.isPlace, ?_⟩
      rw [e₁, ← ol]
      exact hy.placeOut_eq
    by_cases hyr : y = .inr (l.length + 1)
    · subst hyr
      obtain rfl := hy₁.unique hy.symm
      have hy₀r : y₀ ≠ .inr (l.length + 1) := fun e => hxl ((e ▸ hy₀).symm.unique hy.symm).symm
      refine ⟨y₀, hy₀l, hy₀r,
        (joins_addCap_of_bridge l r a hy₀.symm hy.symm hy₀l hy₀r hxl hxr).symm, ?_,
        hy₀.symm.isPlace, ?_⟩
      · have := (hcap hy₀.symm hy.symm).symm
        rw [e₀] at this
        rw [e₁]
        simpa using this
      · rw [e₀, e₁]
        simp
    · exact ⟨y, hyl, hyr, joins_addCap_of_kept l r a hy hxl hxr hyl hyr, h.leads _ _ hy,
        hy.symm.isPlace, hy.placeOut_eq⟩
  rw [hxy.unique hjoin, (move x hx hxl hxr).1]
  refine dirLeads_of_moves (move x hx hxl hxr).2 hlead ?_
  rw [← hflip]
  exact (move z hz hzl hzr).2

/-- Along a traced word the code below each line is traced. -/
theorem Traced.isTraced :
    ∀ {w : List (Slice κ (NoCoupon κ))} {t u : List (TangleEnd κ)} {P Q : List E}
      {X Y : List (E × E)} {p : PartialCode ([] : List (TangleEnd κ)) t} (hw : IsPath t w u),
      IsTraced L p P X → Traced L w P Q Y → IsTraced L (PartialCode.addWord w hw p) Q (X ++ Y)
  | [], t, u, P, Q, X, Y, p, hw, h, hT => by
    cases hw
    cases hT
    rw [List.append_nil]
    exact h
  | x :: w, t, u, P, Q, X, Y, p, hw, h, hT => by
    obtain ⟨h₁, h₂⟩ := hw
    cases hT with
    | cons hx hT =>
      rw [← List.append_assoc]
      subst h₁
      refine Traced.isTraced (p := PartialCode.addSlice x p) h₂ ?_ hT
      obtain ⟨l, g, r⟩ := x
      cases g with
      | crossing a b o => exact h.addCrossing hx
      | cup a => exact h.addCup hx
      | cap a => exact h.addCap hx
      | coupon box => exact nomatch box

/-- A closed word traced along a link has a code whose crossings are placed on the link at the
points of the trace, and it is a diagram of the link when the shadow is immersed, the crossings lie
over distinct points of the plane and are all the double points, and either each component has one
or the word has as many components as the link. -/
theorem Traced.exists_isProjectionVia (d : SlicedTangle κ (NoCoupon κ) [] [])
    (hT : Traced L d.slices [] [] X) (himm : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (hnodup : (X.map fun x => groundPoint x.1).Nodup)
    (hcover : ∀ i u, L.IsDoublePoint (i, u) → ∃ x ∈ X, L.curve i u = x.1 ∨ L.curve i u = x.2)
    (hcount : (∀ i, ∃ u, L.IsDoublePoint (i, u)) ∨
      d.linkDiagram.numComponents = L.numComponents) :
    L.IsGeneric ∧ ∃ strand, d.linkDiagram.IsProjectionVia L strand ∧ ∀ c b,
      L.curve (strand (c, b)).1 (strand (c, b)).2 =
        if b then (X.getD c.1 0).1 else (X.getD c.1 0).2 := by
  have h₀ : IsTraced L (PartialCode.initial ([] : List (TangleEnd κ))) [] [] :=
    ⟨rfl, rfl, fun _ => rfl, fun x hx => absurd hx List.not_mem_nil,
      fun c hc => absurd hc (by simp),
      fun x y hxy => by
        obtain ⟨a, -, -⟩ := hxy
        rcases a with c | i | i
        exacts [c.1.elim0, i.elim0, i.elim0]⟩
  have h := Traced.isTraced d.isPath h₀ hT
  rw [List.nil_append] at h
  suffices key : ∀ V : VirtualTangleDiagram _, V = d.code →
      L.IsGeneric ∧ ∃ strand, V.toLinkDiagram.IsProjectionVia L strand ∧ ∀ c b,
        L.curve (strand (c, b)).1 (strand (c, b)).2 =
          if b then (X.getD c.1 0).1 else (X.getD c.1 0).2 from key _ rfl
  intro V hV
  have hcount' : (∀ i, ∃ u, L.IsDoublePoint (i, u)) ∨
      V.toLinkDiagram.numComponents = L.numComponents := hV ▸ hcount
  unfold code at hV
  split at hV
  rename_i c sgn m σ heq
  rw [heq] at h
  subst hV
  obtain ⟨hnum, -, hfree, hcross, hsign, hleads⟩ := h
  change c = X.length at hnum
  subst hnum
  -- a parameter of each visit
  let pt : Fin X.length × Bool → E := fun x => if x.2 then X[x.1].1 else X[x.1].2
  have hpt : ∀ x, ∃ i u, L.curve i u = pt x ∧ u ∈ Ico (0 : ℝ) 1 := by
    intro x
    have him : pt x ∈ L.image := by
      obtain ⟨h₁, h₂, -⟩ := hcross X[x.1] (List.getElem_mem _)
      simp only [pt]
      split <;> assumption
    obtain ⟨i, u, hu⟩ := mem_iUnion.1 him
    exact ⟨i, Int.fract u, by rw [← Int.self_sub_floor, sub_eq_add_neg, ← Int.cast_neg,
      L.curve_add_int, hu], Int.fract_nonneg _, Int.fract_lt_one _⟩
  choose ci cu hcu hmem using hpt
  let strand : Fin X.length × Bool → Fin L.numComponents × ℝ := fun x => (ci x, cu x)
  have hXc : ∀ c : Fin X.length, groundPoint X[c].1 = groundPoint X[c].2 ∧
      X[c].2 2 < X[c].1 2 := fun c =>
    (hcross X[c] (List.getElem_mem _)).2.2
  have hplane : ∀ x, L.shadow (ci x) (cu x) = groundPoint X[x.1].1 := fun x => by
    rw [← L.groundPoint_curve, hcu]
    simp only [pt]
    split
    · rfl
    · exact (hXc x.1).1.symm
  have hidx : ∀ x y : Fin X.length × Bool,
      groundPoint X[x.1].1 = groundPoint X[y.1].1 → x.1 = y.1 := fun x y e =>
    Fin.ext ((hnodup.getElem_inj_iff (hi := by simp) (hj := by simp)).1
      (by simpa using e))
  have hptinj : ∀ x y, pt x = pt y → x = y := fun x y e => by
    have hxy := hidx x y (by rw [← hplane, ← hplane, ← L.groundPoint_curve, ← L.groundPoint_curve,
      hcu, hcu, e])
    obtain ⟨c, b⟩ := x
    obtain ⟨c', b'⟩ := y
    cases hxy
    have := (hXc c).2
    cases b <;> cases b' <;> simp only [pt, Bool.false_eq_true, if_false, if_true] at e
    all_goals first | rfl | (rw [e] at this; exact absurd this (lt_irrefl _))
  have hsame : ∀ {p q : Fin L.numComponents × ℝ}, L.curve p.1 p.2 = L.curve q.1 q.2 →
      SameParam p q := fun e => by
    obtain ⟨h₁, k, hk⟩ := L.eq_imp _ _ _ _ e
    exact ⟨h₁, k, hk⟩
  have hlist : L.IsCrossingList strand := by
    refine ⟨fun c => (hplane (c, true)).trans (hplane (c, false)).symm, fun c => ?_,
      fun x y e => hptinj x y ?_, fun p q hpq hlt => ?_⟩
    · show L.curve (ci (c, false)) (cu (c, false)) 2 < L.curve (ci (c, true)) (cu (c, true)) 2
      rw [hcu, hcu]
      exact (hXc c).2
    · rw [← hcu, ← hcu]
      exact (L.curve_eq_of_sameParam e).symm
    · have hdouble : ∀ {p q : Fin L.numComponents × ℝ}, L.shadow p.1 p.2 = L.shadow q.1 q.2 →
          L.curve q.1 q.2 2 ≠ L.curve p.1 p.2 2 → ∃ c b, L.curve p.1 p.2 = pt (c, b) := by
        intro p q hpq hne
        have hd : L.IsDoublePoint (p.1, p.2) := by
          refine ⟨(q.1, Int.fract q.2), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, fun hsp => ?_,
            (L.shadow_eq_of_sameParam (L.sameParam_fract' q)).symm.trans hpq.symm⟩
          exact hne (congrArg (fun z : E => z 2)
            ((L.curve_eq_of_sameParam (L.sameParam_fract' q)).trans
              (L.curve_eq_of_sameParam (p := (q.1, Int.fract q.2)) (q := p) hsp).symm))
        obtain ⟨x, hx, hxe⟩ := hcover p.1 p.2 hd
        obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
        rcases hxe with e | e
        · exact ⟨⟨c, hc⟩, true, e⟩
        · exact ⟨⟨c, hc⟩, false, e⟩
      obtain ⟨c, b, hp⟩ := hdouble hpq hlt.ne
      obtain ⟨c', b', hq⟩ := hdouble hpq.symm hlt.ne'
      obtain rfl : c = c' := hidx (c, b) (c', b') (by
        rw [← hplane, ← hplane, ← L.groundPoint_curve, ← L.groundPoint_curve, hcu, hcu, ← hp, ← hq]
        exact hpq)
      refine ⟨c, ?_⟩
      rw [hp, hq] at hlt
      have := (hXc c).2
      cases b <;> cases b' <;> simp only [pt, Bool.false_eq_true, if_false, if_true] at hlt
      · exact absurd hlt (lt_irrefl _)
      · linarith
      · exact ⟨hsame ((hcu _).trans hp.symm), hsame ((hcu _).trans hq.symm)⟩
      · exact absurd hlt (lt_irrefl _)
  have hsign' : ∀ c : Fin X.length,
      if sgn c then 0 < Link.planeCross (deriv (L.shadow (ci (c, true))) (cu (c, true)))
          (deriv (L.shadow (ci (c, false))) (cu (c, false)))
      else Link.planeCross (deriv (L.shadow (ci (c, true))) (cu (c, true)))
          (deriv (L.shadow (ci (c, false))) (cu (c, false))) < 0 := fun c => by
    have := hsign c.1 c.2 _ _ _ _ ((hcu (c, true)).trans (by simp [pt]))
      ((hcu (c, false)).trans (by simp [pt]))
    simpa [signs] using this
  have hgen : L.IsGeneric := hlist.isGeneric himm fun c => by
    have := hsign' c
    split at this <;> [exact this.ne'; exact this.ne]
  refine ⟨hgen, strand, ?_, fun c b => (hcu (c, b)).trans ?_⟩
  swap
  · show (if b then X[c.1].1 else X[c.1].2) = _
    simp only [List.getD_eq_getElem X 0 c.2]
    rfl
  refine (fun h₁ h₂ h₃ h₄ h₅ => ⟨h₁, h₂, h₃, h₄, h₅ h₁ h₂ h₃ h₄⟩) ?_ ?_ ?_ ?_
    (fun h₁ h₂ h₃ h₄ => ?_)
  · intro x y e
    exact hptinj x y ((hcu x).symm.trans
      ((congrArg (fun z => L.curve z.1 z.2) e).trans (hcu y)))
  · intro p
    refine ⟨?_, fun ⟨hp, hd⟩ => ?_⟩
    · rintro ⟨x, rfl⟩
      refine ⟨hmem x, strand (x.1, !x.2), hmem _, fun hsp => ?_,
        (hplane _).trans (hplane x).symm⟩
      have := congrArg Prod.snd (hptinj _ _ ((hcu (x.1, !x.2)).symm.trans
        ((L.curve_eq_of_sameParam hsp).symm.trans (hcu x))))
      simp at this
    · obtain ⟨x, hx, hxe⟩ := hcover p.1 p.2 hd
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
      rcases hxe with e | e
      · exact ⟨(⟨c, hc⟩, true), L.eq_of_sameParam_of_mem (hmem _) hp (hsame ((hcu _).trans e.symm))⟩
      · exact ⟨(⟨c, hc⟩, false),
          L.eq_of_sameParam_of_mem (hmem _) hp (hsame ((hcu _).trans e.symm))⟩
  · intro (c : Fin X.length)
    refine ⟨hlist.shadow_eq c, hlist.height_lt c, ?_⟩
    have := hsign' c
    change sgn c = true ↔ 0 < Link.planeCross (deriv (L.shadow (ci (c, true))) (cu (c, true)))
      (deriv (L.shadow (ci (c, false))) (cu (c, false)))
    cases hc : sgn c <;> simp only [hc, Bool.false_eq_true, if_false, if_true] at this
    · exact iff_of_false Bool.false_ne_true (not_lt.2 this.le)
    · exact iff_of_true rfl this
  · intro (c : Fin X.length) b
    let q : Fin 4 := if b then (if sgn c then 1 else 3) else 2
    obtain ⟨y, hy⟩ : ∃ y, σ.1 (Sum.inl (c, q)) = y := ⟨_, rfl⟩
    rcases y with ⟨c', q'⟩ | y | y
    swap
    · exact y.elim0
    swap
    · exact y.elim0
    have hout := σ.2.2 (Sum.inl (c, q))
    rw [hy] at hout
    simp only [Sum.elim_inl, slotLeaves] at hout
    have hlead := hleads _ _ ⟨Sum.inl (c, q), rfl, congrArg place hy⟩
    simp only [place, placeOut, placePoint, signs, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, c.2, dite_true, Option.getD_some] at hlead
    have hq1 : ![false, sgn c, true, !sgn c] q = true := by
      simp only [q]
      cases sgn c <;> cases b <;> rfl
    have hq2 : slotIsUpper q = b := by
      simp only [q]
      cases sgn c <;> cases b <;> rfl
    have hq3 : q' = if slotIsUpper q' then (if sgn c' then 3 else 1) else 0 := by
      have key : ∀ (s : Bool) (r : Fin 4), ![false, s, true, !s] r = false →
          r = if slotIsUpper r then (if s then 3 else 1) else 0 := by decide
      rw [hq1] at hout
      exact key _ _ (by simpa using hout)
    refine ⟨c', slotIsUpper q', ?_, ?_⟩
    · change Equiv.sumEmpty _ (Fin 0)
        (Sum.map _root_.id (stripBoundaryEquiv 0 0) (σ.1 (Sum.inl (c, q)))) = _
      rw [hy]
      exact Prod.ext rfl hq3
    rw [hq1, hq2] at hlead
    obtain ⟨i, s, t, hst, hs, ht, hopen⟩ := (show L.Leads (pt (c, b)) (pt (c', slotIsUpper q')) by
      simpa [pt, Link.DirLeads] using hlead)
    obtain ⟨rfl, k, hk⟩ := L.eq_imp _ _ _ _ (hs.trans (hcu (c, b)).symm)
    obtain ⟨hcomp, k', hk'⟩ := L.eq_imp _ _ _ _ (ht.trans (hcu (c', slotIsUpper q')).symm)
    refine ⟨hcomp.symm, t - s, by linarith, ?_, ⟨k - k', ?_⟩, fun u hu => ?_⟩
    · by_contra hlt
      refine hopen (s + (1 : ℤ)) ⟨by simp, by push_cast; linarith⟩ ?_
      rw [L.isDoublePoint_iff_of_eq_add_int,
        show s = cu (c, b) + ((-k : ℤ) : ℝ) by push_cast; linarith,
        L.isDoublePoint_iff_of_eq_add_int]
      refine ⟨strand (c, !b), hmem _, fun hsp => ?_, (hplane _).trans (hplane (c, b)).symm⟩
      have := hptinj _ _ ((hcu (c, !b)).symm.trans
        ((L.curve_eq_of_sameParam hsp).symm.trans (hcu (c, b))))
      simp at this
    · show cu (c, b) + (t - s) = cu (c', slotIsUpper q') + ((k - k' : ℤ) : ℝ)
      push_cast
      linarith
    · change u ∈ Ioo (cu (c, b)) (cu (c, b) + (t - s)) at hu
      change ¬ L.IsDoublePoint (ci (c, b), u)
      rw [show u = (u - k) + ((k : ℤ) : ℝ) by ring, L.isDoublePoint_iff_of_eq_add_int]
      exact hopen _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rcases hcount' with hex | hn
    · show m = _
      rw [show m = 0 from hfree hex, eq_comm, Nat.card_eq_zero]
      refine .inl ⟨fun ⟨i, hi⟩ => ?_⟩
      obtain ⟨u, hu⟩ := hex i
      obtain ⟨x, hx, hxe⟩ := hcover i u hu
      obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem hx
      rcases hxe with e | e
      · exact hi (⟨c, hc⟩, true) (L.eq_imp _ _ _ _ ((hcu (⟨c, hc⟩, true)).trans e.symm)).1
      · exact hi (⟨c, hc⟩, false) (L.eq_imp _ _ _ _ ((hcu (⟨c, hc⟩, false)).trans e.symm)).1
    · exact LinkDiagram.numFreeCircles_eq_of_numComponents_eq hgen h₁ h₂ h₃ h₄ hn

/-- A closed word traced along a link is a diagram of the link, when the shadow is immersed, the
crossings lie over distinct points of the plane and are all the double points, and each component
has one. -/
theorem Traced.isProjectionOf (d : SlicedTangle κ (NoCoupon κ) [] [])
    (hT : Traced L d.slices [] [] X) (himm : ∀ i t, deriv (L.shadow i) t ≠ 0)
    (hnodup : (X.map fun x => groundPoint x.1).Nodup)
    (hcover : ∀ i u, L.IsDoublePoint (i, u) → ∃ x ∈ X, L.curve i u = x.1 ∨ L.curve i u = x.2)
    (hex : ∀ i, ∃ u, L.IsDoublePoint (i, u)) : d.linkDiagram.IsProjectionOf L :=
  let ⟨hL, strand, hV, _⟩ :=
    Traced.exists_isProjectionVia d hT himm hnodup hcover (.inl hex)
  ⟨hL, strand, hV⟩

end SlicedTangle

end Canon
