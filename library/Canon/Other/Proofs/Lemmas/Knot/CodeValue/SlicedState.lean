import Canon.Other.Proofs.Knot.Tangle.SlicedCode
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.ClosureValue
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.CrossingStep
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CupsSlide

/-!
# The state of the lower part of a sliced diagram

The code of the part of a closed sliced diagram below a line has the crossings and circles below
the line and pairs their slots and the places on the line. The part above the line is one further
vertex, turned round nested minima, whose slots are these places from right to left. The slots and
the circles below the line carry colours, the places on it the colours of the line.
-/

namespace Canon

open CodeValue

namespace LinkDiagram

/-- The code of crossings with given signs, each strand closed on itself, and some free circles:
only the crossings of its state matter. -/
def straightCode (c n : ℕ) (sign : Fin c → Bool) : LinkDiagram where
  numCrossings := c
  numFreeCircles := n
  edge := Function.Involutive.toPerm (fun x => (x.1, x.2 + 2)) fun x =>
    Prod.ext rfl (show x.2 + 2 + 2 = x.2 by generalize x.2 = q; revert q; decide)
  edge_edge x := Prod.ext rfl (by
    show x.2 + 2 + 2 = x.2
    generalize x.2 = q; revert q; decide)
  edge_ne x h := by
    have h₂ : x.2 + 2 = x.2 := congrArg Prod.snd h
    generalize x.2 = q at h₂; revert q; decide
  isPositive := sign
  edge_outgoing x := by
    obtain ⟨i, q⟩ := x
    show ![false, sign i, true, !sign i] (q + 2) = !(![false, sign i, true, !sign i] q)
    cases sign i <;> fin_cases q <;> rfl

end LinkDiagram

namespace SlicedTangle

variable {κ : Type}

/-- Colours for the slots of crossings with the given signs, constant along each strand through a
crossing, and a list of coloured free circles. -/
structure Crossings (κ : Type) {c : ℕ} (sign : Fin c → Bool) where
  /-- The colour of the edge at a slot. -/
  slot : Fin c × Fin 4 → κ
  slot_opposite : ∀ i q, slot (i, q + 2) = slot (i, q)
  /-- The colours of the free circles. -/
  circles : List κ

/-- The crossings as a code in which each strand is closed on itself. -/
def Crossings.code {c : ℕ} {sign : Fin c → Bool} (K : Crossings κ sign) : LinkDiagram :=
  LinkDiagram.straightCode c K.circles.length sign

instance {c : ℕ} {sign : Fin c → Bool} (K : Crossings κ sign) : K.code.Colouring κ where
  colour := K.slot
  colour_edge x := K.slot_opposite x.1 x.2
  colour_opposite x := K.slot_opposite x.1 x.2
  circleColour i := K.circles.get i

/-- A pairing that joins leaving places to arriving ones of their colours, as edges between
slots. -/
def Pairing.edges {X : Type} {out : X → Bool} (p : Pairing out) (col : X → κ)
    (h : ∀ x, col (p.1 x) = col x) : Edges fun x => ((col x, out x) : CodeValue.End κ) where
  partner := p.1
  partner_partner := p.2.1
  partner_ne x h := by simpa [h] using p.2.2 x
  flip x := by simp [TangleEnd.flip, p.2.2 x, h x]

/-- The slots of `c` crossings and the places on a line above an empty bottom line. -/
abbrev Place (c : ℕ) (t : List (CodeValue.End κ)) : Type :=
  (Fin c × Fin 4) ⊕ (Fin ([] : List (CodeValue.End κ)).length ⊕ Fin t.length)

variable {c : ℕ} {sign : Fin c → Bool} (K : Crossings κ sign) {t : List (CodeValue.End κ)}

/-- The colour at a slot or at a place of a line. -/
def placeColour (t : List (CodeValue.End κ)) (x : Place c t) : κ :=
  Sum.elim K.slot (Sum.elim (fun i => i.elim0) fun j => (t.get j).1) x

/-- The end at a slot or at a place: upwards where the strand leaves. -/
def placeEnd (t : List (CodeValue.End κ)) (x : Place c t) : CodeValue.End κ :=
  (placeColour K t x,
    Sum.elim (slotLeaves sign)
      (Sum.elim (fun i => !downwards ([] : List (CodeValue.End κ)) i) (downwards t)) x)

variable (c) in
/-- The places on a line, from right to left. -/
def lineSlots (t : List (CodeValue.End κ)) : List (Place c t) :=
  (List.finRange t.length).reverse.map fun j => Sum.inr (Sum.inr j)

/-- The ends at the places of a line, read from the right, are the dual ends. -/
theorem map_lineSlots (t : List (CodeValue.End κ)) :
    (lineSlots c t).map (placeEnd K t) = dualEnds t := by
  rw [lineSlots, List.map_map, List.map_reverse, dualEnds]
  refine congrArg List.reverse (List.ext_getElem (by simp) fun i hi hi' => ?_)
  simp [placeEnd, placeColour, downwards, TangleEnd.flip]

/-- The places of a line are all different. -/
theorem nodup_lineSlots (t : List (CodeValue.End κ)) : (lineSlots c t).Nodup :=
  (List.nodup_reverse.2 (List.nodup_finRange _)).map
    (Sum.inr_injective.comp Sum.inr_injective)

/-- The positions of a line in three parts are those of the parts, in their order. -/
theorem finRange_splitEquiv (l m r : List (CodeValue.End κ)) :
    List.finRange (l ++ (m ++ r)).length =
      (List.finRange l.length).map (fun i => (splitEquiv l m r).symm (.inl (.inl i))) ++
        ((List.finRange m.length).map (fun i => (splitEquiv l m r).symm (.inr i)) ++
          (List.finRange r.length).map fun i => (splitEquiv l m r).symm (.inl (.inr i))) := by
  refine List.map_injective_iff.2 Fin.val_injective ?_
  have key : ∀ (N : ℕ) (f : ℕ → ℕ), (List.finRange N).map (fun x : Fin N => f x.val) =
      (List.range N).map f := fun N f => by
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl
  simp [splitEquiv, List.map_map, Function.comp_def, List.map_coe_finRange_eq_range,
    List.range_add, key _ (l.length + ·), key _ fun x => l.length + (m.length + x)]

variable (c) in
/-- A place on a line in three parts. -/
def place (l m r : List (CodeValue.End κ)) (x : (Fin l.length ⊕ Fin r.length) ⊕ Fin m.length) :
    Place c (l ++ (m ++ r)) :=
  Sum.inr (Sum.inr ((splitEquiv l m r).symm x))

/-- The places of a line in three parts, from right to left. -/
theorem lineSlots_append (l m r : List (CodeValue.End κ)) :
    lineSlots c (l ++ (m ++ r)) =
      ((List.finRange r.length).reverse.map fun i => place c l m r (.inl (.inr i))) ++
        ((List.finRange m.length).reverse.map (fun i => place c l m r (.inr i)) ++
          (List.finRange l.length).reverse.map fun i => place c l m r (.inl (.inl i))) := by
  simp [lineSlots, finRange_splitEquiv, place, List.map_reverse, Function.comp_def]

/-- The end at a place of a line in three parts. -/
theorem placeEnd_place (l m r : List (CodeValue.End κ))
    (x : (Fin l.length ⊕ Fin r.length) ⊕ Fin m.length) :
    placeEnd K (l ++ (m ++ r)) (place c l m r x) =
      (Sum.elim (Sum.elim (fun i => (l.get i).1) fun i => (r.get i).1) (fun i => (m.get i).1) x,
        Sum.elim (Sum.elim (downwards l) (downwards r)) (downwards m) x) := by
  refine Prod.ext ?_ (downwards_splitEquiv l m r x)
  rcases x with (i | i) | i <;>
    simp [placeEnd, placeColour, place, splitEquiv, List.getElem_append]

/-- The ends at the places of the left part, read from the right. -/
theorem map_placeEnd_left (l m r : List (CodeValue.End κ)) :
    ((List.finRange l.length).reverse.map fun i => place c l m r (.inl (.inl i))).map
      (placeEnd K (l ++ (m ++ r))) = dualEnds l := by
  rw [← map_lineSlots K l, lineSlots, List.map_map, List.map_map]
  exact List.map_congr_left fun i _ => placeEnd_place K l m r (.inl (.inl i))

/-- The ends at the places of the right part, read from the right. -/
theorem map_placeEnd_right (l m r : List (CodeValue.End κ)) :
    ((List.finRange r.length).reverse.map fun i => place c l m r (.inl (.inr i))).map
      (placeEnd K (l ++ (m ++ r))) = dualEnds r := by
  rw [← map_lineSlots K r, lineSlots, List.map_map, List.map_map]
  exact List.map_congr_left fun i _ => placeEnd_place K l m r (.inl (.inr i))

/-- The part above a line as a vertex: turned round nested minima, its slots are the places of
the line from right to left. -/
def upperVertex (t : List (CodeValue.End κ)) (w : Word κ) (hw : IsPath t w []) :
    Vertex (placeEnd K t) where
  slots := lineSlots c t
  word := cupsWord (dualEnds t) ++ w.map (Slice.whisker · (dualEnds t) [])
  isPath := by
    rw [map_lineSlots]
    exact IsPath.append (by simpa using isPath_cupsWord (Coupon := NoCoupon κ) (dualEnds t))
      (by simpa using hw.whisker (dualEnds t) [])

/-- The crossings and circles below a line. -/
def lowerState (t : List (CodeValue.End κ)) : State (placeEnd K t) :=
  renameState (e := placeEnd K t) (f := K.code.slotEnd) Sum.inl (fun _ => rfl) K.code.codeState

/-- The slots below a line are those of the crossings. -/
theorem stateSlots_lowerState :
    stateSlots (lowerState K t) = (stateSlots K.code.codeState).map Sum.inl :=
  stateSlots_renameState _ _ _

/-- The places of a line and the slots below it are all different. -/
theorem nodup_upperVertex_lowerState (w : Word κ) (hw : IsPath t w []) :
    (stateSlots ((upperVertex K t w hw).cls ::ₘ lowerState K t)).Nodup := by
  rw [stateSlots_cons, stateSlots_lowerState]
  refine Multiset.nodup_add.2 ⟨Multiset.coe_nodup.2 (nodup_lineSlots t),
    (K.code.nodup_stateSlots_codeState).map Sum.inl_injective, ?_⟩
  refine Multiset.disjoint_left.2 fun {x} hx hx' => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 (Multiset.mem_coe.1 hx)
  obtain ⟨y, -, h⟩ := Multiset.mem_map.1 hx'
  cases h

/-- A renaming that fixes the slots of the crossings keeps the state below the line. -/
theorem renameState_lowerState {t' : List (CodeValue.End κ)} (φ : Place c t' → Place c t)
    (hφ : ∀ y, placeEnd K t (φ y) = placeEnd K t' y)
    (h : ∀ y, φ (Sum.inl y) = Sum.inl y) :
    renameState φ hφ (lowerState K t') = lowerState K t := by
  simp only [lowerState, renameState, Multiset.map_map]
  refine Multiset.map_congr rfl fun q _ => ?_
  induction q using Quotient.inductionOn with
  | h v =>
    exact Quotient.sound (.of_iso (.of_eq
      (List.map_map.trans (List.map_congr_left fun y _ => h y)) rfl))

/-- The crossings with one more free circle. -/
def Crossings.addCircle (k : κ) : Crossings κ sign where
  slot := K.slot
  slot_opposite := K.slot_opposite
  circles := k :: K.circles

/-- The free circles of a code are listed. -/
theorem Crossings.circleColours_code : K.code.circleColours = ↑K.circles := by
  refine (Fin.univ_val_map _).trans (congrArg Multiset.ofList ?_)
  exact List.ofFn_get K.circles

/-- A free circle is one more vertex of the state below the line. -/
theorem lowerState_addCircle (k : κ) :
    lowerState (K.addCircle k) t =
      ((K.code.circleVertex k).rename (e := placeEnd K t) Sum.inl fun _ => rfl).cls ::ₘ
        lowerState K t := by
  simp only [lowerState, renameState, LinkDiagram.codeState, Crossings.circleColours_code,
    Multiset.map_add, Multiset.map_coe]
  rw [show (K.addCircle k).circles = k :: K.circles from rfl, List.map_cons, List.map_cons,
    ← Multiset.cons_coe, Multiset.add_cons]
  rfl

/-- The word of an elementary tangle turned above the part of the diagram over it. -/
theorem plainIsotopic_upperWord {s t : List (CodeValue.End κ)} {x y : Slice κ (NoCoupon κ)}
    {w : Word κ} (hy : y.src = dualEnds t) (hy' : y.tgt = dualEnds s) (hw : IsPath t w [])
    (h : WordIsotopic [] (dualEnds s ++ t) (cupsWord (dualEnds t) ++ [y.whisker [] t])
      (cupsWord (dualEnds s) ++ [x.whisker (dualEnds s) []])) :
    PlainIsotopic [] (dualEnds s)
      ((cupsWord (dualEnds t) ++ w.map (Slice.whisker · (dualEnds t) [])) ++ [y])
      (cupsWord (dualEnds s) ++ (x :: w).map (Slice.whisker · (dualEnds s) [])) := by
  have hp : IsPath (dualEnds t) [y] (dualEnds s) := ⟨hy, hy'⟩
  have hc : IsPath (Coupon := NoCoupon κ) [] (cupsWord (dualEnds t)) (dualEnds t ++ t) := by
    simpa using isPath_cupsWord (Coupon := NoCoupon κ) (dualEnds t)
  have h₁ := ((wordIsotopic_comm hp hw []).symm.cast (s' := dualEnds t ++ t)
    (t' := dualEnds s) (by simp) (by simp)).appendLeft hc
  have h₂ := h.appendRight (v := w.map (Slice.whisker · (dualEnds s) [])) (u := dualEnds s)
    (by simpa using hw.whisker (dualEnds s) [])
  simp only [List.map_cons, List.map_nil, List.nil_append, List.append_nil, Slice.whisker_nil,
    List.append_assoc, List.cons_append] at h₁ h₂
  simp only [List.map_cons, List.append_assoc]
  exact (h₁.trans h₂).plain

end SlicedTangle

end Canon
