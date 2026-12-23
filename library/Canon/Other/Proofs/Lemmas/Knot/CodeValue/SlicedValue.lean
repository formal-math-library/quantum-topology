import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.SlicedState

/-!
# The value of the diagram of a sliced word

Contracting the code of a closed sliced diagram along its lines, from the bottom to the top, gives
back its word of slices up to plane isotopy and Turaev moves. The colours of the word colour the
code, and this holds with the colours.

## Main results

* `Canon.SlicedTangle.exists_colouredValue`
* `Canon.SlicedTangle.exists_hasValue_linkDiagram`
-/

namespace Canon

open CodeValue

namespace SlicedTangle

variable {κ : Type} {c n : ℕ} {sign : Fin c → Bool}

/-- The pairing of the places below a line joins places of one colour. -/
def IsColouring (K : Crossings κ sign) {t : List (CodeValue.End κ)}
    (σ : Pairing (Sum.elim (slotLeaves sign) (Sum.elim
      (fun i => !downwards ([] : List (CodeValue.End κ)) i) (downwards t)))) : Prop :=
  ∀ x, placeColour K t (σ.1 x) = placeColour K t x

/-- The colour is one of a slot, of a point of the line or of a free circle. -/
def HasColour (K : Crossings κ sign) (t : List (CodeValue.End κ)) (k : κ) : Prop :=
  (∃ y, placeColour K t y = k) ∨ k ∈ K.circles

/-- The crossings with a crossing of the ends `a` and `b` on top. -/
def Crossings.addCrossing (K : Crossings κ sign) (a b : CodeValue.End κ) (o : Bool) :
    Crossings κ (Fin.snoc sign (crossingIsPositive a b o) : Fin (c + 1) → Bool) where
  slot x := Fin.lastCases (![b.1, a.1, b.1, a.1] (x.2 + firstSlot a b o))
    (fun i => K.slot (i, x.2)) x.1
  slot_opposite i q := by
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      rw [add_right_comm]
      generalize q + firstSlot a b o = p
      fin_cases p <;> rfl
    | cast i =>
      simp only [Fin.lastCases_castSucc]
      exact K.slot_opposite i q
  circles := K.circles

/-- A place of a line split in three, as a member of the split sum. -/
theorem sideEquiv_place (l m r : List (CodeValue.End κ))
    (x : (Fin l.length ⊕ Fin r.length) ⊕ Fin m.length) :
    sideEquiv l m r (place c l m r x) = Sum.map (fun z => Sum.inr (Sum.inr z)) _root_.id x := by
  rcases x with (x | x) | x <;> simp [sideEquiv, place]

/-- The place that a member of a split line names. -/
theorem sideEquiv_symm_map (l m r : List (CodeValue.End κ))
    (x : (Fin l.length ⊕ Fin r.length) ⊕ Fin m.length) :
    (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (CodeValue.End κ)).length) l m r).symm
      (Sum.map (fun z => Sum.inr (Sum.inr z)) _root_.id x) = place c l m r x := by
  rw [Equiv.symm_apply_eq, sideEquiv_place]

/-- Splitting a line leaves the slots of the crossings alone. -/
theorem sideEquiv_slot (l m r : List (CodeValue.End κ)) (y : Fin c × Fin 4) :
    sideEquiv (B := Fin ([] : List (CodeValue.End κ)).length) l m r (Sum.inl y) =
      Sum.inl (Sum.inl y) := by
  simp [sideEquiv]

/-- Joining a split line leaves the slots of the crossings alone. -/
theorem sideEquiv_symm_slot (l m r : List (CodeValue.End κ)) (y : Fin c × Fin 4) :
    (sideEquiv (B := Fin ([] : List (CodeValue.End κ)).length) l m r).symm (Sum.inl (Sum.inl y)) =
      Sum.inl y := by
  rw [Equiv.symm_apply_eq, sideEquiv_slot]

/-- The value is kept when a crossing passes from above the line to below it. -/
theorem value_addCrossing {l r : List (CodeValue.End κ)} {a b : CodeValue.End κ} {o : Bool}
    (σ : Pairing (Sum.elim (slotLeaves sign) (Sum.elim
      (fun i => !downwards ([] : List (CodeValue.End κ)) i) (downwards (l ++ ([a, b] ++ r))))))
    {K : Crossings κ sign} (hK : IsColouring K σ)
    {w : Word κ} (hw : IsPath (l ++ ([b, a] ++ r)) w [])
    (hx : IsPath (l ++ ([a, b] ++ r)) (⟨l, .crossing a b o, r⟩ :: w) []) {v : Word κ}
    (hv : Value (e := placeEnd K (l ++ ([a, b] ++ r))) (σ.edges _ hK)
      ((upperVertex K _ (⟨l, .crossing a b o, r⟩ :: w) hx).cls ::ₘ
        lowerState K (l ++ ([a, b] ++ r))) v) :
    (∀ k, HasColour K (l ++ ([a, b] ++ r)) k →
      HasColour (K.addCrossing a b o) (l ++ ([b, a] ++ r)) k) ∧
    ∃ hK' : IsColouring (K.addCrossing a b o)
        (PartialCode.addCrossing l r a b o ⟨c, sign, n, σ⟩).2.2.2,
      Value (e := placeEnd (K.addCrossing a b o) (l ++ ([b, a] ++ r)))
        ((PartialCode.addCrossing l r a b o ⟨c, sign, n, σ⟩).2.2.2.edges _ hK')
        ((upperVertex (K.addCrossing a b o) _ w hw).cls ::ₘ
          lowerState (K.addCrossing a b o) (l ++ ([b, a] ++ r))) v := by
  set k := firstSlot a b o with hk
  set sign' : Fin (c + 1) → Bool := Fin.snoc sign (crossingIsPositive a b o) with hsign
  let K' := K.addCrossing a b o
  let e' := (sideEquiv (A := Fin (c + 1) × Fin 4) (B := Fin ([] : List (CodeValue.End κ)).length)
    l [b, a] r).trans (crossingEquiv k)
  let φ : Place c (l ++ ([a, b] ++ r)) → Place (c + 1) (l ++ ([b, a] ++ r)) := fun y =>
    e'.symm (Sum.inl (sideEquiv l [a, b] r y))
  have φslot : ∀ i q, φ (Sum.inl (i, q)) = Sum.inl (i.castSucc, q) := fun i q => by
    simp only [φ, e', sideEquiv_slot, Equiv.symm_trans_apply]
    exact sideEquiv_symm_slot l [b, a] r (i.castSucc, q)
  have φside : ∀ z, φ (place c l [a, b] r (Sum.inl z)) = place (c + 1) l [b, a] r (Sum.inl z) :=
    fun z => by
      simp only [φ, e', sideEquiv_place, Equiv.symm_trans_apply]
      exact sideEquiv_symm_map l [b, a] r (Sum.inl z)
  have φmid : ∀ j : Fin 2, φ (place c l [a, b] r (Sum.inr j)) =
      Sum.inl (Fin.last c, ![3, 0] j - k) := fun j => by
    simp only [φ, e', sideEquiv_place, Equiv.symm_trans_apply]
    exact sideEquiv_symm_slot l [b, a] r (Fin.last c, ![3, 0] j - k)
  have hleaves : ∀ q, placeEnd K' (l ++ ([b, a] ++ r)) (Sum.inl (Fin.last c, q)) =
      (![b.1, a.1, b.1, a.1] (q + k), leavesAt a b (q + k)) := fun q => by
    rw [hk, ← slotLeaves_crossing a b o q]
    simp [placeEnd, placeColour, Crossings.addCrossing, slotLeaves, K']
  have hφ : ∀ y, placeEnd K' (l ++ ([b, a] ++ r)) (φ y) =
      placeEnd K (l ++ ([a, b] ++ r)) y := by
    intro y
    obtain ⟨z, rfl⟩ := (sideEquiv l [a, b] r).symm.surjective y
    rcases z with (⟨i, q⟩ | x | x) | j
    · rw [sideEquiv_symm_slot, φslot]
      simp [placeEnd, placeColour, Crossings.addCrossing, slotLeaves, K']
    · exact x.elim0
    · rw [show (Sum.inl (Sum.inr (Sum.inr x)) : (_ ⊕ _) ⊕ Fin [a, b].length) =
        Sum.map (fun z => Sum.inr (Sum.inr z)) _root_.id (Sum.inl x) from rfl, sideEquiv_symm_map,
        φside, placeEnd_place, placeEnd_place]
      rfl
    · rw [show (sideEquiv l [a, b] r).symm (Sum.inr j) = place c l [a, b] r (Sum.inr j) from
        sideEquiv_symm_map l [a, b] r (Sum.inr j), φmid, hleaves, placeEnd_place]
      generalize k = k'
      fin_cases j <;> fin_cases k' <;> simp [leavesAt, downwards]
  have hcol : ∀ y, placeColour K' (l ++ ([b, a] ++ r)) (φ y) =
      placeColour K (l ++ ([a, b] ++ r)) y := fun y => congrArg Prod.fst (hφ y)
  have hK' : IsColouring K' (PartialCode.addCrossing l r a b o ⟨c, sign, n, σ⟩).2.2.2 := by
    intro y
    obtain ⟨z, rfl⟩ := e'.symm.surjective y
    rcases z with z | z
    · obtain ⟨y, rfl⟩ := (sideEquiv l [a, b] r).surjective z
      refine (congrArg (placeColour K' _) (?_ : _ = φ (σ.1 y))).trans
        ((hcol _).trans ((hK y).trans (hcol y).symm))
      show e'.symm (Equiv.sumCongr _ _ (e' (e'.symm _))) = _
      rw [Equiv.apply_symm_apply]
      show e'.symm (Sum.inl (sideEquiv l [a, b] r (σ.1 ((sideEquiv l [a, b] r).symm
        (sideEquiv l [a, b] r y))))) = _
      rw [Equiv.symm_apply_apply]
    · have h₁ : ∀ j : Fin 2, e'.symm (Sum.inr (Sum.inl j)) =
          Sum.inl (Fin.last c, ![2, 1] j - k) := fun j =>
        sideEquiv_symm_slot l [b, a] r _
      have h₂ : ∀ j : Fin 2, e'.symm (Sum.inr (Sum.inr j)) =
          place (c + 1) l [b, a] r (Sum.inr j) := fun j =>
        sideEquiv_symm_map l [b, a] r (Sum.inr j)
      have h₃ : ∀ j : Fin 2, placeColour K' _ (e'.symm (Sum.inr (Sum.inl j))) =
          placeColour K' _ (e'.symm (Sum.inr (Sum.inr j))) := fun j => by
        rw [h₁, h₂]
        refine (congrArg Prod.fst (hleaves _)).trans
          (Eq.trans ?_ (congrArg Prod.fst (placeEnd_place K' l [b, a] r (Sum.inr j))).symm)
        have hjk : ∀ p q : Fin 4, p - q + q = p := by decide
        rw [hjk]
        fin_cases j <;> rfl
      rcases z with j | j
      · refine (congrArg (placeColour K' _) (?_ : _ = e'.symm (Sum.inr (Sum.inr j)))).trans
          (h₃ j).symm
        show e'.symm (Equiv.sumCongr _ _ (e' (e'.symm _))) = _
        rw [Equiv.apply_symm_apply]
        rfl
      · refine (congrArg (placeColour K' _) (?_ : _ = e'.symm (Sum.inr (Sum.inl j)))).trans (h₃ j)
        show e'.symm (Equiv.sumCongr _ _ (e' (e'.symm _))) = _
        rw [Equiv.apply_symm_apply]
        rfl
  let G : Edges (placeEnd K' (l ++ ([b, a] ++ r))) :=
    (PartialCode.addCrossing l r a b o ⟨c, sign, n, σ⟩).2.2.2.edges _ hK'
  refine ⟨fun q hq => hq.imp (fun ⟨y, hy⟩ => ⟨φ y, (hcol y).trans hy⟩) _root_.id, hK', ?_⟩
  have hG : ∀ y, G.partner (φ y) = φ ((σ.edges _ hK).partner y) := fun y => by
    simp [G, φ, e', k, PartialCode.addCrossing, Pairing.edges, Pairing.relabel, Pairing.sum]
  have hup : ∀ j : Fin 2, G.partner (place (c + 1) l [b, a] r (Sum.inr j)) =
      Sum.inl (Fin.last c, ![2, 1] j - k) := fun j => by
    simp only [G, PartialCode.addCrossing, Pairing.edges, Pairing.relabel, Equiv.trans_apply,
      sideEquiv_place]
    exact sideEquiv_symm_slot l [b, a] r (Fin.last c, ![2, 1] j - k)
  -- the crossing seen from its upper right slot
  let E := K'.code
  let C : Vertex (placeEnd K' (l ++ ([b, a] ++ r))) :=
    (E.slotVertex (Fin.last c) (1 - k)).rename Sum.inl fun _ => rfl
  have hlow : lowerState K' (l ++ ([b, a] ++ r)) =
      C.cls ::ₘ renameState φ hφ (lowerState K (l ++ ([a, b] ++ r))) := by
    have hcirc : E.circleColours = K.code.circleColours := by
      rw [Crossings.circleColours_code, Crossings.circleColours_code]
      rfl
    have hlist : E.codeState = (E.crossingVertex (Fin.last c)).cls ::ₘ
        (↑((List.finRange c).map fun i => (E.crossingVertex i.castSucc).cls) +
          E.circleColours.map fun q => (E.circleVertex q).cls) := by
      show ((↑((List.finRange (c + 1)).map fun i => (E.crossingVertex i).cls) : State E.slotEnd) +
        E.circleColours.map fun q => (E.circleVertex q).cls) = _
      rw [← Multiset.cons_add, Multiset.cons_coe]
      refine congrArg (· + _) (Multiset.coe_eq_coe.2 ?_)
      rw [List.finRange_succ_last]
      exact ((List.perm_append_singleton _ _).map _).trans
        (List.Perm.of_eq (congrArg (fun L => (E.crossingVertex (Fin.last c)).cls :: L)
          List.map_map))
    have hC : C.cls = renameClass (e := placeEnd K' (l ++ ([b, a] ++ r))) Sum.inl
        (fun _ => rfl) (E.crossingVertex (Fin.last c)).cls := by
      rw [E.cls_crossingVertex (Fin.last c) (1 - k)]
      rfl
    show renameState _ _ E.codeState = _
    rw [hlist, renameState]
    refine (Multiset.map_cons _ _ _).trans (congrArg₂ (· ::ₘ ·) hC.symm ?_)
    simp only [lowerState, renameState, LinkDiagram.codeState, hcirc, Multiset.map_add,
      Multiset.map_coe, List.map_map, Multiset.map_map]
    refine congrArg₂ (· + ·) (congrArg Multiset.ofList (List.map_congr_left fun i _ => ?_))
      (Multiset.map_congr rfl fun q _ => ?_)
    · refine Quotient.sound (.of_iso (.of_eq ?_ ?_))
      · cases h : sign i <;>
          simp [E, K', Crossings.code, Vertex.rename, LinkDiagram.crossingVertex,
            LinkDiagram.crossingSlots, LinkDiagram.straightCode, h, φslot]
      · simp [E, K', Crossings.code, Vertex.rename, LinkDiagram.crossingVertex,
          LinkDiagram.straightCode, LinkDiagram.leftColour, LinkDiagram.rightColour,
          LinkDiagram.colour, LinkDiagram.Colouring.colour, Crossings.addCrossing]
        exact ⟨rfl, rfl⟩
    · exact Quotient.sound (.of_iso (.of_eq rfl rfl))
  set R' := (List.finRange r.length).reverse.map
    fun i => place (c + 1) l [b, a] r (Sum.inl (Sum.inr i))
  set L' := (List.finRange l.length).reverse.map
    fun i => place (c + 1) l [b, a] r (Sum.inl (Sum.inl i))
  set pa := place (c + 1) l [b, a] r (Sum.inr (1 : Fin 2))
  set pb := place (c + 1) l [b, a] r (Sum.inr (0 : Fin 2))
  have hU : (upperVertex K' _ w hw).slots = R' ++ pa :: pb :: L' :=
    lineSlots_append l [b, a] r
  have ha : placeEnd K' _ pa = a.flip := placeEnd_place K' l [b, a] r (Sum.inr (1 : Fin 2))
  have hb : placeEnd K' _ pb = b.flip := placeEnd_place K' l [b, a] r (Sum.inr (0 : Fin 2))
  have hk' : ∀ j : Fin 4, 1 - j + 3 = 0 - j ∧ 1 - j + 2 = 3 - j ∧ 1 - j + 1 = 2 - j ∧
      1 - j + j = 1 ∧ 0 - j + j = 0 := by decide
  obtain ⟨k₁, k₂, k₃, k₄, k₅⟩ := hk' k
  have hC : C.slots = [G.partner pa, Sum.inl (Fin.last c, 0 - k), Sum.inl (Fin.last c, 3 - k),
      G.partner pb] := by
    rw [hup 1, hup 0]
    show List.map Sum.inl [(Fin.last c, 1 - k), (Fin.last c, 1 - k + 3), (Fin.last c, 1 - k + 2),
      (Fin.last c, 1 - k + 1)] = _
    rw [k₁, k₂, k₃]
    rfl
  have hpar : (((1 - k : Fin 4) : ℕ) % 2 == 0) = !o := by
    have key : ∀ x y o : Bool, ((((1 : Fin 4) - firstSlot (((), x) : CodeValue.End) ((), y) o :
        Fin 4) : ℕ) % 2 == 0) = !o := by decide
    exact key a.2 b.2 o
  have hCw : C.word = crossingWord (placeEnd K' _ pb) (placeEnd K' _ pa).flip !o := by
    show crossingWord (placeEnd K' (l ++ ([b, a] ++ r)) (Sum.inl (Fin.last c, 1 - k + 3)))
      (placeEnd K' (l ++ ([b, a] ++ r)) (Sum.inl (Fin.last c, 1 - k))) (_ == 0) = _
    rw [hleaves, hleaves, k₁, k₄, k₅, hpar, ha, hb, TangleEnd.flip_flip]
    rfl
  obtain ⟨W, hWs, hWw, hW⟩ := exists_contract_crossing (G := G) (upperVertex K' _ w hw) C
    (o := o) hU hC hCw (renameState φ hφ (lowerState K (l ++ ([a, b] ++ r))))
  rw [hlow]
  refine hW ?_
  have hcls : W.cls =
      renameClass φ hφ (upperVertex K _ (⟨l, .crossing a b o, r⟩ :: w) hx).cls := by
    have hs : W.slots = (lineSlots c (l ++ ([a, b] ++ r))).map φ := by
      rw [hWs, lineSlots_append]
      simp only [List.map_append, List.map_map, Function.comp_def, φside, φmid]
      rfl
    refine Vertex.Iso.cls_eq ⟨hs, ?_⟩
    have hmap : W.slots.map (placeEnd K' _) = dualEnds (l ++ ([a, b] ++ r)) := by
      rw [hs, map_map_eq φ hφ, map_lineSlots]
    refine hWw.trans (PlainIsotopic.cast ?_ rfl hmap.symm)
    rw [map_placeEnd_right, map_placeEnd_left, ha, hb]
    exact plainIsotopic_upperWord (by simp [Slice.src, Generator.src])
      (by simp [Slice.tgt, Generator.tgt]) hw
      (by simpa [Slice.whisker] using
        wordIsotopic_cupsWord_crossing (Coupon := NoCoupon κ) a b o l r)
  have := hv.rename (φ := φ) (hφ := hφ) hG
  rw [renameState, Multiset.map_cons] at this
  rw [hcls]
  exact this

/-- The value is kept when a minimum passes from above the line to below it. -/
theorem value_addCup {l r : List (CodeValue.End κ)} {a : CodeValue.End κ}
    (σ : Pairing (Sum.elim (slotLeaves sign) (Sum.elim
      (fun i => !downwards ([] : List (CodeValue.End κ)) i) (downwards (l ++ ([] ++ r))))))
    {K : Crossings κ sign} (hK : IsColouring K σ)
    {w : Word κ} (hw : IsPath (l ++ ([a, a.flip] ++ r)) w [])
    (hx : IsPath (l ++ ([] ++ r)) (⟨l, .cup a, r⟩ :: w) []) {v : Word κ}
    (hv : Value (e := placeEnd K (l ++ ([] ++ r))) (σ.edges _ hK)
      ((upperVertex K _ (⟨l, .cup a, r⟩ :: w) hx).cls ::ₘ lowerState K (l ++ ([] ++ r))) v) :
    (∀ k, HasColour K (l ++ ([] ++ r)) k → HasColour K (l ++ ([a, a.flip] ++ r)) k) ∧
    ∃ hK' : IsColouring K (PartialCode.addCup l r a ⟨c, sign, n, σ⟩).2.2.2,
      Value (e := placeEnd K (l ++ ([a, a.flip] ++ r)))
        ((PartialCode.addCup l r a ⟨c, sign, n, σ⟩).2.2.2.edges _ hK')
        ((upperVertex K _ w hw).cls ::ₘ lowerState K (l ++ ([a, a.flip] ++ r))) v := by
  let e' := (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (CodeValue.End κ)).length)
    l [a, a.flip] r).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)
  let φ : Place c (l ++ ([] ++ r)) → Place c (l ++ ([a, a.flip] ++ r)) := fun y =>
    e'.symm (Sum.inl (Equiv.sumEmpty _ (Fin 0) (sideEquiv l [] r y)))
  have φslot : ∀ y, φ (Sum.inl y) = Sum.inl y := fun y => by
    simp only [φ, e', sideEquiv_slot, Equiv.symm_trans_apply]
    exact sideEquiv_symm_slot l [a, a.flip] r y
  have φside : ∀ z, φ (place c l [] r (Sum.inl z)) = place c l [a, a.flip] r (Sum.inl z) :=
    fun z => by
      simp only [φ, e', sideEquiv_place, Equiv.symm_trans_apply]
      exact sideEquiv_symm_map l [a, a.flip] r (Sum.inl z)
  have hφ : ∀ y, placeEnd K (l ++ ([a, a.flip] ++ r)) (φ y) =
      placeEnd K (l ++ ([] ++ r)) y := by
    intro y
    obtain ⟨z, rfl⟩ := (sideEquiv l [] r).symm.surjective y
    rcases z with (x | x | x) | j
    · rw [sideEquiv_symm_slot, φslot]
      rfl
    · exact x.elim0
    · rw [show (Sum.inl (Sum.inr (Sum.inr x)) : (_ ⊕ _) ⊕ Fin ([] : List (CodeValue.End κ)).length) =
        Sum.map (fun z => Sum.inr (Sum.inr z)) _root_.id (Sum.inl x) from rfl, sideEquiv_symm_map,
        φside, placeEnd_place, placeEnd_place]
      rfl
    · exact j.elim0
  have hcol : ∀ y, placeColour K (l ++ ([a, a.flip] ++ r)) (φ y) =
      placeColour K (l ++ ([] ++ r)) y := fun y => congrArg Prod.fst (hφ y)
  have hK' : IsColouring K (PartialCode.addCup l r a ⟨c, sign, n, σ⟩).2.2.2 := by
    intro y
    obtain ⟨z, rfl⟩ := e'.symm.surjective y
    rcases z with z | z
    · obtain ⟨u, rfl⟩ := (Equiv.sumEmpty _ (Fin 0)).surjective z
      obtain ⟨y, rfl⟩ := (sideEquiv l [] r).surjective u
      refine (congrArg (placeColour K _) (?_ : _ = φ (σ.1 y))).trans
        ((hcol _).trans ((hK y).trans (hcol y).symm))
      show e'.symm (Equiv.sumCongr _ _ (e' (e'.symm _))) = _
      rw [Equiv.apply_symm_apply]
      show e'.symm (Sum.inl (Equiv.sumEmpty _ (Fin 0) (sideEquiv l [] r (σ.1
        ((sideEquiv l [] r).symm ((Equiv.sumEmpty _ (Fin 0)).symm
          (Equiv.sumEmpty _ (Fin 0) (sideEquiv l [] r y)))))))) = _
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    · have h₁ : ∀ u, placeColour K _ (e'.symm (Sum.inr u)) = a.1 := fun u => by
        rw [show e'.symm (Sum.inr u) = place c l [a, a.flip] r (Sum.inr (finSumFinEquiv u)) from
          sideEquiv_symm_map l [a, a.flip] r (Sum.inr (finSumFinEquiv u))]
        refine (congrArg Prod.fst (placeEnd_place K l [a, a.flip] r _)).trans ?_
        rcases u with i | i <;> fin_cases i <;> rfl
      refine (congrArg (placeColour K _) (?_ : _ = e'.symm (Sum.inr z.swap))).trans
        ((h₁ _).trans (h₁ _).symm)
      show e'.symm (Equiv.sumCongr _ _ (e' (e'.symm _))) = _
      rw [Equiv.apply_symm_apply]
      rfl
  let G : Edges (placeEnd K (l ++ ([a, a.flip] ++ r))) :=
    (PartialCode.addCup l r a ⟨c, sign, n, σ⟩).2.2.2.edges _ hK'
  refine ⟨fun q hq => hq.imp (fun ⟨y, hy⟩ => ⟨φ y, (hcol y).trans hy⟩) _root_.id, hK', ?_⟩
  have hG : ∀ y, G.partner (φ y) = φ ((σ.edges _ hK).partner y) := fun y => by
    simp [G, φ, e', PartialCode.addCup, Pairing.edges, Pairing.relabel, Pairing.sum]
  have hnew : G.partner (place c l [a, a.flip] r (Sum.inr (1 : Fin 2))) =
      place c l [a, a.flip] r (Sum.inr (0 : Fin 2)) := by
    simp only [G, PartialCode.addCup, Pairing.edges, Pairing.relabel, Equiv.trans_apply,
      sideEquiv_place]
    exact sideEquiv_symm_map l [a, a.flip] r (Sum.inr (0 : Fin 2))
  set R' := (List.finRange r.length).reverse.map
    fun i => place c l [a, a.flip] r (Sum.inl (Sum.inr i))
  set L' := (List.finRange l.length).reverse.map
    fun i => place c l [a, a.flip] r (Sum.inl (Sum.inl i))
  set p := place c l [a, a.flip] r (Sum.inr (1 : Fin 2))
  have hU : (upperVertex K _ w hw).slots = R' ++ p :: G.partner p :: L' :=
    (lineSlots_append l [a, a.flip] r).trans (by rw [hnew]; rfl)
  have ha : placeEnd K _ p = a :=
    (placeEnd_place K l [a, a.flip] r (Sum.inr (1 : Fin 2))).trans
      (by simp [downwards, TangleEnd.flip])
  refine .step p (.close _ R' L' hU _) ?_
  show Value _ (Vertex.cls _ ::ₘ _) v
  have hcls : ((upperVertex K _ w hw).close R' p (G.partner p) L' hU (G.flip p)).cls =
      renameClass φ hφ (upperVertex K _ (⟨l, .cup a, r⟩ :: w) hx).cls := by
    have hs : R' ++ L' = (lineSlots c (l ++ ([] ++ r))).map φ := by
      rw [lineSlots_append]
      simp only [List.map_append, List.map_map, Function.comp_def, φside]
      rfl
    refine Vertex.Iso.cls_eq ⟨hs, ?_⟩
    have hmap : (R' ++ L').map (placeEnd K _) = dualEnds (l ++ ([] ++ r)) := by
      rw [hs, map_map_eq φ hφ, map_lineSlots]
    refine PlainIsotopic.cast ?_ rfl hmap.symm
    show PlainIsotopic _ _ (_ ++ [(⟨R'.map _, .cap _, L'.map _⟩ : Slice κ (NoCoupon κ))]) _
    rw [map_placeEnd_right, map_placeEnd_left, ha]
    exact plainIsotopic_upperWord (by simp [Slice.src, Generator.src])
      (by simp [Slice.tgt, Generator.tgt]) hw
      (by simpa [Slice.whisker] using
        wordIsotopic_cupsWord_cup (Coupon := NoCoupon κ) a l r)
  have := hv.rename (φ := φ) (hφ := hφ) hG
  rw [renameState, Multiset.map_cons, ← renameState, renameState_lowerState K φ hφ φslot]
    at this
  rw [hcls]
  exact this

/-- When a maximum passes from above the line to below it the value changes by an isotopy. -/
theorem exists_value_addCap {l r : List (CodeValue.End κ)} {a : CodeValue.End κ}
    (σ : Pairing (Sum.elim (slotLeaves sign) (Sum.elim
      (fun i => !downwards ([] : List (CodeValue.End κ)) i)
      (downwards (l ++ ([a, a.flip] ++ r))))))
    {K : Crossings κ sign} (hK : IsColouring K σ) (hn : n = K.circles.length)
    {w : Word κ} (hw : IsPath (l ++ ([] ++ r)) w [])
    (hx : IsPath (l ++ ([a, a.flip] ++ r)) (⟨l, .cap a, r⟩ :: w) []) {v : Word κ}
    (hv : Value (e := placeEnd K (l ++ ([a, a.flip] ++ r))) (σ.edges _ hK)
      ((upperVertex K _ (⟨l, .cap a, r⟩ :: w) hx).cls ::ₘ
        lowerState K (l ++ ([a, a.flip] ++ r))) v) :
    ∃ (K' : Crossings κ sign)
      (_ : (PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.1 = K'.circles.length)
      (hK' : IsColouring K' (PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.2) (v' : Word κ),
      K'.slot = K.slot ∧
      (∀ k, HasColour K (l ++ ([a, a.flip] ++ r)) k → HasColour K' (l ++ ([] ++ r)) k) ∧
      Value (e := placeEnd K' (l ++ ([] ++ r)))
        ((PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.2.edges _ hK')
        ((upperVertex K' _ w hw).cls ::ₘ lowerState K' (l ++ ([] ++ r))) v' ∧
      PlainIsotopic [] [] v v' := by
  let τ := σ.relabel (sideEquiv l [a, a.flip] r).symm fun _ => rfl
  let G : Edges (placeEnd K (l ++ ([a, a.flip] ++ r))) := σ.edges _ hK
  let e' := (sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (CodeValue.End κ)).length)
    l [] r).trans (Equiv.sumEmpty _ (Fin 0))
  let side := sideEquiv (A := Fin c × Fin 4) (B := Fin ([] : List (CodeValue.End κ)).length)
    l [a, a.flip] r
  let ψ : Place c (l ++ ([] ++ r)) → Place c (l ++ ([a, a.flip] ++ r)) := fun y =>
    side.symm (Sum.inl (e' y))
  have hinj : Function.Injective ψ := side.symm.injective.comp (Sum.inl_injective.comp e'.injective)
  have ψslot : ∀ y, ψ (Sum.inl y) = Sum.inl y := fun y => by
    simp only [ψ, e', Equiv.trans_apply, sideEquiv_slot]
    exact sideEquiv_symm_slot l [a, a.flip] r y
  have ψside : ∀ z, ψ (place c l [] r (Sum.inl z)) = place c l [a, a.flip] r (Sum.inl z) :=
    fun z => by
      simp only [ψ, e', Equiv.trans_apply, sideEquiv_place]
      exact sideEquiv_symm_map l [a, a.flip] r (Sum.inl z)
  have hψ : ∀ y, placeEnd K (l ++ ([a, a.flip] ++ r)) (ψ y) =
      placeEnd K (l ++ ([] ++ r)) y := by
    intro y
    obtain ⟨z, rfl⟩ := (sideEquiv l [] r).symm.surjective y
    rcases z with (x | x | x) | j
    · rw [sideEquiv_symm_slot, ψslot]
      rfl
    · exact x.elim0
    · rw [show (Sum.inl (Sum.inr (Sum.inr x)) : (_ ⊕ _) ⊕ Fin ([] : List (CodeValue.End κ)).length) =
        Sum.map (fun z => Sum.inr (Sum.inr z)) _root_.id (Sum.inl x) from rfl, sideEquiv_symm_map,
        ψside, placeEnd_place, placeEnd_place]
      rfl
    · exact j.elim0
  set p := place c l [a, a.flip] r (Sum.inr (1 : Fin 2))
  set q := place c l [a, a.flip] r (Sum.inr (0 : Fin 2))
  have hp : p = side.symm (Sum.inr (1 : Fin 2)) :=
    (sideEquiv_symm_map l [a, a.flip] r (Sum.inr (1 : Fin 2))).symm
  have hq : q = side.symm (Sum.inr (0 : Fin 2)) :=
    (sideEquiv_symm_map l [a, a.flip] r (Sum.inr (0 : Fin 2))).symm
  have ha : placeEnd K _ p = a :=
    (placeEnd_place K l [a, a.flip] r (Sum.inr (1 : Fin 2))).trans
      (by simp [downwards, TangleEnd.flip])
  have ha' : placeEnd K _ q = a.flip :=
    (placeEnd_place K l [a, a.flip] r (Sum.inr (0 : Fin 2))).trans
      (by simp [downwards, TangleEnd.flip])
  have h : placeEnd K _ q = (placeEnd K _ p).flip := by rw [ha, ha']
  have h' : placeEnd K _ p = (placeEnd K _ q).flip := by rw [h, TangleEnd.flip_flip]
  have hσ : ∀ z, G.partner (side.symm z) = side.symm (τ.1 z) := fun z => by
    simp [G, τ, side, Pairing.edges, Pairing.relabel]
  have hcol : ∀ y, placeColour K (l ++ ([a, a.flip] ++ r)) (ψ y) =
      placeColour K (l ++ ([] ++ r)) y := fun y => congrArg Prod.fst (hψ y)
  have hmid : ∀ j : Fin 2, placeColour K _ (side.symm (Sum.inr j)) = a.1 := fun j => by
    rw [show side.symm (Sum.inr j) = place c l [a, a.flip] r (Sum.inr j) from
      sideEquiv_symm_map l [a, a.flip] r (Sum.inr j)]
    refine (congrArg Prod.fst (placeEnd_place K l [a, a.flip] r (Sum.inr j))).trans ?_
    fin_cases j <;> rfl
  have hK₀ : IsColouring K (PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.2 := by
    intro y
    have hy : ψ ((PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.2.1 y) =
        side.symm (Sum.inl (τ.contractFun (e' y))) := by
      refine congrArg (fun u => side.symm (Sum.inl u)) ?_
      show e' (e'.symm (τ.contractFun (e' y))) = _
      rw [Equiv.apply_symm_apply]
    refine (hcol _).symm.trans (Eq.trans ?_ (hcol y))
    refine (congrArg (placeColour K _) hy).trans ?_
    rcases τ.inl_contractFun (e' y) with ⟨u, h₁, h₂⟩ | ⟨i, u, h₁, h₂, h₃⟩
    · rw [h₂, ← h₁, ← hσ]
      exact hK _
    · rw [h₃, ← h₂, ← hσ]
      refine ((hK _).trans (hmid _)).trans (Eq.symm ?_)
      show placeColour K _ (side.symm (Sum.inl (e' y))) = _
      rw [← hK, show σ.1 (side.symm (Sum.inl (e' y))) = side.symm (Sum.inr i) by
        rw [← h₁]; exact hσ _]
      exact hmid i
  -- a strand is split off the upper vertex
  let Q := (upperVertex K _ w hw).rename ψ hψ
  set R' := (List.finRange r.length).reverse.map
    fun i => place c l [a, a.flip] r (Sum.inl (Sum.inr i))
  set L' := (List.finRange l.length).reverse.map
    fun i => place c l [a, a.flip] r (Sum.inl (Sum.inl i))
  have hQ : Q.slots = R' ++ L' := by
    show (lineSlots c (l ++ ([] ++ r))).map ψ = _
    rw [lineSlots_append]
    simp only [List.map_append, List.map_map, Function.comp_def, ψside]
    rfl
  let S := Vertex.strand p q h
  have hU : (upperVertex K _ (⟨l, .cap a, r⟩ :: w) hx).cls =
      (S.beside (Q.turn R' L' hQ)).cls := by
    have i₁ : (Q.insert S R' L' hQ).Iso (upperVertex K _ (⟨l, .cap a, r⟩ :: w) hx) := by
      have hs : (Q.insert S R' L' hQ).slots = lineSlots c (l ++ ([a, a.flip] ++ r)) :=
        (lineSlots_append l [a, a.flip] r).symm
      refine ⟨hs, ?_⟩
      refine PlainIsotopic.cast ?_ rfl (show dualEnds (l ++ ([a, a.flip] ++ r)) = _ by
        rw [hs, map_lineSlots])
      show PlainIsotopic _ _ (_ ++ List.map _ _) _
      simp only [Vertex.strand, S, List.map_cons, List.map_nil, Slice.whisker]
      rw [map_placeEnd_right, map_placeEnd_left, ha]
      simp only [List.append_nil, List.nil_append]
      exact plainIsotopic_upperWord (by simp [Slice.src, Generator.src])
        (by simp [Slice.tgt, Generator.tgt]) hw
        (by simpa [Slice.whisker] using
          wordIsotopic_cupsWord_cap (Coupon := NoCoupon κ) a l r)
    have i₂ := Vertex.turn_insert_list Q S R' [] L' hQ (by simp [hQ]) (by simp [Vertex.insert])
      (by simp [Vertex.turn])
    have i₃ := Vertex.insert_front (Q.turn R' L' hQ) S rfl (List.append_nil _).symm
    rw [← i₁.cls_eq]
    refine (Quotient.sound (Vertex.rot_turn (Q.insert S R' L' hQ) R' (S.slots ++ L')
      (by simp [Vertex.insert]))).trans (Vertex.Iso.cls_eq ?_)
    exact (Vertex.Iso.of_eq (by simp [Vertex.turn, Vertex.insert])
      (by simp [Vertex.turn, Vertex.insert])).trans (i₂.trans
        ((Vertex.Iso.of_eq (by simp [Vertex.turn, Vertex.insert])
          (by simp [Vertex.turn, Vertex.insert])).trans i₃))
  have hnd := nodup_upperVertex_lowerState K _ hx
  rw [hU] at hnd hv
  obtain ⟨v', hv', hiso⟩ := Value.split (P := S) (Q := Q.turn R' L' hQ) hnd hv
  suffices hval : ∃ (K' : Crossings κ sign)
      (_ : (PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.1 = K'.circles.length)
      (hK' : IsColouring K' (PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.2),
      K'.slot = K.slot ∧
      (∀ k, k ∈ K.circles ∨ (G.partner p = q ∧ k = a.1) → k ∈ K'.circles) ∧
      Value (e := placeEnd K' (l ++ ([] ++ r)))
        ((PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.2.edges _ hK')
        ((upperVertex K' _ w hw).cls ::ₘ lowerState K' (l ++ ([] ++ r))) v' by
    obtain ⟨K', hn', hK', hs, hc', h⟩ := hval
    refine ⟨K', hn', hK', v', hs, fun k hk => ?_, h, hiso⟩
    have lift : ∀ z, placeColour K (l ++ ([] ++ r)) z = k → HasColour K' (l ++ ([] ++ r)) k :=
      fun z hz => Or.inl ⟨z, (congrArg (fun f => Sum.elim f _ z) hs).trans hz⟩
    rcases hk with ⟨y, hy⟩ | hk
    · obtain ⟨u, rfl⟩ := side.symm.surjective y
      rcases u with u | j
      · exact lift (e'.symm u) (((hcol _).symm.trans (by simp [ψ])).trans hy)
      · by_cases hj : G.partner p = q
        · exact Or.inr (hc' _ (Or.inr ⟨hj, hy.symm.trans (hmid j)⟩))
        · obtain ⟨u', hu'⟩ := side.symm.surjective (G.partner p)
          rcases u' with u' | i
          · refine lift (e'.symm u') ((hcol _).symm.trans
              (Eq.trans ?_ ((hmid j).symm.trans hy)))
            rw [show ψ (e'.symm u') = G.partner p by simp [ψ, hu'.symm]]
            exact (hK p).trans ((congrArg (placeColour K _) hp).trans (hmid 1))
          · exfalso
            fin_cases i
            · exact hj (hu'.symm.trans hq.symm)
            · exact G.partner_ne p (hu'.symm.trans hp.symm)
    · exact Or.inr (hc' _ (Or.inl hk))
  rw [← show Q.cls = (Q.turn R' L' hQ).cls from Quotient.sound (Vertex.rot_turn Q R' L' hQ)]
    at hv'
  have hperm : (stateSlots ((S.beside (Q.turn R' L' hQ)).cls ::ₘ
      lowerState K (l ++ ([a, a.flip] ++ r)))) =
      p ::ₘ q ::ₘ stateSlots (Q.cls ::ₘ lowerState K (l ++ ([a, a.flip] ++ r))) := by
    rw [stateSlots_cons, stateSlots_cons, Vertex.slots_beside, ← Multiset.coe_add,
      add_assoc]
    show (↑[p, q] : Multiset (Place c (l ++ ([a, a.flip] ++ r)))) + _ = _
    rw [← Multiset.cons_coe, ← Multiset.cons_coe, Multiset.coe_nil, Multiset.cons_add,
      Multiset.cons_add, zero_add]
    refine congrArg (fun S => p ::ₘ q ::ₘ (S + _)) (Multiset.coe_eq_coe.2 ?_)
    rw [hQ]
    exact List.perm_append_comm
  rw [hperm, Multiset.nodup_cons, Multiset.nodup_cons, Multiset.mem_cons, not_or] at hnd
  have hdel := Value.delete_strand (G := G) h hnd.2.2 hnd.1.2 hnd.2.1 hv'
  have hbypass : ∀ (K' : Crossings κ sign)
      (hK' : IsColouring K' (PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.2) z,
      (G.bypass p q h).partner (ψ z) = ψ (((PartialCode.addCap l r a
        ⟨c, sign, n, σ⟩).2.2.2.edges (placeColour K' _) hK').partner z) := by
    intro K' hK' z
    let G' : Edges (placeEnd K' (l ++ ([] ++ r))) :=
      (PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.2.edges _ hK'
    show _ = ψ (G'.partner z)
    have hz : ∀ (y : Place c (l ++ ([] ++ r))) (j : Fin 2), ψ y ≠ side.symm (Sum.inr j) :=
      fun y j hy => Sum.inl_ne_inr (side.symm.injective hy)
    have hG' : ψ (G'.partner z) = side.symm (Sum.inl (τ.contractFun (e' z))) := by
      refine congrArg (fun u => side.symm (Sum.inl u)) ?_
      show e' (e'.symm (τ.contractFun (e' z))) = _
      rw [Equiv.apply_symm_apply]
    rw [G.bypass_apply h (hp ▸ hz z 1) (hq ▸ hz z 0), hG', hσ, hp, hq, hσ, hσ]
    rcases τ.inl_contractFun (e' z) with ⟨y, h₁, h₂⟩ | ⟨i, y, h₁, h₂, h₃⟩
    · rw [h₁, h₂]
      simp
    · fin_cases i <;> simp_all
  by_cases hj : G.partner p = q
  · have hτ : τ.joins = true := by
      rw [hp, hq, hσ, side.symm.injective.eq_iff] at hj
      have := τ.2.1 (Sum.inr (1 : Fin 2))
      rw [hj] at this
      simp [Pairing.joins, this]
    have hK' : IsColouring (K.addCircle a.1) (PartialCode.addCap l r a ⟨c, sign, n, σ⟩).2.2.2 :=
      hK₀
    refine ⟨K.addCircle a.1, ?_, hK', rfl, fun k hk => ?_, ?_⟩
    · show n + (if τ.joins then 1 else 0) = _
      rw [hτ, if_pos rfl, hn]
      rfl
    · rcases hk with hk | ⟨-, rfl⟩
      · exact List.mem_cons_of_mem _ hk
      · exact List.mem_cons_self
    refine Value.of_rename ψ hψ (G := G.bypass p q h) hinj (hbypass _ hK') hdel _ ?_
    rw [if_pos hj]
    refine (Multiset.map_cons _ _ _).trans ?_
    show _ ::ₘ renameState ψ hψ (lowerState (K.addCircle a.1) (l ++ ([] ++ r))) = _
    refine (congrArg (Multiset.cons _) ((renameState_lowerState (K.addCircle a.1) ψ hψ ψslot).trans
      (lowerState_addCircle K a.1))).trans ((Multiset.cons_swap _ _ _).trans ?_)
    refine congrArg (· ::ₘ _) (Eq.symm ?_)
    rcases a with ⟨k, _ | _⟩
    · rw [← Vertex.cls_loop_swap p q h h']
      refine Vertex.Iso.cls_eq (.of_eq rfl ?_)
      show ([⟨[], .cup (placeEnd K _ q), []⟩] ++
        [⟨[], .cap (placeEnd K _ q), []⟩] : Word κ) = _
      rw [ha']
      rfl
    · refine Vertex.Iso.cls_eq (.of_eq rfl ?_)
      show ([⟨[], .cup (placeEnd K _ p), []⟩] ++
        [⟨[], .cap (placeEnd K _ p), []⟩] : Word κ) = _
      rw [ha]
      rfl
  · have hτ : τ.joins = false := by
      rcases hy : τ.1 (Sum.inr (0 : Fin 2)) with y | i
      · simp [Pairing.joins, hy]
      · refine absurd ?_ hj
        have h₁ := τ.2.1 (Sum.inr (0 : Fin 2))
        have h₂ := τ.2.2 (Sum.inr (0 : Fin 2))
        rw [hy] at h₁ h₂
        obtain rfl : i = 1 := by
          fin_cases i
          · simp at h₂
          · rfl
        rw [hp, hq, hσ, h₁]
    refine ⟨K, ?_, hK₀, rfl, fun k hk => hk.resolve_right fun h => hj h.1, ?_⟩
    · show n + (if τ.joins then 1 else 0) = _
      rw [hτ, hn]
      rfl
    refine Value.of_rename ψ hψ (G := G.bypass p q h) hinj (hbypass _ hK₀) hdel _ ?_
    rw [if_neg hj]
    refine (Multiset.map_cons _ _ _).trans ?_
    show _ ::ₘ renameState ψ hψ (lowerState K (l ++ ([] ++ r))) = _
    rw [renameState_lowerState K ψ hψ ψslot]
    rfl

/-- The colour of the strand over a crossing is at the slot `1`, that under it at the slot
`0`. -/
theorem crossingLabels_addCrossing (K : Crossings κ sign) (l r : List (CodeValue.End κ))
    (a b : CodeValue.End κ) (o : Bool) :
    (⟨l, .crossing a b o, r⟩ : Slice κ (NoCoupon κ)).crossingLabels =
      some ((K.addCrossing a b o).slot (Fin.last c, 1),
        (K.addCrossing a b o).slot (Fin.last c, 0)) := by
  obtain ⟨x, d⟩ := a
  obtain ⟨y, d'⟩ := b
  cases d <;> cases d' <;> cases o <;>
    simp [Slice.crossingLabels, Crossings.addCrossing, firstSlot]

/-- The word of slices above a line, with the state of the code below it, has the value of the
code of the whole, and the colours below the line are carried along. -/
theorem exists_value_addWord :
    ∀ {t : List (CodeValue.End κ)} (w : Word κ) (hw : IsPath t w [])
      (p : PartialCode ([] : List (CodeValue.End κ)) t) (K : Crossings κ p.2.1)
      (_ : p.2.2.1 = K.circles.length) (hK : IsColouring K p.2.2.2) (P : List (κ × κ))
      (_ : P.length = p.1) (_ : ∀ i : Fin p.1, P[i.1]? = some (K.slot (i, 1), K.slot (i, 0)))
      {v : Word κ},
      Value (e := placeEnd K t) (p.2.2.2.edges _ hK)
        ((upperVertex K t w hw).cls ::ₘ lowerState K t) v →
      ∃ (K' : Crossings κ (p.addWord w hw).2.1)
        (_ : (p.addWord w hw).2.2.1 = K'.circles.length)
        (hK' : IsColouring K' (p.addWord w hw).2.2.2) (v' : Word κ),
        Value (e := placeEnd K' []) ((p.addWord w hw).2.2.2.edges _ hK')
          ((upperVertex K' [] [] rfl).cls ::ₘ lowerState K' []) v' ∧
        PlainIsotopic [] [] v v' ∧
        (∀ i : Fin (p.addWord w hw).1, (P ++ w.filterMap Slice.crossingLabels)[i.1]? =
          some (K'.slot (i, 1), K'.slot (i, 0))) ∧
        (∀ k, HasColour K t k → HasColour K' [] k) ∧
        ∀ x ∈ w, ∀ e ∈ x.tgt, HasColour K' [] e.1
  | t, [], hw, p, K, hn, hK, P, _, hP, v, hv => by
    obtain rfl : t = [] := hw
    exact ⟨K, hn, hK, v, hv, .refl hv.isPath, fun i => by rw [List.filterMap_nil, List.append_nil]; exact hP i,
      fun _ h => h, by simp⟩
  | t, x :: w, hw, p, K, hn, hK, P, hlen, hP, v, hv => by
    obtain ⟨rfl, hw'⟩ := hw
    obtain ⟨l, g, r⟩ := x
    have point : ∀ {c : ℕ} {sign : Fin c → Bool} (K : Crossings κ sign)
        (t : List (CodeValue.End κ)) (e), e ∈ t → HasColour K t e.1 := fun K t e he => by
      obtain ⟨i, rfl⟩ := List.get_of_mem he
      exact Or.inl ⟨Sum.inr (Sum.inr i), rfl⟩
    cases g with
    | crossing a b o =>
      obtain ⟨c, sign, n, σ⟩ := p
      obtain ⟨hc, hK', h⟩ := value_addCrossing (n := n) σ hK hw' _ hv
      obtain ⟨K', hn', hK'', v', h₁, h₂, h₃, h₄, h₅⟩ := exists_value_addWord w hw'
        (PartialCode.addCrossing l r a b o ⟨c, sign, n, σ⟩) (K.addCrossing a b o) hn hK'
        (P ++ [((K.addCrossing a b o).slot (Fin.last c, 1),
          (K.addCrossing a b o).slot (Fin.last c, 0))])
        (List.length_append.trans (congrArg (· + 1) hlen))
        (fun i => by
          induction i using Fin.lastCases with
          | last =>
            refine (List.getElem?_append_right (l₁ := P) (le_of_eq hlen)).trans ?_
            simp [hlen]
            exact ⟨rfl, rfl⟩
          | cast i =>
            refine (List.getElem?_append_left (l₁ := P) (lt_of_lt_of_eq i.2 hlen.symm)).trans ?_
            refine (hP i).trans ?_
            simp [Crossings.addCrossing]) h
      refine ⟨K', hn', hK'', v', h₁, h₂, fun i => ?_, fun k hk => h₄ k (hc k hk),
        fun x hx e he => ?_⟩
      · refine Eq.trans (congrArg (fun L : List (κ × κ) => L[i.1]?) ?_) (h₃ i)
        rw [List.filterMap_cons, crossingLabels_addCrossing K l r a b o]
        simp
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact h₄ _ (point _ _ e he)
        · exact h₅ x hx e he
    | cup a =>
      obtain ⟨c, sign, n, σ⟩ := p
      obtain ⟨hc, hK', h⟩ := value_addCup (n := n) σ hK hw' _ hv
      obtain ⟨K', hn', hK'', v', h₁, h₂, h₃, h₄, h₅⟩ := exists_value_addWord w hw'
        (PartialCode.addCup l r a ⟨c, sign, n, σ⟩) K hn hK' P hlen hP h
      refine ⟨K', hn', hK'', v', h₁, h₂, fun i => h₃ i, fun k hk => h₄ k (hc k hk),
        fun x hx e he => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h₄ _ (point _ _ e he)
      · exact h₅ x hx e he
    | cap a =>
      obtain ⟨c, sign, n, σ⟩ := p
      obtain ⟨K₁, hn₁, hK₁, v₁, hs, hc, h, i₁⟩ := exists_value_addCap σ hK hn hw' _ hv
      obtain ⟨K', hn', hK'', v', h₁, h₂, h₃, h₄, h₅⟩ :=
        exists_value_addWord w hw' (PartialCode.addCap l r a ⟨c, sign, n, σ⟩) K₁ hn₁ hK₁ P hlen
          (fun i => (hP i).trans (by rw [hs]; rfl)) h
      refine ⟨K', hn', hK'', v', h₁, i₁.trans h₂, fun i => h₃ i, fun k hk => h₄ k (hc k hk),
        fun x hx e he => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h₄ _ (point _ _ e he)
      · exact h₅ x hx e he
    | coupon box => exact box.elim

/-- **The value of a coloured sliced word.** The colours of a closed sliced word colour its
diagram, so that the labels at every crossing are the colours of the strands over and under it
and every colour of the word occurs, and the word is a value up to isotopy of plain diagrams. -/
theorem exists_colouredValue (d : SlicedTangle κ (NoCoupon κ) [] []) :
    ∃ i : d.linkDiagram.Colouring κ, letI := i
      (∀ c : Fin d.linkDiagram.numCrossings, d.crossingLabels[c.1]? =
        some (d.linkDiagram.colour (c, 1), d.linkDiagram.colour (c, 0))) ∧
      (∀ x ∈ d.slices, ∀ e ∈ x.src ++ x.tgt,
        (∃ y, d.linkDiagram.colour y = e.1) ∨ e.1 ∈ d.linkDiagram.circleColours) ∧
      ∃ v, d.linkDiagram.HasValue v ∧ PlainIsotopic [] [] v d.slices := by
  let K₀ : Crossings κ (PartialCode.initial ([] : List (CodeValue.End κ))).2.1 :=
    ⟨fun x => x.1.elim0, fun i => i.elim0, []⟩
  have hK₀ : IsColouring K₀ (PartialCode.initial ([] : List (CodeValue.End κ))).2.2.2 := by
    rintro (⟨i, -⟩ | i | i) <;> exact i.elim0
  have h₀ : Value (e := placeEnd K₀ [])
      ((PartialCode.initial ([] : List (CodeValue.End κ))).2.2.2.edges _ hK₀)
      ((upperVertex K₀ [] d.slices d.isPath).cls ::ₘ lowerState K₀ []) d.slices := by
    have h := Value.done
      (G := (PartialCode.initial ([] : List (CodeValue.End κ))).2.2.2.edges _ hK₀)
      [upperVertex K₀ [] d.slices d.isPath]
      fun v hv => by rw [List.mem_singleton.1 hv]; rfl
    have hword : (upperVertex K₀ [] d.slices d.isPath).word = d.slices := by
      simp [upperVertex, cupsWord]
    have h' : Value (e := placeEnd K₀ [])
        ((PartialCode.initial ([] : List (CodeValue.End κ))).2.2.2.edges _ hK₀)
        ((upperVertex K₀ [] d.slices d.isPath).cls ::ₘ lowerState K₀ [])
        ((upperVertex K₀ [] d.slices d.isPath).word ++ []) := h
    rw [List.append_nil, hword] at h'
    exact h'
  obtain ⟨K, hn, hK, v, hv, hi, hlab, -, hmem⟩ := exists_value_addWord d.slices d.isPath _ K₀ rfl
    hK₀ [] rfl (fun i => i.elim0) h₀
  obtain ⟨v', hv', hi'⟩ := Value.drop_nil (by simp [upperVertex, lineSlots])
    (by simp [upperVertex, cupsWord]) hv
  have hsrc : ∀ (w : Word κ) (t : List (CodeValue.End κ)), IsPath t w [] → ∀ x ∈ w, ∀ e ∈ x.src,
      e ∈ t ∨ ∃ y ∈ w, e ∈ y.tgt := by
    intro w
    induction w with
    | nil => simp
    | cons z w ih =>
      intro t hp x hx e he
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl (hp.1 ▸ he)
      · rcases ih _ hp.2 x hx e he with h | ⟨y, hy, hey⟩
        · exact Or.inr ⟨z, List.mem_cons_self, h⟩
        · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hey⟩
  revert v hv hi v' hv' hi'
  simp +instances only [LinkDiagram.HasValue, SlicedTangle.linkDiagram, SlicedTangle.code]
  have hlab' : ∀ i, d.crossingLabels[i.1]? = some (K.slot (i, 1), K.slot (i, 0)) := hlab
  generalize hp : (PartialCode.initial ([] : List (CodeValue.End κ))).addWord d.slices d.isPath = p
    at K hn hK hlab' hmem ⊢
  obtain ⟨c, sign, n, σ⟩ := p
  intro v hv hi v' hv' hi'
  have hedge : ∀ (x : Fin c × Fin 4) y, σ.1 (Sum.inl x) = Sum.inl y → K.slot y = K.slot x :=
    fun x y h => by
      have := hK (Sum.inl x)
      rwa [h] at this
  refine ⟨⟨K.slot, fun x => ?_, fun x => K.slot_opposite x.1 x.2, fun i => K.circles.get (Fin.cast hn i)⟩,
    fun i => hlab' i, fun x hx e he => ?_, v', ?_, (hi.trans hi').symm⟩
  · rcases hx : σ.1 (Sum.inl x) with y | z | z
    · refine (congrArg K.slot (?_ : _ = y)).trans (hedge x y hx)
      change Equiv.sumEmpty _ (Fin 0)
        (Sum.map _root_.id (stripBoundaryEquiv 0 0) (σ.1 (Sum.inl x))) = y
      rw [hx]
      rfl
    · exact z.elim0
    · exact z.elim0
  · have hcol : HasColour K [] e.1 := by
      rcases List.mem_append.1 he with he | he
      · rcases hsrc d.slices [] d.isPath x hx e he with h | ⟨y, hy, hey⟩
        · exact absurd h (List.not_mem_nil)
        · exact hmem y hy e hey
      · exact hmem x hx e he
    rcases hcol with ⟨y | i | i, hy⟩ | h
    · exact Or.inl ⟨y, hy⟩
    · exact i.elim0
    · exact i.elim0
    · obtain ⟨i, hi⟩ := List.get_of_mem h
      refine Or.inr (Multiset.mem_map.2 ⟨Fin.cast hn.symm i, Finset.mem_univ_val _, ?_⟩)
      exact hi
  refine Value.of_rename (e := placeEnd K []) Sum.inl (fun _ => rfl) Sum.inl_injective
    (fun x => ?_) hv' _ ?_
  · rcases hx : σ.1 (Sum.inl x) with y | z | z
    · simp [LinkDiagram.codeEdges, VirtualTangleDiagram.toLinkDiagram, Pairing.edges,
        Pairing.relabel, UnorientedVirtualTangleDiagram.toUnorientedDiagram, hx]
    · exact z.elim0
    · exact z.elim0
  · refine congrArg (renameState Sum.inl _) (congrArg₂ (· + ·) rfl
      (congrArg (Multiset.map _) ?_) : _ = K.code.codeState)
    rw [Crossings.circleColours_code]
    refine (Fin.univ_val_map _).trans (congrArg Multiset.ofList ?_)
    exact List.ext_getElem (List.length_ofFn.trans hn) fun i _ _ => (List.getElem_ofFn _).trans rfl

/-- The diagram of a closed sliced word has the word as a value, up to isotopy of plain
diagrams. -/
theorem exists_hasValue_linkDiagram (d : SlicedTangle Unit (NoCoupon Unit) [] []) :
    ∃ v, d.linkDiagram.HasValue v ∧ PlainIsotopic [] [] v d.slices := by
  obtain ⟨i, -, -, h⟩ := d.exists_colouredValue
  obtain rfl : i = LinkDiagram.Colouring.uncoloured d.linkDiagram := by
    obtain ⟨col, h₁, h₂, circ⟩ := i
    rfl
  exact h

end SlicedTangle

end Canon
