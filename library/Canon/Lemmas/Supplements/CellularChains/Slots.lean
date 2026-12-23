/-
Nodal surfaces given by their special points.
-/
import Canon.Lemmas.Supplements.CellularChains.Model

/-!
# Nodal surfaces given by their special points

The discs and annuli of a list of items, with the points that the nodes and boundaries name, are a
nodal surface.  Isomorphisms carry the orientations of such surfaces to each other, up to a sign for
every node that they reverse.

## Main definitions

* `Supplements.IsSlotModel`
* `Supplements.Agrees`: items that differ in the first slot of a disc or the direction of a node.

## Main results

* `Supplements.IsSlotModel.isModel`, `Supplements.IsSlotModel.isNodalQuotient`
* `Supplements.IsSlotModel.orientation_map`
-/

open Set DetCohomology StatementNotions.OpenModuli ChainFactorization CellItem

noncomputable section

namespace Supplements

variable {L : Type*} {W CI OI OO : Type}

/-- The items agree up to the first slot of a disc and the direction of a node. -/
def Agrees (x y : CellItem L W CI OI OO) : Prop :=
  y = x ∨ (∃ w w', w ~r w' ∧ x = disc w ∧ y = disc w') ∨ ∃ a b, x = edge a b ∧ y = edge b a

/-- The sign `-1` if the node is reversed. -/
def flipSign : CellItem L W CI OI OO → CellItem L W CI OI OO → ℤˣ
  | edge a _, edge b _ => if a = b then 1 else -1
  | _, _ => 1

theorem flipSign_self (x : CellItem L W CI OI OO) : flipSign x x = 1 := by
  cases x <;> simp [flipSign]

theorem Agrees.isPiece_eq {x y : CellItem L W CI OI OO} (h : Agrees x y) : isPiece y = isPiece x := by
  rcases h with rfl | ⟨w, w', -, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ <;> rfl

theorem Agrees.isRow_eq {x y : CellItem L W CI OI OO} (h : Agrees x y) : isRow y = isRow x := by
  rcases h with rfl | ⟨w, w', -, rfl, rfl⟩ | ⟨a, b, rfl, rfl⟩ <;> rfl

theorem isPiece_mapSlots (σ : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    isPiece (x.mapSlots σ) = isPiece x := by
  cases x <;> rfl

theorem isRow_mapSlots (σ : ℕ → ℕ) (x : CellItem L W CI OI OO) :
    isRow (x.mapSlots σ) = isRow x := by
  cases x <;> rfl

open Classical in
/-- The points of a node or of an outgoing boundary, if `S a z` says that `z` is the special point
`a`. -/
def itemPoints {N : Type*} (S : ℕ → N → Prop) : CellItem L W CI OI OO → Option (N × Option N)
  | edge a b => if h : (∃ z, S a z) ∧ ∃ z, S b z then some (h.1.choose, some h.2.choose) else none
  | openOut _ a => if h : ∃ z, S a z then some (h.choose, none) else none
  | freeDisc _ | disc _ | annulus _ _ | closedIn _ _ | openIn _ _ => none

/-- `P` consists of the discs and annuli of the list `l`, and `S` marks a point of a unit circle for
every slot at which a node or a boundary of `l` sits.  This makes a nodal surface, but not always
that of `l`: it is not required that a slot lies on the disc or annulus whose word lists it, nor
that the slots follow the order of the word.  The orientations below do not depend on this, and the
surfaces `CellularSpace.NodalSurface` have both properties. -/
structure IsSlotModel (l : List (CellItem L W CI OI OO)) (P : Fin l.length → Set ℂ)
    (S : ℕ → (Σ i, P i) → Prop) : Prop where
  nodup : (l.flatMap ends).Nodup
  exists_slot : ∀ x ∈ l, ∀ a ∈ x.ends, ∃ z, S a z
  unique : ∀ {a z z'}, S a z → S a z' → z = z'
  eq_of_slot : ∀ {a b z}, S a z → S b z → a = b
  norm_slot : ∀ {a z}, S a z → ‖(z.2 : ℂ)‖ = 1
  piece : ∀ i, P i = bif isPiece (l.get i) then
    bif isRow (l.get i) then Ring else Metric.closedBall 0 1 else ∅

namespace IsSlotModel

variable {l : List (CellItem L W CI OI OO)} {P : Fin l.length → Set ℂ} {S : ℕ → (Σ i, P i) → Prop}
  (h : IsSlotModel l P S)
include h

theorem itemPoints_edge {a b : ℕ} {z q : Σ i, P i} (ha : S a z) (hb : S b q) :
    itemPoints S (edge a b : CellItem L W CI OI OO) = some (z, some q) := by
  have hc : (∃ z, S a z) ∧ ∃ z, S b z := ⟨⟨z, ha⟩, q, hb⟩
  rw [itemPoints, dif_pos hc, h.unique hc.1.choose_spec ha, h.unique hc.2.choose_spec hb]

theorem itemPoints_openOut {o : OO} {a : ℕ} {z : Σ i, P i} (ha : S a z) :
    itemPoints S (openOut o a : CellItem L W CI OI OO) = some (z, none) := by
  have hc : ∃ z, S a z := ⟨z, ha⟩
  rw [itemPoints, dif_pos hc, h.unique hc.choose_spec ha]

omit h in
theorem eq_some {x : CellItem L W CI OI OO} {z : Σ i, P i} {t : Option (Σ i, P i)}
    (hx : itemPoints S x = some (z, t)) :
    (∃ a b q, x = edge a b ∧ t = some q ∧ S a z ∧ S b q) ∨ ∃ o a, x = openOut o a ∧ t = none ∧
      S a z := by
  cases x with
  | edge a b =>
    rw [itemPoints] at hx
    split_ifs at hx with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
    exact .inl ⟨a, b, _, rfl, rfl, hc.1.choose_spec, hc.2.choose_spec⟩
  | openOut o a =>
    rw [itemPoints] at hx
    split_ifs at hx with hc
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx)
    exact .inr ⟨o, a, rfl, rfl, hc.choose_spec⟩
  | freeDisc | disc | annulus | closedIn | openIn => cases hx

theorem eq_of_mem_ends {i j : Fin l.length} {a : ℕ} (hi : a ∈ (l.get i).ends)
    (hj : a ∈ (l.get j).ends) : i = j := by
  by_contra hij
  have hp := (List.nodup_flatMap.1 h.nodup).2
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact List.pairwise_iff_get.1 hp i j hlt hi hj
  · exact List.pairwise_iff_get.1 hp j i hlt hj hi

theorem itemPoints_ne_none {x : CellItem L W CI OI OO} (hx : x ∈ l) :
    itemPoints S x ≠ none ↔ isRow x ∧ ¬isPiece x := by
  have he := h.exists_slot x hx
  cases x with
  | edge a b =>
    obtain ⟨z, hz⟩ := he a (by simp [ends])
    obtain ⟨q, hq⟩ := he b (by simp [ends])
    simp [h.itemPoints_edge hz hq, isRow, isPiece]
  | openOut o a =>
    obtain ⟨z, hz⟩ := he a (by simp [ends])
    simp [h.itemPoints_openOut hz, isRow, isPiece]
  | freeDisc | disc | annulus | closedIn | openIn => simp [itemPoints, isRow, isPiece]

omit h in
theorem ring_ne : Ring ≠ Metric.closedBall 0 1 ∧ Ring ≠ ∅ ∧
    Metric.closedBall (0 : ℂ) 1 ≠ ∅ := by
  have h1 : (1 : ℂ) ∈ Ring := by norm_num
  have h0 : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  refine ⟨fun h => ?_, fun h => notMem_empty _ (h.le h1), fun h => notMem_empty _ (h.le h0)⟩
  have := h.ge h0
  norm_num at this

theorem isModel : IsModel l P fun i => itemPoints S (l.get i) where
  shape i := by
    rw [h.piece]
    rcases isPiece (l.get i) <;> rcases isRow (l.get i) <;> simp
  eq_empty i hi := by
    have := (h.itemPoints_ne_none (l.get_mem i)).1 hi
    rw [h.piece, Bool.eq_false_iff.2 this.2]
    rfl
  norm_eq i z t hi := by
    rcases eq_some hi with ⟨a, b, q, -, -, ha, -⟩ | ⟨o, a, -, -, ha⟩ <;> exact h.norm_slot ha
  norm_partner i z q hi := by
    rcases eq_some hi with ⟨a, b, q', -, hq, -, hb⟩ | ⟨o, a, -, hq, -⟩
    · cases hq
      exact h.norm_slot hb
    · cases hq
  inj {i j z t t'} hi hj := by
    have key : ∀ {i t}, itemPoints S (l.get i) = some (z, t) → ∃ a ∈ (l.get i).ends, S a z := by
      intro i t hi
      rcases eq_some hi with ⟨a, b, q, hx, -, ha, -⟩ | ⟨o, a, hx, -, ha⟩ <;>
        exact ⟨a, by rw [hx]; simp [ends], ha⟩
    obtain ⟨a, hai, ha⟩ := key hi
    obtain ⟨b, hbj, hb⟩ := key hj
    exact h.eq_of_mem_ends hai (h.eq_of_slot ha hb ▸ hbj)
  partner {i j z q t} hi hj := by
    rcases eq_some hi with ⟨a, b, q', hx, hq, ha, hb⟩ | ⟨o, a, -, hq, -⟩
    · cases hq
      obtain ⟨c, hcj, hc, hne⟩ : ∃ c ∈ (l.get j).ends, S c q ∧ ∀ b', l.get j = edge b' c → b' = c := by
        rcases eq_some hj with ⟨a, b, q, hx, -, ha, -⟩ | ⟨o, a, hx, -, ha⟩
        · refine ⟨a, by rw [hx]; simp [ends], ha, fun b' hb' => ?_⟩
          rw [hx] at hb'
          cases hb'
          rfl
        · exact ⟨a, by rw [hx]; simp [ends], ha, fun b' hb' => by rw [hx] at hb'; cases hb'⟩
      obtain rfl := h.eq_of_slot hc hb
      obtain rfl := h.eq_of_mem_ends (i := i) (a := c) (by rw [hx]; simp [ends]) hcj
      have hd := (List.nodup_flatMap.1 h.nodup).1 _ (l.get_mem i)
      rw [hx] at hd
      simp [ends, hne a hx] at hd
    · cases hq
  isPiece_iff i := by
    rw [h.piece]
    rcases isPiece (l.get i) <;> rcases isRow (l.get i) <;> simp [ring_ne]
  isRow_iff i := by
    rw [h.piece, h.itemPoints_ne_none (l.get_mem i)]
    rcases isPiece (l.get i) <;> rcases isRow (l.get i) <;> simp [ring_ne.1.symm, ring_ne.2.1.symm]

theorem isNodalQuotient : IsNodalQuotient (fun i => itemPoints S (l.get i))
    (fun y z => ∃ a b, edge a b ∈ l ∧ S a y ∧ S b z)
    {x | ∃ o a z, openOut o a ∈ l ∧ S a z ∧ Quot.mk _ z = x} where
  rel y z := by
    constructor
    · rintro ⟨a, b, hl, ha, hb⟩
      obtain ⟨i, hi⟩ := List.get_of_mem hl
      exact ⟨i, by rw [hi, h.itemPoints_edge ha hb]⟩
    · rintro ⟨i, hi⟩
      rcases eq_some hi with ⟨a, b, q, hx, hq, ha, hb⟩ | ⟨o, a, -, hq, -⟩
      · cases hq
        exact ⟨a, b, hx ▸ l.get_mem i, ha, hb⟩
      · cases hq
  mem x := by
    constructor
    · rintro ⟨o, a, z, hl, ha, rfl⟩
      obtain ⟨i, hi⟩ := List.get_of_mem hl
      exact ⟨i, z, by rw [hi, h.itemPoints_openOut ha], rfl⟩
    · rintro ⟨i, z, hi, rfl⟩
      rcases eq_some hi with ⟨a, b, q, hx, hq, ha, hb⟩ | ⟨o, a, hx, -, ha⟩
      · cases hq
      · exact ⟨o, a, z, hx ▸ l.get_mem i, ha, rfl⟩
  conical i z t hi :=
    isConical_sigma _ _ (h.isModel.norm_eq i z t hi) ((h.isModel.shape z.1).imp_right fun h' =>
      h'.resolve_right fun h' => notMem_empty _ (h'.le z.2.2))
  conical_partner i z q hi :=
    isConical_sigma _ _ (h.isModel.norm_partner i z q hi) ((h.isModel.shape q.1).imp_right fun h' =>
      h'.resolve_right fun h' => notMem_empty _ (h'.le q.2.2))

theorem ne_of_edge_mem {a b : ℕ} (hx : edge a b ∈ l) : a ≠ b := fun hab => by
  have hd := (List.nodup_flatMap.1 h.nodup).1 _ hx
  simp [ends, hab] at hd

/-- Isomorphisms carry the orientations to each other up to a sign for every node that they
reverse. -/
theorem orientation_map {l' : List (CellItem L W CI OI OO)} {P' : Fin l'.length → Set ℂ}
    {S' : ℕ → (Σ i, P' i) → Prop} (h' : IsSlotModel l' P' S') (σ : Equiv.Perm ℕ)
    (e : Fin l.length ≃ Fin l'.length) (he : ∀ i, Agrees ((l.get i).mapSlots σ) (l'.get (e i)))
    (F : C(Σ i, P i, Σ i, P' i)) (hfst : ∀ x, (F x).1 = e x.1)
    (hslot : ∀ {a x}, S a x → S' (σ a) (F x)) (hF' : ∀ x, P x.1 = Ring → ((F x).2 : ℂ) = x.2)
    {f : C(Quot fun y z => ∃ a b, edge a b ∈ l ∧ S a y ∧ S b z,
      Quot fun y z => ∃ a b, edge a b ∈ l' ∧ S' a y ∧ S' b z)}
    {hf : MapsTo f {x | ∃ o a z, openOut o a ∈ l ∧ S a z ∧ Quot.mk _ z = x}
      {x | ∃ o a z, openOut o a ∈ l' ∧ S' a z ∧ Quot.mk _ z = x}} (hq : (relRestrict f hf).IsQuis)
    (hF : ∀ x, f (Quot.mk _ x) = Quot.mk _ (F x)) {T : List (Fin l.length)} (hT : T.Nodup)
    (hT' : ∀ i, i ∈ T) (hU : (T.map e).Nodup) (hU' : ∀ i, i ∈ T.map e) :
    ((h'.isModel.orientation h'.isNodalQuotient hU hU').map hq).toLine =
      ((∏ i, flipSign ((l.get i).mapSlots σ) (l'.get (e i)) : ℤˣ) : ℤ) •
        (h.isModel.orientation h.isNodalQuotient hT hT').toLine := by
  have hp : ∀ i, isPiece (l'.get (e i)) = isPiece (l.get i) := fun i =>
    (he i).isPiece_eq.trans (isPiece_mapSlots σ _)
  have hr : ∀ i, isRow (l'.get (e i)) = isRow (l.get i) := fun i =>
    (he i).isRow_eq.trans (isRow_mapSlots σ _)
  refine h.isModel.orientation_map h.isNodalQuotient h'.isModel h'.isNodalQuotient hq F hF e _ hfst
    hp hr (fun i => not_iff_not.1 ?_) (fun i g => ?_) (fun i hi => ?_) (fun i => ?_) hF' hT hT' hU hU'
  · rw [← ne_eq, ← ne_eq, h.itemPoints_ne_none (l.get_mem i), h'.itemPoints_ne_none (l'.get_mem _),
      hp, hr]
  · have hi := l.get_mem i
    have hex := h.exists_slot _ hi
    have hi' := he i
    generalize l.get i = x at *
    generalize l'.get (e i) = y at *
    cases x with
    | edge a b =>
      obtain ⟨z, hz⟩ := hex a (by simp [ends])
      obtain ⟨q, hq⟩ := hex b (by simp [ends])
      have hz' := hslot hz
      have hq' := hslot hq
      rw [h.itemPoints_edge hz hq]
      obtain rfl | ⟨w, w', -, hw, -⟩ | ⟨c, d, hc, rfl⟩ := hi'
      · rw [flipSign_self, mapSlots, h'.itemPoints_edge hz' hq']
        simp [jump]
      · cases hw
      · cases hc
        rw [h'.itemPoints_edge hq' hz', mapSlots, flipSign,
          if_neg (σ.injective.ne (h.ne_of_edge_mem hi))]
        simp [jump]
    | openOut o a =>
      obtain ⟨z, hz⟩ := hex a (by simp [ends])
      have hz' := hslot hz
      rw [h.itemPoints_openOut hz]
      obtain rfl | ⟨w, w', -, hw, -⟩ | ⟨c, d, hc, -⟩ := hi'
      · rw [flipSign_self, mapSlots, h'.itemPoints_openOut hz']
        simp [jump]
      · cases hw
      · cases hc
    | freeDisc | disc | annulus | closedIn | openIn =>
      obtain rfl | ⟨w, w', -, hw, rfl⟩ | ⟨c, d, hc, -⟩ := hi' <;>
        first | cases hc | simp [itemPoints, mapSlots, jump]
  · have hx := (h.itemPoints_ne_none (l.get_mem i)).not.1 (not_not.2 hi)
    generalize l.get i = x at hx ⊢
    cases x with
    | edge a b => exact absurd ⟨rfl, Bool.false_ne_true⟩ hx
    | freeDisc | disc | annulus | closedIn | openIn | openOut => rfl
  · rw [h.piece, h'.piece, hp, hr]

end IsSlotModel

end Supplements
