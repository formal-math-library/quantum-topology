import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeMoves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.ErasureMatch
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MatchedBlocks
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.PlaceMatch

/-!
# Local states of a triangle and of the slid triangle

Number the corners of a triangle `0`, `1`, `2`, running round it in either sense, and their slots
from the one on the side back to the previous corner, so that slots `0` and `1` bound the triangle
and slots `2` and `3` lead out. A
local state is recorded by the corners whose smoothing joins a side to a way out. Sliding carries
the places out of a triangle to those out of the slid one, and then two local states match as soon
as they join the six ways out alike, which is a finite question on twelve slots.
-/

namespace Canon.UnorientedVirtualTangleDiagram

open Sum BarNatan CategoryTheory

namespace Triangle

/-- A slot at a corner of a triangle. -/
abbrev Slot : Type := Fin 3 × Fin 4

/-- Slots `2` and `3` lead out of the triangle. -/
abbrev IsOut (x : Slot) : Prop := 2 ≤ (x.2 : ℕ)

/-- The sides of the triangle; the ways out stay. -/
def side (x : Slot) : Slot := ![(x.1 - 1, 1), (x.1 + 1, 0), x, x] x.2

/-- The smoothing with a side joined to a way out at the corners where `S` holds. -/
def partner (S : Fin 3 → Bool) (x : Slot) : Slot :=
  (x.1, if S x.1 then ![3, 2, 1, 0] x.2 else ![1, 0, 3, 2] x.2)

/-- Where sliding takes the slots. -/
def slide (x : Slot) : Slot :=
  ![(x.1 - 1, 1), (x.1 + 1, 0), (x.1 - 1, 3), (x.1 + 1, 2)] x.2

/-- A step along the smoothed triangle towards a way out. -/
def step (S : Fin 3 → Bool) (x : Slot) : Slot := if IsOut x then x else partner S (side x)

/-- The way out that a slot leads to, unless it lies on the small circle. -/
def exit (S : Fin 3 → Bool) (x : Slot) : Slot := (step S)^[3] x

/-- Two ways out are equal or the ends of one path. -/
abbrev Joined (S : Fin 3 → Bool) (y z : Slot) : Prop := z = y ∨ z = exit S (partner S y)

/-- Two ways out, read after `π`, are joined in one of two smoothings, in at most three steps. -/
abbrev JoinedEither (π : Slot → Slot) (S T : Fin 3 → Bool) (y z : Slot) : Prop :=
  ∃ v, (Joined S (π y) v ∨ Joined T (π y) v) ∧
    ∃ w, (Joined S v w ∨ Joined T v w) ∧ (Joined S w (π z) ∨ Joined T w (π z))

/-- All slots of `S` lead out, and along `π` each generator of its paths joins ways out that `S'`
joins. -/
abbrev Maps (π : Slot → Slot) (S S' : Fin 3 → Bool) : Prop :=
  ∀ x, IsOut (exit S x) ∧ Joined S' (π (exit S x)) (π (exit S (side x))) ∧
    Joined S' (π (exit S x)) (π (exit S (partner S x)))

/-- The smoothings have no small circle and join the ways out alike across the slide. -/
abbrev Matches (S S' : Fin 3 → Bool) : Prop :=
  Maps slide S S' ∧ Maps slide S' S

/-- The exits in two smoothings are joined in those of the slid triangle that go with them. -/
abbrev Agrees (S T S' T' : Fin 3 → Bool) : Prop :=
  ∀ x, JoinedEither slide S' T' (exit S x) (exit T x)

/-- Two matches and a changed corner of each, so that the edge between the one pair of states is
the edge between the other. -/
def EdgeMatches (S T S' T' : Fin 3 → Bool) (k k' : Fin 3) : Prop :=
  Matches S S' ∧ Matches T T' ∧ Agrees S T S' T' ∧ Agrees S' T' S T ∧ S k ≠ T k ∧
    S' k' ≠ T' k' ∧ JoinedEither slide S' T' (k, 2) (slide (k', 2))

instance (S S' : Fin 3 → Bool) : Decidable (Matches S S') := instDecidableAnd

instance (S T S' T' : Fin 3 → Bool) : Decidable (Agrees S T S' T') := Fintype.decidableForallFintype

instance (S T S' T' : Fin 3 → Bool) (k k' : Fin 3) : Decidable (EdgeMatches S T S' T' k k') := by
  unfold EdgeMatches
  infer_instance

theorem slide_slide (x : Slot) : slide (slide x) = x := by revert x; decide

theorem isOut_side {x : Slot} : IsOut (side x) ↔ IsOut x := by revert x; decide

theorem isOut_slide {x : Slot} : IsOut (slide x) ↔ IsOut x := by revert x; decide

theorem eq_zero_or_one_of_not_isOut {i : Fin 3} {r : Fin 4} (h : ¬IsOut (i, r)) :
    r = 0 ∨ r = 1 := by
  revert i r; decide

theorem exit_of_isOut (S : Fin 3 → Bool) {x : Slot} (hx : IsOut x) : exit S x = x := by
  simp [exit, step, hx]

/-- The corners of a local state in a layer: whether the third corner joins a side to a way out,
whether the first crossing is smoothed to `1` and whether the second one is. -/
abbrev corners (i : Bool) (q : Bool × Bool) : Fin 3 → Bool := ![q.1, !q.2, i]

/-- A state with the third corner outward matches the one with the first two corners exchanged. -/
theorem matches_layer : ∀ q : Bool × Bool, Matches (corners true q) (corners true q.swap) := by
  decide

/-- The middle states match. -/
theorem matches_middle :
    Matches (corners false (true, false)) (corners false (true, false)) := by decide

/-- The state of the layer that faces the middle one matches the two that open another corner. -/
theorem matches_opened : Matches (corners true (true, false)) (corners false (true, true)) ∧
    Matches (corners true (true, false)) (corners false (false, false)) := by decide

/-- Edges of the layer at one of the first two corners go to edges at the other. -/
theorem edgeMatches_layer : ∀ q q' : Bool × Bool, ∀ k : Fin 3, k ≠ 2 →
    (∀ j, corners true q' j = xor (corners true q j) (decide (j = k))) →
    EdgeMatches (corners true q) (corners true q') (corners true q.swap) (corners true q'.swap)
      k (1 - k) := by
  decide

/-- The states that open one corner of the small circle. -/
theorem opened_corners : corners false (true, true) = (fun l => decide (l = 0)) ∧
    corners false (false, false) = (fun l => decide (l = 1)) ∧
    corners true (false, true) = (fun l => decide (l = 2)) := by decide

/-- The edge between the middle state and the layer goes to an edge within the other layer. -/
theorem edgeMatches_into :
    EdgeMatches (corners false (true, false)) (corners true (true, false))
      (corners false (true, false)) (corners false (true, true)) 2 1 ∧
    EdgeMatches (corners true (true, false)) (corners false (true, false))
      (corners false (false, false)) (corners false (true, false)) 2 0 := by
  decide

/-- The small circle of the closed triangle opens at any corner. -/
theorem maps_closed : ∀ k : Fin 3,
    Maps id (fun i => decide (i = k)) (fun _ => false) ∧
      ∀ x, Joined (fun i => decide (i = k)) (exit (fun i => decide (i = k)) x)
        (exit (fun i => decide (i = k)) (partner (fun _ => false) x)) := by
  decide

end Triangle

open Triangle

variable {b : ℕ} {O : Type} [Fintype O] {D D' : UnorientedVirtualTangleDiagram b}
  {o : O ↪ Fin D.numCrossings} {o' : O ↪ Fin D'.numCrossings}
  {v : Fin 3 ↪ Fin D.numCrossings} {base : Fin 3 → Fin 4}
  {v' : Fin 3 ↪ Fin D'.numCrossings} {base' : Fin 3 → Fin 4}

variable {ε : Bool}

/-- Reads the slots at a corner clockwise if `ε` holds, keeping the pairs `0`, `1` and `2`, `3`. -/
def orientSlot (ε : Bool) (r : Fin 4) : Fin 4 := if ε then 1 - r else r

theorem orientSlot_orientSlot (ε : Bool) (r : Fin 4) : orientSlot ε (orientSlot ε r) = r := by
  revert ε r; decide

/-- The place of a slot at a corner: `base` is the first slot on the triangle in the anticlockwise
sense, and `ε` says whether the corners run clockwise. -/
abbrev cornerPlace (ε : Bool) (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4) (x : Slot) :
    D.Place :=
  inl (v x.1, base x.1 + orientSlot ε x.2)

/-- Three crossings bound a triangle and the others are outside. -/
structure IsTriangleFrame (ε : Bool) (o : O ↪ Fin D.numCrossings) (v : Fin 3 ↪ Fin D.numCrossings)
    (base : Fin 3 → Fin 4) : Prop where
  edge_side : ∀ x, ¬IsOut x → D.edge (cornerPlace ε v base x) = cornerPlace ε v base (side x)
  exists_outer_iff : ∀ c, (∃ i, o i = c) ↔ c ∉ Finset.univ.map v

/-- `S` records the corners at which the local state `σ` joins a side to a way out. -/
def ReadsState (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4)
    (σ : Finset (Fin D.numCrossings)) (S : Fin 3 → Bool) : Prop :=
  ∀ k, S k = true ↔ (v k ∈ σ ↔ (base k : ℕ) % 2 = 0)

/-- A bijection of places that slides a triangle. -/
structure IsTriangleSlide (ε : Bool) (o : O ↪ Fin D.numCrossings) (o' : O ↪ Fin D'.numCrossings)
    (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4) (v' : Fin 3 ↪ Fin D'.numCrossings)
    (base' : Fin 3 → Fin 4) (F : D.Place ≃ D'.Place) : Prop where
  frame : IsTriangleFrame ε o v base
  frame' : IsTriangleFrame ε o' v' base'
  numFreeCircles_eq : D.numFreeCircles = D'.numFreeCircles
  map_edge : ∀ x, F (D.edge x) = D'.edge (F x)
  map_outer : ∀ w, F (D.outerPlace o w) = D'.outerPlace o' w
  map_corner : ∀ x, F (cornerPlace ε v base x) = cornerPlace ε v' base' (slide x)

theorem cornerPlace_injective : Function.Injective (cornerPlace (D := D) ε v base) := by
  rintro ⟨k, r⟩ ⟨k', r'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (inl_injective h)
  obtain rfl := v.injective h₁
  exact Prod.ext rfl
    (Function.Involutive.injective (orientSlot_orientSlot ε) (add_left_cancel h₂))

namespace IsTriangleFrame

variable (hv : IsTriangleFrame ε o v base) {σ τ : Finset (Fin D.numCrossings)}
  {S T : Fin 3 → Bool}

include hv

omit [Fintype O] in
theorem outerPlace_ne (w : (O × Fin 4) ⊕ Fin b) (x : Slot) :
    D.outerPlace o w ≠ cornerPlace ε v base x := fun h =>
  (hv.exists_outer_iff _).1 ((D.exists_outerPlace_eq_inl _).1 ⟨w, h⟩)
    (Finset.mem_map_of_mem v (Finset.mem_univ _))

omit [Fintype O] in
/-- A place off the corners is an outer place. -/
theorem exists_outerPlace {x : D.Place} (hx : ∀ s, cornerPlace ε v base s ≠ x) :
    ∃ w, D.outerPlace o w = x := by
  rcases x with ⟨c, r⟩ | i
  · refine (D.exists_outerPlace_eq_inl _).2 ((hv.exists_outer_iff c).2 fun h => ?_)
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 h
    exact hx (k, orientSlot ε (r - base k))
      (congrArg (fun r' => (inl (v k, r') : D.Place)) (by simp [orientSlot_orientSlot]))
  · exact ⟨inr i, rfl⟩

theorem localPartner_of_forall_ne {x : D.Place} (hx : ∀ s, cornerPlace ε v base s ≠ x) :
    D.localPartner o σ x = x :=
  if_pos (hv.exists_outerPlace hx)

theorem localPartner_cornerPlace (hS : ReadsState v base σ S) (x : Slot) :
    D.localPartner o σ (cornerPlace ε v base x) = cornerPlace ε v base (partner S x) := by
  obtain ⟨k, r⟩ := x
  rw [cornerPlace, localPartner_inl hv.exists_outer_iff σ (Finset.mem_map_of_mem v
    (Finset.mem_univ k))]
  have key : ∀ (ε : Bool) (q r : Fin 4),
      let p := q + orientSlot ε r
      ((q : ℕ) % 2 = 0 → ![(3 : Fin 4), 2, 1, 0] p = q + orientSlot ε (![3, 2, 1, 0] r) ∧
        ![(1 : Fin 4), 0, 3, 2] p = q + orientSlot ε (![1, 0, 3, 2] r)) ∧
      (¬(q : ℕ) % 2 = 0 → ![(3 : Fin 4), 2, 1, 0] p = q + orientSlot ε (![1, 0, 3, 2] r) ∧
        ![(1 : Fin 4), 0, 3, 2] p = q + orientSlot ε (![3, 2, 1, 0] r)) := by decide
  obtain ⟨h₀, h₁⟩ := key ε (base k) r
  refine congrArg (fun r' => (inl (v k, r') : D.Place)) ?_
  show _ = base k + orientSlot ε (if S k then ![3, 2, 1, 0] r else ![1, 0, 3, 2] r)
  by_cases hq : (base k : ℕ) % 2 = 0 <;> by_cases hm : v k ∈ σ
  · rw [if_pos hm, if_pos ((hS k).2 (iff_of_true hm hq))]
    exact (h₀ hq).1
  · rw [if_neg hm, if_neg fun h => hm (((hS k).1 h).2 hq)]
    exact (h₀ hq).2
  · rw [if_pos hm, if_neg fun h => hq (((hS k).1 h).1 hm)]
    exact (h₁ hq).1
  · rw [if_neg hm, if_pos ((hS k).2 (iff_of_false hm hq))]
    exact (h₁ hq).2

theorem local_step (hS : ReadsState v base σ S) (x : Slot) :
    D.localSetoid o σ (cornerPlace ε v base x) (cornerPlace ε v base (step S x)) := by
  by_cases hx : IsOut x
  · rw [step, if_pos hx]
  · rw [step, if_neg hx]
    refine .trans _ _ _ (.rel _ _ (Or.inl (hv.edge_side x hx))) ?_
    exact .rel _ _ (Or.inr (hv.localPartner_cornerPlace hS _))

theorem local_exit (hS : ReadsState v base σ S) (x : Slot) :
    D.localSetoid o σ (cornerPlace ε v base x) (cornerPlace ε v base (exit S x)) :=
  .trans _ _ _ (hv.local_step hS x) (.trans _ _ _ (hv.local_step hS _) (hv.local_step hS _))

theorem local_of_joined (hS : ReadsState v base σ S) {y z : Slot} (h : Joined S y z) :
    D.localSetoid o σ (cornerPlace ε v base y) (cornerPlace ε v base z) := by
  rcases h with rfl | rfl
  · exact .refl _
  · exact .trans _ _ _ (.rel _ _ (Or.inr (hv.localPartner_cornerPlace hS y))) (hv.local_exit hS _)

theorem join_of_joinedEither (hS : ReadsState v base σ S) (hT : ReadsState v base τ T)
    {π : Slot → Slot} {y z : Slot} (h : JoinedEither π S T y z) :
    (D.localSetoid o σ ⊔ D.localSetoid o τ) (cornerPlace ε v base (π y))
      (cornerPlace ε v base (π z)) := by
  have key : ∀ y z, Joined S y z ∨ Joined T y z →
      (D.localSetoid o σ ⊔ D.localSetoid o τ) (cornerPlace ε v base y) (cornerPlace ε v base z) :=
    fun y z h => h.elim
      (fun h => (le_sup_left : D.localSetoid o σ ≤ _) (hv.local_of_joined hS h))
      fun h => (le_sup_right : D.localSetoid o τ ≤ _) (hv.local_of_joined hT h)
  obtain ⟨p, hp, q, hq, hz⟩ := h
  exact Setoid.trans' _ (key _ _ hp) (Setoid.trans' _ (key _ _ hq) (key _ _ hz))

/-- The two smoothings of a crossing join all its slots. -/
theorem join_slot (hS : ReadsState v base σ S) (hT : ReadsState v base τ T) {k : Fin 3}
    (hk : S k ≠ T k) (r r' : Fin 4) :
    (D.localSetoid o σ ⊔ D.localSetoid o τ) (cornerPlace ε v base (k, r))
      (cornerPlace ε v base (k, r')) := by
  have h₁ : ∀ r, (D.localSetoid o σ ⊔ D.localSetoid o τ) (cornerPlace ε v base (k, r))
      (cornerPlace ε v base (k, ![1, 0, 3, 2] r)) := fun r => by
    cases hs : S k
    · exact (le_sup_left : D.localSetoid o σ ≤ _) (.rel _ _ (Or.inr (by
        rw [hv.localPartner_cornerPlace hS, partner, hs]; rfl)))
    · have ht : T k = false := by cases h : T k <;> simp_all
      exact (le_sup_right : D.localSetoid o τ ≤ _) (.rel _ _ (Or.inr (by
        rw [hv.localPartner_cornerPlace hT, partner, ht]; rfl)))
  have h₂ : ∀ r, (D.localSetoid o σ ⊔ D.localSetoid o τ) (cornerPlace ε v base (k, r))
      (cornerPlace ε v base (k, ![3, 2, 1, 0] r)) := fun r => by
    cases hs : S k
    · have ht : T k = true := by cases h : T k <;> simp_all
      exact (le_sup_right : D.localSetoid o τ ≤ _) (.rel _ _ (Or.inr (by
        rw [hv.localPartner_cornerPlace hT, partner, ht]; rfl)))
    · exact (le_sup_left : D.localSetoid o σ ≤ _) (.rel _ _ (Or.inr (by
        rw [hv.localPartner_cornerPlace hS, partner, hs]; rfl)))
  suffices h : ∀ r, (D.localSetoid o σ ⊔ D.localSetoid o τ) (cornerPlace ε v base (k, r))
      (cornerPlace ε v base (k, 0)) from Setoid.trans' _ (h r) (Setoid.symm' _ (h r'))
  exact forall_fin_four 0 (Setoid.refl' _ _) (h₁ 1)
    (Setoid.trans' _ (h₁ 2) (h₂ 3)) (h₂ 3)

end IsTriangleFrame

open scoped Classical in
/-- Moves each corner place to the way out that it leads to. -/
noncomputable def toExit (ε : Bool) (v : Fin 3 ↪ Fin D.numCrossings) (base : Fin 3 → Fin 4)
    (S : Fin 3 → Bool) : D.Place → D.Place :=
  Function.extend (cornerPlace ε v base) (fun s => cornerPlace ε v base (exit S s)) id

theorem toExit_cornerPlace (S : Fin 3 → Bool) (s : Slot) :
    toExit (D := D) ε v base S (cornerPlace ε v base s) = cornerPlace ε v base (exit S s) :=
  cornerPlace_injective.extend_apply _ _ _

theorem toExit_of_forall_ne (S : Fin 3 → Bool) {x : D.Place}
    (hx : ∀ s, cornerPlace ε v base s ≠ x) : toExit ε v base S x = x :=
  Function.extend_apply' _ _ _ fun ⟨s, hs⟩ => hx s hs

omit [Fintype O] in
theorem IsTriangleFrame.toExit_edge (hv : IsTriangleFrame ε o v base) (S : Fin 3 → Bool)
    {x : D.Place} (hx : ∀ s, ¬IsOut s → cornerPlace ε v base s ≠ x) :
    toExit ε v base S x = x ∧ toExit ε v base S (D.edge x) = D.edge x := by
  have key : ∀ y, (∀ s, ¬IsOut s → cornerPlace ε v base s ≠ y) → toExit ε v base S y = y := by
    intro y hy
    by_cases h : ∃ s, cornerPlace ε v base s = y
    · obtain ⟨s, rfl⟩ := h
      by_cases hs : IsOut s
      · rw [toExit_cornerPlace, exit_of_isOut S hs]
      · exact absurd rfl (hy s hs)
    · exact toExit_of_forall_ne S (not_exists.1 h)
  refine ⟨key x hx, key _ fun s hs h => hx (side s) (fun h' => hs (isOut_side.1 h')) ?_⟩
  rw [← hv.edge_side s hs, h, D.edge_edge]

namespace IsTriangleSlide

variable {F : D.Place ≃ D'.Place} (hF : IsTriangleSlide ε o o' v base v' base' F)
  {σ τ : Finset (Fin D.numCrossings)} {σ' τ' : Finset (Fin D'.numCrossings)}
  {S T S' T' : Fin 3 → Bool}

include hF

omit [Fintype O] in
theorem symm : IsTriangleSlide ε o' o v' base' v base F.symm where
  frame := hF.frame'
  frame' := hF.frame
  numFreeCircles_eq := hF.numFreeCircles_eq.symm
  map_edge x := F.injective (by simp [hF.map_edge])
  map_outer w := F.injective (by simp [hF.map_outer])
  map_corner x := F.injective (by rw [F.apply_symm_apply, hF.map_corner, slide_slide])

omit [Fintype O] in
theorem forall_ne_map {x : D.Place} (hx : ∀ s, cornerPlace ε v base s ≠ x) (s : Slot) :
    cornerPlace ε v' base' s ≠ F x := fun h => hx (slide s) (F.injective (by
  rw [hF.map_corner, slide_slide, h]))

theorem local_of_joined (hS' : ReadsState v' base' σ' S') {y z : Slot}
    (h : Joined S' (slide y) (slide z)) :
    D'.localSetoid o' σ' (F (cornerPlace ε v base y)) (F (cornerPlace ε v base z)) := by
  rw [hF.map_corner, hF.map_corner]
  exact hF.frame'.local_of_joined hS' h

theorem placeMap (hS : ReadsState v base σ S) (hS' : ReadsState v' base' σ' S')
    (h : Maps slide S S') : PlaceMap o o' σ σ' (F ∘ toExit ε v base S) where
  map_outer w := by
    rw [Function.comp_apply, toExit_of_forall_ne S fun s h => hF.frame.outerPlace_ne w s h.symm,
      hF.map_outer]
  map_edge x := by
    by_cases hx : ∃ s, ¬IsOut s ∧ cornerPlace ε v base s = x
    · obtain ⟨s, hs, rfl⟩ := hx
      rw [hF.frame.edge_side s hs, Function.comp_apply, Function.comp_apply, toExit_cornerPlace,
        toExit_cornerPlace]
      exact hF.local_of_joined hS' (h s).2.1
    · obtain ⟨h₁, h₂⟩ := hF.frame.toExit_edge S (x := x) fun s hs e => hx ⟨s, hs, e⟩
      rw [Function.comp_apply, Function.comp_apply, h₁, h₂, hF.map_edge]
      exact .rel _ _ (Or.inl rfl)
  map_partner x := by
    by_cases hx : ∃ s, cornerPlace ε v base s = x
    · obtain ⟨s, rfl⟩ := hx
      rw [hF.frame.localPartner_cornerPlace hS, Function.comp_apply, Function.comp_apply,
        toExit_cornerPlace, toExit_cornerPlace]
      exact hF.local_of_joined hS' (h s).2.2
    · rw [hF.frame.localPartner_of_forall_ne (not_exists.1 hx)]

theorem left_inv (hS : ReadsState v base σ S) (h : Maps slide S S') (x : D.Place) :
    D.localSetoid o σ x ((F.symm ∘ toExit ε v' base' S') ((F ∘ toExit ε v base S) x)) := by
  by_cases hx : ∃ s, cornerPlace ε v base s = x
  · obtain ⟨s, rfl⟩ := hx
    simp only [Function.comp_apply, toExit_cornerPlace, hF.map_corner]
    rw [exit_of_isOut S' (isOut_slide.2 (h s).1), hF.symm.map_corner, slide_slide]
    exact hF.frame.local_exit hS s
  · simp only [Function.comp_apply, toExit_of_forall_ne S (not_exists.1 hx),
      toExit_of_forall_ne S' (hF.forall_ne_map (not_exists.1 hx)), F.symm_apply_apply]
    exact .refl _

/-- Local states that join the ways out alike match. -/
theorem placeEquiv (hσ : ∀ i, o i ∉ σ) (hσ' : ∀ i, o' i ∉ σ') (hS : ReadsState v base σ S)
    (hS' : ReadsState v' base' σ' S') (h : Matches S S') :
    PlaceEquiv o o' σ σ' (F ∘ toExit ε v base S) (F.symm ∘ toExit ε v' base' S') :=
  ⟨hσ, hσ', hF.numFreeCircles_eq, hF.placeMap hS hS' h.1, hF.symm.placeMap hS' hS h.2,
    hF.left_inv hS h.1, hF.symm.left_inv hS' h.2⟩

theorem maps_agree (hS' : ReadsState v' base' σ' S') (hT' : ReadsState v' base' τ' T')
    (h : Agrees S T S' T') (x : D.Place) :
    (D'.localSetoid o' σ' ⊔ D'.localSetoid o' τ') ((F ∘ toExit ε v base S) x)
      ((F ∘ toExit ε v base T) x) := by
  by_cases hx : ∃ s, cornerPlace ε v base s = x
  · obtain ⟨s, rfl⟩ := hx
    simp only [Function.comp_apply, toExit_cornerPlace, hF.map_corner]
    exact hF.frame'.join_of_joinedEither hS' hT' (h s)
  · simp only [Function.comp_apply, toExit_of_forall_ne _ (not_exists.1 hx)]
    exact Setoid.refl' _ _

theorem join_le (hS : ReadsState v base σ S) (hT : ReadsState v base τ T)
    (hS' : ReadsState v' base' σ' S') (hT' : ReadsState v' base' τ' T') (hm : Maps slide S S')
    (hm₁ : Maps slide T T') (ha : Agrees S T S' T') :
    D.localSetoid o σ ⊔ D.localSetoid o τ ≤
      (D'.localSetoid o' σ' ⊔ D'.localSetoid o' τ').comap (F ∘ toExit ε v base S) := by
  have hsσ : D.localSetoid o σ ≤ (D'.localSetoid o' σ').comap (F ∘ toExit ε v base S) :=
    fun x y e => (hF.placeMap hS hS' hm).localSetoid e
  have hsτ : D.localSetoid o τ ≤ (D'.localSetoid o' τ').comap (F ∘ toExit ε v base T) :=
    fun x y e => (hF.placeMap hT hT' hm₁).localSetoid e
  have hagree := hF.maps_agree hS' hT' ha
  generalize F ∘ toExit ε v base S = f at hsσ hagree ⊢
  generalize F ∘ toExit ε v base T = f₁ at hsτ hagree
  refine sup_le (fun x y e => (le_sup_left : D'.localSetoid o' σ' ≤ _) (hsσ e)) fun x y e => ?_
  show (D'.localSetoid o' σ' ⊔ D'.localSetoid o' τ') (f x) (f y)
  exact Setoid.trans' _ (hagree x) (Setoid.trans' _
    ((le_sup_right : D'.localSetoid o' τ' ≤ _) (hsτ e)) (Setoid.symm' _ (hagree y)))

theorem join_changed (hS : ReadsState v base σ S) (hT : ReadsState v base τ T)
    (hS' : ReadsState v' base' σ' S') (hT' : ReadsState v' base' τ' T') (hm : Maps slide S S')
    (hm₁ : Maps slide T T') (ha : Agrees S T S' T') {k k' : Fin 3} (hne : S k ≠ T k)
    (hne' : S' k' ≠ T' k') (hj : JoinedEither slide S' T' (k, 2) (slide (k', 2))) (r r' : Fin 4) :
    (D'.localSetoid o' σ' ⊔ D'.localSetoid o' τ')
      ((F ∘ toExit ε v base S) (cornerPlace ε v base (k, r)))
          (cornerPlace ε v' base' (k', r')) := by
  have h₂ : (F ∘ toExit ε v base S) (cornerPlace ε v base (k, 2)) =
      cornerPlace ε v' base' (slide (k, 2)) := by
    rw [Function.comp_apply, toExit_cornerPlace, exit_of_isOut S (le_refl _), hF.map_corner]
  refine Setoid.trans' _ (hF.join_le hS hT hS' hT' hm hm₁ ha (hF.frame.join_slot hS hT hne r 2)) ?_
  rw [h₂]
  refine Setoid.trans' _ ?_ (hF.frame'.join_slot hS' hT' hne' 2 r')
  have h₃ := hF.frame'.join_of_joinedEither hS' hT' hj
  rwa [slide_slide] at h₃

/-- A changed corner goes to the changed corner of the slid triangle. -/
theorem exists_changed (hS : ReadsState v base σ S) (hT : ReadsState v base τ T)
    (hS' : ReadsState v' base' σ' S') (hT' : ReadsState v' base' τ' T') (hm : Maps slide S S')
    (hm₁ : Maps slide T T') (ha : Agrees S T S' T') {k k' : Fin 3} (hk : τ \ σ = {v k})
    (hk' : τ' \ σ' = {v' k'}) (hne : S k ≠ T k) (hne' : S' k' ≠ T' k')
    (hj : JoinedEither slide S' T' (k, 2) (slide (k', 2))) :
    ∃ δ : {c // c ∈ τ \ σ} ≃ {c // c ∈ τ' \ σ'}, ∀ c,
      (D'.localSetoid o' σ' ⊔ D'.localSetoid o' τ') ((F ∘ toExit ε v base S) (inl (c.1, 0)))
        (inl ((δ c).1, 0)) := by
  have hu : ∀ c : {c // c ∈ τ \ σ}, c.1 = v k := fun c => Finset.mem_singleton.1 (hk ▸ c.2)
  have hu' : ∀ c : {c // c ∈ τ' \ σ'}, c.1 = v' k' := fun c =>
    Finset.mem_singleton.1 (hk' ▸ c.2)
  refine ⟨{
      toFun := fun _ => ⟨v' k', hk' ▸ Finset.mem_singleton_self _⟩
      invFun := fun _ => ⟨v k, hk ▸ Finset.mem_singleton_self _⟩
      left_inv := fun c => Subtype.ext (hu c).symm
      right_inv := fun c => Subtype.ext (hu' c).symm }, fun c => ?_⟩
  have h := hF.join_changed hS hT hS' hT' hm hm₁ ha hne hne' hj (orientSlot ε (-base k))
    (orientSlot ε (-base' k'))
  simp only [cornerPlace, orientSlot_orientSlot, add_neg_cancel] at h
  rw [hu c]
  exact h

end IsTriangleSlide

section Morphisms

variable {O : Type} [Fintype O] [LinearOrder O] {o : O ↪ Fin D.numCrossings}
  {o' : O ↪ Fin D'.numCrossings} {F : D.Place ≃ D'.Place}
  {σ τ : Finset (Fin D.numCrossings)} {σ' τ' : Finset (Fin D'.numCrossings)}
  {S T S' T' : Fin 3 → Bool}

/-- Matched local states of the two triangles carry an edge to an edge, as morphisms. -/
theorem IsTriangleSlide.stateSaddle_comp_iso₀ (hF : IsTriangleSlide ε o o' v base v' base' F)
    (hσ : ∀ i, o i ∉ σ) (hσ' : ∀ i, o' i ∉ σ') (hτ : ∀ i, o i ∉ τ)
    (hτ' : ∀ i, o' i ∉ τ') (hS : ReadsState v base σ S) (hT : ReadsState v base τ T)
    (hS' : ReadsState v' base' σ' S') (hT' : ReadsState v' base' τ' T') {k k' : Fin 3}
    (h : EdgeMatches S T S' T' k k') (hk : τ \ σ = {v k}) (hk' : τ' \ σ' = {v' k'})
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) {R : Type*} [CommRing R]
    {B B' : Finset O} (hB : D.joinState o σ B ⋖ D.joinState o τ B')
    (hB' : D'.joinState o' σ' B ⋖ D'.joinState o' τ' B') :
    UndottedCob.ofCobordism (stateSaddle hD hB) (isUndotted_stateSaddle hD hB) ≫
        ((hF.placeEquiv hτ hτ' hT hT' h.2.1).localMatch.iso₀ (k := R) hD hD' B').hom =
      ((hF.placeEquiv hσ hσ' hS hS' h.1).localMatch.iso₀ hD hD' B).hom ≫
        UndottedCob.ofCobordism (stateSaddle hD' hB') (isUndotted_stateSaddle hD' hB') :=
  LocalMatch.comp_iso₀_of_map _ _ hD hD' hB hB'
    ((hF.placeEquiv hσ hσ' hS hS' h.1).map_sweepComponents (hF.placeEquiv hτ hτ' hT hT' h.2.1)
      (hF.maps_agree hS' hT' h.2.2.1) (hF.symm.maps_agree hS hT h.2.2.2.1)
      (hF.exists_changed hS hT hS' hT' h.1.1 h.2.1.1 h.2.2.1 hk hk' h.2.2.2.2.1 h.2.2.2.2.2.1
        h.2.2.2.2.2.2) hD hD' B B')

end Morphisms

/-- The small circle of a closed triangle is cut by opening any corner. -/
theorem IsTriangleFrame.isCut [DecidableEq O] (hv : IsTriangleFrame ε o v base)
    {σ τ : Finset (Fin D.numCrossings)} {k : Fin 3} (hS : ReadsState v base σ fun _ => false)
    (hT : ReadsState v base τ fun i => decide (i = k)) :
    IsCut o σ τ (cornerPlace ε v base (0, 0)) (toExit ε v base fun i => decide (i = k)) := by
  set T : Fin 3 → Bool := fun i => decide (i = k)
  obtain ⟨hm, hle⟩ := maps_closed k
  let P : D.Place → Prop := fun x => ∃ s, ¬IsOut s ∧ cornerPlace ε v base s = x
  have hPe : ∀ x, P x → P (D.edge x) := by
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨side s, fun h => hs (isOut_side.1 h), (hv.edge_side s hs).symm⟩
  have hPp : ∀ x, P x → P (D.localPartner o σ x) := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨_, ?_, (hv.localPartner_cornerPlace hS s).symm⟩
    revert s; decide
  have hclass : ∀ x, D.localSetoid o σ (cornerPlace ε v base (0, 0)) x → P x := by
    have hker : D.localSetoid o σ ≤ Setoid.ker P := by
      refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl) <;> refine propext ?_
      · exact ⟨hPe x, fun h => D.edge_edge x ▸ hPe _ h⟩
      · exact ⟨hPp x, fun h => D.localPartner_involutive o σ x ▸ hPp _ h⟩
    exact fun x h => (iff_of_eq (hker h)).1 ⟨(0, 0), by decide, rfl⟩
  have hinner : ∀ s, ¬IsOut s →
      D.localSetoid o σ (cornerPlace ε v base (0, 0)) (cornerPlace ε v base s) := by
    have h01 : ∀ i, D.localSetoid o σ (cornerPlace ε v base (i, 0)) (cornerPlace ε v base (i, 1)) :=
      fun i => .rel _ _ (Or.inr (hv.localPartner_cornerPlace hS (i, 0)))
    have h10 : ∀ i, D.localSetoid o σ (cornerPlace ε v base (i, 1))
        (cornerPlace ε v base (i + 1, 0)) := fun i =>
      .rel _ _ (Or.inl (hv.edge_side (i, 1) (by simp [IsOut])))
    have e₁ := (D.localSetoid o σ).trans' (h01 0) (h10 0)
    have e₂ := (D.localSetoid o σ).trans' e₁ ((D.localSetoid o σ).trans' (h01 1) (h10 1))
    rintro ⟨i, r⟩ hs
    obtain rfl | rfl := eq_zero_or_one_of_not_isOut hs
    · fin_cases i
      exacts [.refl _, e₁, e₂]
    · fin_cases i
      exacts [h01 0, .trans _ _ _ e₁ (h01 1), .trans _ _ _ e₂ (h01 2)]
  have hφ : ∀ x, ¬P x → toExit ε v base T x = x := fun x hx =>
    (hv.toExit_edge T fun s hs e => hx ⟨s, hs, e⟩).1
  refine
    { closed := fun w h => ?_
      le := ?_
      fixed := fun x hx => hφ x fun ⟨s, hs, e⟩ => hx (e ▸ hinner s hs)
      rel := ?_
      rel_self := fun x => ?_
      not_rel := fun x h => ?_ }
  · obtain ⟨s, -, hs⟩ := hclass _ h
    exact hv.outerPlace_ne w s hs.symm
  · refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    · exact .rel _ _ (Or.inl rfl)
    · by_cases hx : ∃ s, cornerPlace ε v base s = x
      · obtain ⟨s, rfl⟩ := hx
        rw [hv.localPartner_cornerPlace hS]
        exact .trans _ _ _ (hv.local_exit hT s) (.trans _ _ _ (hv.local_of_joined hT (hle s))
          (.symm _ _ (hv.local_exit hT _)))
      · rw [hv.localPartner_of_forall_ne (not_exists.1 hx)]
  · refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl) <;> show D.localSetoid o σ (toExit ε v base T _) (toExit ε v base T _)
    · by_cases hx : P x
      · obtain ⟨s, hs, rfl⟩ := hx
        rw [hv.edge_side s hs, toExit_cornerPlace, toExit_cornerPlace]
        exact hv.local_of_joined hS (hm s).2.1
      · obtain ⟨h₁, h₂⟩ := hv.toExit_edge T (x := x) fun s hs e => hx ⟨s, hs, e⟩
        rw [h₁, h₂]
        exact .rel _ _ (Or.inl rfl)
    · by_cases hx : ∃ s, cornerPlace ε v base s = x
      · obtain ⟨s, rfl⟩ := hx
        rw [hv.localPartner_cornerPlace hT, toExit_cornerPlace, toExit_cornerPlace]
        exact hv.local_of_joined hS (hm s).2.2
      · rw [hv.localPartner_of_forall_ne (not_exists.1 hx)]
  · by_cases hx : ∃ s, cornerPlace ε v base s = x
    · obtain ⟨s, rfl⟩ := hx
      rw [toExit_cornerPlace]
      exact hv.local_exit hT s
    · rw [toExit_of_forall_ne T (not_exists.1 hx)]
  · obtain ⟨s, hs, he⟩ := hclass _ h
    by_cases hx : ∃ s', cornerPlace ε v base s' = x
    · obtain ⟨s', rfl⟩ := hx
      rw [toExit_cornerPlace] at he
      exact hs (cornerPlace_injective he ▸ (hm s').1)
    · rw [toExit_of_forall_ne T (not_exists.1 hx)] at he
      exact hx ⟨s, he⟩

section Code

variable {a c d : Fin D.numCrossings} {s t u : Fin 4}

/-- The corners of a triangle. -/
def IsTriangle.corner (h : D.IsTriangle a d c s t u) : Fin 3 ↪ Fin D.numCrossings :=
  ⟨![a, d, c], fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h.1, h.1.symm, h.2.1, h.2.1.symm, h.2.2.1, h.2.2.1.symm]⟩

omit [Fintype O] in
theorem IsTriangle.corner_apply (h : D.IsTriangle a d c s t u) (i : Fin 3) :
    h.corner i = ![a, d, c] i :=
  rfl

omit [Fintype O] in
theorem IsTriangle.isTriangleFrame (h : D.IsTriangle a d c s t u)
    (ho : ∀ x, (∃ i, o i = x) ↔ x ≠ a ∧ x ≠ d ∧ x ≠ c) :
    IsTriangleFrame false o h.corner ![s + 3, t, u] where
  edge_side := by
    obtain ⟨-, -, -, h₁, h₂, h₃, -, -⟩ := id h
    have h₁' := congrArg D.edge h₁
    have h₂' := congrArg D.edge h₂
    have h₃' := congrArg D.edge h₃
    rw [D.edge_edge] at h₁' h₂' h₃'
    have key : ∀ q : Fin 4, q + 3 + 1 = q := by decide
    rintro ⟨i, r⟩ hr
    obtain rfl | rfl := eq_zero_or_one_of_not_isOut hr
    all_goals rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;>
      simp [cornerPlace, orientSlot, orientSlot, h.corner_apply, side, key, h₁, h₂, h₃, ← h₁',
          ← h₂', ← h₃']
  exists_outer_iff x := by
    rw [ho]
    simp [h.corner_apply, Fin.exists_fin_succ, eq_comm]

omit [Fintype O] in
/-- The third move slides a triangle. -/
theorem IsTriangle.isTriangleSlide (h : D.IsTriangle a d c s t u)
    (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (hfree : D.numFreeCircles = D'.numFreeCircles)
    (hedge : ∀ x, Sum.map (Prod.map e id) id (D.triangleSlide a d c s t u (D.edge x)) =
      D'.edge (Sum.map (Prod.map e id) id (D.triangleSlide a d c s t u x)))
    (ho : ∀ x, (∃ i, o i = x) ↔ x ≠ a ∧ x ≠ d ∧ x ≠ c) :
    IsTriangleSlide false o (o.trans e.toEmbedding) h.corner ![s + 3, t, u]
      (h.corner.trans e.toEmbedding) ![s + 1, t + 2, u + 2]
      ((D.triangleSlide a d c s t u).trans
        ((e.prodCongr (Equiv.refl (Fin 4))).sumCongr (Equiv.refl (Fin b)))) := by
  set G : D.Place ≃ D'.Place := (D.triangleSlide a d c s t u).trans
    ((e.prodCongr (Equiv.refl (Fin 4))).sumCongr (Equiv.refl (Fin b))) with hG
  have hne := h.1
  have hne' := h.2.1
  have hne'' := h.2.2.1
  have hq : ∀ q : Fin 4, q + 3 + 1 = q ∧ q + 3 + 2 = q + 1 ∧ q + 3 + 3 = q + 2 ∧
      q + 1 + 1 = q + 2 ∧ q + 1 + 2 = q + 3 ∧ q + 1 + 3 = q ∧ q + 2 + 1 = q + 3 ∧
      q + 2 + 2 = q ∧ q + 2 + 3 = q + 1 ∧ q ≠ q + 1 ∧ q ≠ q + 2 ∧ q ≠ q + 3 ∧ q + 1 ≠ q + 2 ∧
      q + 1 ≠ q + 3 ∧ q + 2 ≠ q + 3 := by decide
  have hcorner : ∀ x, G (cornerPlace false h.corner ![s + 3, t, u] x) =
      cornerPlace false (h.corner.trans e.toEmbedding) ![s + 1, t + 2, u + 2] (slide x) := by
    rintro ⟨i, r⟩
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl | rfl | rfl <;>
      rcases (by decide : ∀ r : Fin 4, r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) r with
        rfl | rfl | rfl | rfl <;>
      simp [hG, cornerPlace, orientSlot, h.corner_apply, slide, triangleSlide, Equiv.swap_apply_def,
        hq s, hq t, hq u, hne, hne.symm, hne', hne'.symm, hne'', hne''.symm]
  have hedge' : ∀ x, G (D.edge x) = D'.edge (G x) := hedge
  have hframe := h.isTriangleFrame ho
  refine ⟨hframe, ⟨fun x hx => ?_, fun y => ?_⟩, hfree, hedge', fun w => ?_, hcorner⟩
  · obtain ⟨z, rfl⟩ : ∃ z, slide z = x := ⟨slide x, slide_slide x⟩
    have hz : ¬IsOut z := fun h => hx (isOut_slide.2 h)
    rw [← hcorner, ← hedge', hframe.edge_side z hz, hcorner]
    congr 1
    revert z; decide
  · obtain ⟨x, rfl⟩ := e.surjective y
    simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, e.apply_eq_iff_eq,
      Finset.mem_map, Finset.mem_univ, true_and]
    rw [hframe.exists_outer_iff]
    simp
  · rcases w with ⟨i, r⟩ | j
    · obtain ⟨h₁, h₂, h₃⟩ := (ho (o i)).1 ⟨i, rfl⟩
      simp [hG, triangleSlide, Equiv.swap_apply_def, h₁, h₂, h₃]
    · simp [hG, triangleSlide]

end Code

end Canon.UnorientedVirtualTangleDiagram
