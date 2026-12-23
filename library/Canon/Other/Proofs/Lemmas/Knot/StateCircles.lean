import Canon.Other.Proofs.Knot.Diagram.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic


/-!
# Circles of the states of a diagram code

`closureUnder` is the class of the generated equivalence. Changing the smoothing at one crossing
changes the number of state circles by at most one, and lowers it by exactly one when the two arcs
at the crossing lie on different circles.
-/

open Finset

namespace Setoid

variable {H : Type*} [Finite H]

/-- A coarser equivalence has at most as many classes. -/
theorem card_quotient_le_of_le_o {R R' : Setoid H} (h : R ≤ R') :
    Nat.card (Quotient R') ≤ Nat.card (Quotient R) :=
  Nat.card_le_card_of_surjective (Quotient.map' id h) fun q =>
    Quotient.inductionOn' q fun x => ⟨Quotient.mk'' x, rfl⟩

/-- Identifying one further pair of points lowers the number of classes by at most one. -/
theorem card_quotient_le_sup_add_one (R : Setoid H) (a c : H) :
    Nat.card (Quotient R) ≤
      Nat.card (Quotient (R ⊔ Relation.EqvGen.setoid fun x y => x = a ∧ y = c)) + 1 := by
  classical
  set R' := R ⊔ Relation.EqvGen.setoid fun x y => x = a ∧ y = c
  -- send the class of `c` to the extra point, every other class to its image
  let F : Quotient R → Option (Quotient R') := fun q =>
    if q = Quotient.mk'' c then none else some (Quotient.map' id (fun _ _ h => (le_sup_left : R ≤ R') h) q)
  let g : H → Quotient R := fun x => if R x c then Quotient.mk'' a else Quotient.mk'' x
  have hg : R' ≤ Setoid.ker g := by
    refine sup_le (fun x y hxy => ?_) (Setoid.eqvGen_le ?_)
    · show g x = g y
      have : R x c ↔ R y c := ⟨fun h => R.trans' (R.symm' hxy) h, fun h => R.trans' hxy h⟩
      simp only [g, this]
      split_ifs
      · rfl
      · exact Quotient.sound' hxy
    · rintro x y ⟨rfl, rfl⟩
      show g x = g y
      simp only [g, R.refl' y, if_true]
      split_ifs <;> rfl
  have hF : Function.Injective F := by
    intro p q hpq
    induction p using Quotient.inductionOn' with | _ x => ?_
    induction q using Quotient.inductionOn' with | _ y => ?_
    simp only [F] at hpq
    split_ifs at hpq with hx hy hy
    · rw [hx, hy]
    · have h : g x = g y := hg (Quotient.exact' (Option.some.inj hpq))
      have hx' : ¬ R x c := fun h => hx (Quotient.sound' h)
      have hy' : ¬ R y c := fun h => hy (Quotient.sound' h)
      simpa [g, hx', hy'] using h
  calc Nat.card (Quotient R) ≤ Nat.card (Option (Quotient R')) :=
        Nat.card_le_card_of_injective F hF
    _ = _ := Finite.card_option

/-- If two equivalences agree once one pair is identified, their class numbers differ by at most
one. -/
theorem card_quotient_le_add_one {R R' : Setoid H} (a c : H)
    (h : R' ≤ R ⊔ Relation.EqvGen.setoid fun x y => x = a ∧ y = c) :
    Nat.card (Quotient R) ≤ Nat.card (Quotient R') + 1 :=
  (card_quotient_le_sup_add_one R a c).trans (Nat.add_le_add_right (card_quotient_le_of_le_o h) 1)

/-- An equivalence that identifies a further pair has fewer classes. -/
theorem card_quotient_lt_of_rel {R R' : Setoid H} (h : R ≤ R') {a c : H} (hn : ¬ R a c)
    (hr : R' a c) : Nat.card (Quotient R') < Nat.card (Quotient R) := by
  refine lt_of_le_of_ne (card_quotient_le_of_le_o h) fun he => hn ?_
  have hb := (Nat.bijective_iff_surjective_and_card (Quotient.map' id h)).2
    ⟨fun q => Quotient.inductionOn' q fun x => ⟨Quotient.mk'' x, rfl⟩, he.symm⟩
  exact Quotient.exact' (hb.1 (show Quotient.map' id h (Quotient.mk'' a) =
    Quotient.map' id h (Quotient.mk'' c) from Quotient.sound' hr))

/-- In the union of two perfect matchings `σ` and `τ`, the ends of one edge of `σ` stay connected
when that edge is removed. -/
theorem eqvGen_of_matchings {σ τ : H → H} (hσ : σ.Involutive) (hσ' : ∀ x, σ x ≠ x)
    (hτ : τ.Involutive) (hτ' : ∀ x, τ x ≠ x) (a : H) :
    Relation.EqvGen (fun x y => τ x = y ∨ σ x = y ∧ x ≠ a ∧ x ≠ σ a) a (σ a) := by
  classical
  have := Fintype.ofFinite H
  set r := fun x y => τ x = y ∨ σ x = y ∧ x ≠ a ∧ x ≠ σ a
  by_contra hne
  have parity : ∀ (S : Finset H) (f : H → H), f.Involutive → (∀ x, f x ≠ x) →
      (∀ x ∈ S, f x ∈ S) → Even S.card := by
    intro S f hf hf' hS
    have h : ∑ _x ∈ S, (1 : ZMod 2) = 0 :=
      Finset.sum_involution (fun x _ => f x) (fun _ _ => by decide) (fun x _ _ => hf' x)
        (fun x hx => hS x hx) (fun x _ => hf x)
    simp only [Finset.sum_const, nsmul_one] at h
    exact even_iff_two_dvd.2 ((ZMod.natCast_eq_zero_iff_even).1 h |>.two_dvd)
  let S : Finset H := univ.filter fun x => Relation.EqvGen r a x
  have hmem : ∀ x, x ∈ S ↔ Relation.EqvGen r a x := fun x => by simp [S]
  have h1 : Even S.card := parity S τ hτ hτ' fun x hx =>
    (hmem _).2 (.trans _ _ _ ((hmem x).1 hx) (.rel _ _ (Or.inl rfl)))
  have ha : a ∈ S := (hmem a).2 (.refl a)
  have h2 : Even (S.erase a).card := parity _ σ hσ hσ' fun x hx => by
    obtain ⟨hxa, hx⟩ := mem_erase.1 hx
    have hxa' : x ≠ σ a := fun h => hne (h ▸ (hmem x).1 hx)
    refine mem_erase.2 ⟨fun h => hxa' ?_, (hmem _).2 (.trans _ _ _ ((hmem x).1 hx)
      (.rel _ _ (Or.inr ⟨rfl, hxa, hxa'⟩)))⟩
    rw [← h, hσ]
  rw [card_erase_of_mem ha] at h2
  have := card_pos.2 ⟨a, ha⟩
  obtain ⟨m, hm⟩ := h1
  obtain ⟨k, hk⟩ := h2
  omega

end Setoid

namespace Canon

section Closure

variable {α : Type*}

/-- The equivalence generated by two maps. -/
abbrev generatedSetoid (f g : α → α) : Setoid α :=
  Relation.EqvGen.setoid fun x y => f x = y ∨ g x = y

variable [Fintype α] [DecidableEq α]

/-- `closureUnder` is the class of a point, when the maps are injective. -/
theorem mem_closureUnder_iff {f g : α → α} (hf : f.Injective) (hg : g.Injective) {x y : α} :
    y ∈ closureUnder f g x ↔ generatedSetoid f g x y := by
  classical
  set G : Finset α → Finset α := fun S => S ∪ S.image f ∪ S.image g
  have hsub : ∀ S, S ⊆ G S := fun S => subset_union_left.trans subset_union_left
  constructor
  · intro hy
    have key : ∀ k, ∀ z ∈ G^[k] {x}, generatedSetoid f g x z := by
      intro k
      induction k with
      | zero => intro z hz; simp only [Function.iterate_zero, id_eq, mem_singleton] at hz
                exact hz ▸ .refl _
      | succ k ih =>
        intro z hz
        rw [Function.iterate_succ_apply'] at hz
        simp only [G, mem_union, mem_image] at hz
        rcases hz with (hz | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
        · exact ih z hz
        · exact .trans _ _ _ (ih w hw) (.rel _ _ (Or.inl rfl))
        · exact .trans _ _ _ (ih w hw) (.rel _ _ (Or.inr rfl))
    exact key _ y hy
  · intro hy
    -- the iteration is stationary after `card α` steps
    have grow : ∀ k, G (G^[k] {x}) = G^[k] {x} ∨ k + 1 ≤ (G^[k] {x}).card := by
      intro k
      induction k with
      | zero => right; simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        rcases ih with h | h
        · left; rw [h, h]
        · by_cases he : G (G^[k] {x}) = G^[k] {x}
          · left; rw [he, he]
          · right
            have := card_lt_card ((hsub _).lt_of_ne (Ne.symm he))
            omega
    have fixed : G (closureUnder f g x) = closureUnder f g x := by
      rcases grow (Fintype.card α) with h | h
      · exact h
      · have := card_le_univ (G^[Fintype.card α] {x}); omega
    set C := closureUnder f g x
    have hx : x ∈ C := by
      have : ∀ k, x ∈ G^[k] {x} := fun k => by
        induction k with
        | zero => simp
        | succ k ih => rw [Function.iterate_succ_apply']; exact hsub _ ih
      exact this _
    have back : ∀ h : α → α, h.Injective → C.image h ⊆ C → ∀ z, h z ∈ C → z ∈ C := by
      intro h hh hs z hz
      have he : C.image h = C :=
        eq_of_subset_of_card_le hs (card_image_of_injective C hh).ge
      rw [← he] at hz
      obtain ⟨w, hw, hwz⟩ := mem_image.1 hz
      exact hh hwz ▸ hw
    have hCf : C.image f ⊆ C := fun z hz => fixed ▸ by simp only [G, mem_union]; tauto
    have hCg : C.image g ⊆ C := fun z hz => fixed ▸ by simp only [G, mem_union]; tauto
    have hiff : ∀ a b, generatedSetoid f g a b → (a ∈ C ↔ b ∈ C) := by
      intro a b hab
      induction hab with
      | rel a b h =>
        rcases h with rfl | rfl
        · exact ⟨fun ha => hCf (mem_image_of_mem f ha), back f hf hCf a⟩
        · exact ⟨fun ha => hCg (mem_image_of_mem g ha), back g hg hCg a⟩
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hiff x y hy).1 hx

/-- `numClassesUnder` counts the classes of the generated equivalence. -/
theorem numClassesUnder_eq_card_quotient {f g : α → α} (hf : f.Injective) (hg : g.Injective) :
    numClassesUnder f g = Nat.card (Quotient (generatedSetoid f g)) := by
  classical
  have hker : ∀ x y, closureUnder f g x = closureUnder f g y ↔ generatedSetoid f g x y := by
    intro x y
    constructor
    · intro h
      rw [← mem_closureUnder_iff hf hg, h, mem_closureUnder_iff hf hg]
    · intro h
      ext z
      simp only [mem_closureUnder_iff hf hg]
      exact ⟨fun hz => .trans _ _ _ (.symm _ _ h) hz, fun hz => .trans _ _ _ h hz⟩
  let F : Quotient (generatedSetoid f g) → ↥(univ.image (closureUnder f g)) :=
    Quotient.lift (fun x => ⟨closureUnder f g x, mem_image_of_mem _ (mem_univ x)⟩)
      fun a b h => Subtype.ext ((hker a b).2 h)
  rw [numClassesUnder, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine (Nat.card_eq_of_bijective F ⟨?_, ?_⟩).symm
  · intro p q h
    induction p using Quotient.inductionOn with | _ a => ?_
    induction q using Quotient.inductionOn with | _ b => ?_
    exact Quotient.sound ((hker a b).1 (congrArg Subtype.val h))
  · rintro ⟨C, hC⟩
    obtain ⟨a, -, rfl⟩ := mem_image.1 hC
    exact ⟨Quotient.mk _ a, rfl⟩

end Closure

namespace UnorientedDiagram

variable (D : UnorientedDiagram) (B : Finset (Fin D.numCrossings))

/-- Smoothing arcs pair the slots. -/
theorem smoothPartner_involutive : Function.Involutive (D.smoothPartner B) := by
  rintro ⟨c, s⟩
  by_cases h : c ∈ B <;> simp only [smoothPartner, h, if_true, if_false, Prod.mk.injEq, true_and] <;>
    revert s <;> decide

/-- No smoothing arc joins a slot to itself. -/
theorem smoothPartner_ne (x : Fin D.numCrossings × Fin 4) : D.smoothPartner B x ≠ x := by
  obtain ⟨c, s⟩ := x
  by_cases h : c ∈ B <;> simp only [smoothPartner, h, if_true, if_false, ne_eq, Prod.mk.injEq,
    true_and] <;> revert s <;> decide

/-- The arcs at a crossing depend only on its smoothing. -/
theorem smoothPartner_of_iff {B B' : Finset (Fin D.numCrossings)} {x : Fin D.numCrossings × Fin 4}
    (h : x.1 ∈ B ↔ x.1 ∈ B') : D.smoothPartner B x = D.smoothPartner B' x := by
  simp [smoothPartner, h]

/-- The edge map is injective. -/
theorem edge_injective : Function.Injective D.edge := D.edge.injective

/-- The relation whose classes are the circles of a state. -/
abbrev stateSetoid : Setoid (Fin D.numCrossings × Fin 4) :=
  generatedSetoid D.edge (D.smoothPartner B)

/-- The state circles as classes of slots and the free circles. -/
theorem stateCircles_eq :
    D.stateCircles B = Nat.card (Quotient (D.stateSetoid B)) + D.numFreeCircles := by
  rw [stateCircles, numClassesUnder_eq_card_quotient D.edge_injective
    (D.smoothPartner_involutive B).injective]

/-- Changing the smoothing at one crossing changes the number of circles by at most one. -/
theorem stateCircles_le_add_one {B B' : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (h : ∀ d, d ≠ c → (d ∈ B ↔ d ∈ B')) : D.stateCircles B ≤ D.stateCircles B' + 1 := by
  classical
  rw [stateCircles_eq, stateCircles_eq]
  suffices hle : D.stateSetoid B' ≤ D.stateSetoid B ⊔
      Relation.EqvGen.setoid fun x y => x = (c, 0) ∧ y = (c, 2) by
    have := Setoid.card_quotient_le_add_one (c, 0) (c, 2) hle
    omega
  set R := D.stateSetoid B ⊔ Relation.EqvGen.setoid fun x y => x = (c, 0) ∧ y = (c, 2)
  have hB : D.stateSetoid B ≤ R := le_sup_left
  have hpair : R (c, 0) (c, 2) :=
    (le_sup_right : _ ≤ R) (Relation.EqvGen.rel _ _ ⟨rfl, rfl⟩)
  -- all four slots of `c` are identified
  have hp : ∀ s, R (c, s) (D.smoothPartner B (c, s)) := fun s => hB (.rel _ _ (Or.inr rfl))
  have hc : ∀ s, R (c, 0) (c, s) := by
    intro s
    by_cases hcB : c ∈ B
    · have h03 : R (c, 0) (c, 3) := by simpa [smoothPartner, hcB] using hp 0
      have h21 : R (c, 2) (c, 1) := by simpa [smoothPartner, hcB] using hp 2
      fin_cases s
      exacts [R.refl' _, R.trans' hpair h21, hpair, h03]
    · have h01 : R (c, 0) (c, 1) := by simpa [smoothPartner, hcB] using hp 0
      have h23 : R (c, 2) (c, 3) := by simpa [smoothPartner, hcB] using hp 2
      fin_cases s
      exacts [R.refl' _, h01, hpair, R.trans' hpair h23]
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl)
  · exact hB (.rel _ _ (Or.inl rfl))
  · obtain ⟨d, s⟩ := x
    by_cases hd : d = c
    · subst hd
      exact R.trans' (R.symm' (hc s)) (hc _)
    · rw [← D.smoothPartner_of_iff (B := B) (x := (d, s)) (h d hd)]
      exact hB (.rel _ _ (Or.inr rfl))

/-- Changing one smoothing to `B` adds at most one circle. -/
theorem stateCircles_insert_le (c : Fin D.numCrossings) :
    D.stateCircles (insert c B) ≤ D.stateCircles B + 1 :=
  D.stateCircles_le_add_one (c := c) fun d hd => by simp [hd]

/-- If the two arcs at `c` are on different circles, two slots of `c` on one circle are the same
slot or the two ends of one arc. -/
theorem slot_eq_or_eq_partner {B : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    {s t : Fin 4} (hn : ¬ D.stateSetoid B (c, 0) (c, 2)) (h : D.stateSetoid B (c, s) (c, t)) :
    (c, t) = (c, s) ∨ (c, t) = D.smoothPartner B (c, s) := by
  classical
  by_contra hne
  obtain ⟨hts, htp⟩ := not_or.1 hne
  have hp : ∀ u, D.stateSetoid B (c, u) (D.smoothPartner B (c, u)) :=
    fun u => .rel _ _ (Or.inr rfl)
  -- otherwise the four slots, which are the ends of the two arcs, lie on one circle
  have all : ∀ u, u = s ∨ (c, u) = D.smoothPartner B (c, s) ∨ u = t ∨
      (c, u) = D.smoothPartner B (c, t) := by
    intro u
    by_cases hcB : c ∈ B <;> revert hts htp <;>
      simp only [smoothPartner, hcB, if_true, if_false, Prod.mk.injEq, true_and] <;>
      clear h hn hp hne hcB <;> revert s t u <;> decide
  have one : ∀ u, D.stateSetoid B (c, s) (c, u) := fun u => by
    rcases all u with rfl | hu | rfl | hu
    · exact .refl _
    · rw [hu]; exact hp s
    · exact h
    · rw [hu]; exact .trans _ _ _ h (hp t)
  exact hn (.trans _ _ _ (.symm _ _ (one 0)) (one 2))

/-- Changing the smoothing at a crossing whose two arcs lie on different circles joins them. -/
theorem stateCircles_add_one_eq {B B' : Finset (Fin D.numCrossings)} {c : Fin D.numCrossings}
    (h : ∀ d, d ≠ c → (d ∈ B ↔ d ∈ B')) (hc : ¬ (c ∈ B ↔ c ∈ B'))
    (hn : ¬ D.stateSetoid B (c, 0) (c, 2)) : D.stateCircles B' + 1 = D.stateCircles B := by
  classical
  have hne : D.stateCircles B' < D.stateCircles B := by
    rw [stateCircles_eq, stateCircles_eq]
    refine Nat.add_lt_add_right (Setoid.card_quotient_lt_of_rel (a := (c, 0)) (c := (c, 2)) ?_ hn
      ?_) _
    -- the ends of each arc at `c` are still joined away from `c`
    all_goals
      have path : ∀ s, D.stateSetoid B' (c, s) (D.smoothPartner B (c, s)) := by
        intro s
        have hm := Setoid.eqvGen_of_matchings (D.smoothPartner_involutive B)
          (D.smoothPartner_ne B) D.edge_edge D.edge_ne (c, s)
        let r := fun x y => D.edge x = y ∨ D.smoothPartner B x = y ∧ x ≠ (c, s) ∧
          x ≠ D.smoothPartner B (c, s)
        have key : ∀ x y, Relation.EqvGen r x y → D.stateSetoid B (c, s) x →
            D.stateSetoid B' x y ∧ D.stateSetoid B (c, s) y := by
          intro x y hxy
          induction hxy with
          | rel x y hr =>
            intro hx
            have hstep : D.stateSetoid B x y := by
              rcases hr with hr | ⟨hr, -⟩
              exacts [.rel _ _ (Or.inl hr), .rel _ _ (Or.inr hr)]
            refine ⟨?_, .trans _ _ _ hx hstep⟩
            rcases hr with hr | ⟨hr, hx1, hx2⟩
            · exact .rel _ _ (Or.inl hr)
            · obtain ⟨d, t⟩ := x
              by_cases hd : d = c
              · -- the other arc at `c` is on another circle
                subst hd
                exfalso
                obtain hst | hst := D.slot_eq_or_eq_partner hn hx
                · exact hx1 hst
                · exact hx2 hst
              · rw [D.smoothPartner_of_iff (B := B) (B' := B') (x := (d, t)) (h d hd)] at hr
                exact .rel _ _ (Or.inr hr)
          | refl x => exact fun hx => ⟨.refl _, hx⟩
          | symm x y hxy ih =>
            intro hy
            have hx : D.stateSetoid B (c, s) x := by
              refine .trans _ _ _ hy (.symm _ _ ?_)
              exact Relation.EqvGen.mono (p := fun a b => D.edge a = b ∨ D.smoothPartner B a = b)
                (fun a b hab => hab.imp id And.left) _ _ hxy
            exact ⟨.symm _ _ (ih hx).1, hx⟩
          | trans x y z _ _ ih1 ih2 =>
            intro hx
            exact ⟨.trans _ _ _ (ih1 hx).1 (ih2 (ih1 hx).2).1, (ih2 (ih1 hx).2).2⟩
        exact (key _ _ hm (.refl _)).1
      have p' : ∀ u, D.stateSetoid B' (c, u) (D.smoothPartner B' (c, u)) :=
        fun u => .rel _ _ (Or.inr rfl)
    · refine Setoid.eqvGen_le ?_
      rintro x y (rfl | rfl)
      · exact .rel _ _ (Or.inl rfl)
      · obtain ⟨d, t⟩ := x
        by_cases hd : d = c
        · subst hd
          exact path t
        · rw [D.smoothPartner_of_iff (B' := B') (x := (d, t)) (h d hd)]
          exact .rel _ _ (Or.inr rfl)
    · by_cases hcB : c ∈ B
      · have hcB' : c ∉ B' := by tauto
        have h1 : D.stateSetoid B' (c, 2) (c, 1) := by simpa [smoothPartner, hcB] using path 2
        have h2 : D.stateSetoid B' (c, 0) (c, 1) := by simpa [smoothPartner, hcB'] using p' 0
        exact .trans _ _ _ h2 (.symm _ _ h1)
      · have hcB' : c ∈ B' := by tauto
        have h1 : D.stateSetoid B' (c, 0) (c, 1) := by simpa [smoothPartner, hcB] using path 0
        have h2 : D.stateSetoid B' (c, 2) (c, 1) := by simpa [smoothPartner, hcB'] using p' 2
        exact .trans _ _ _ h1 (.symm _ _ h2)
  have := D.stateCircles_le_add_one (B := B) (B' := B') h
  omega

/-- In an `A`-adequate code changing one smoothing of the all-`A` state loses a circle. -/
theorem IsAAdequate.stateCircles_singleton_add_one {D : UnorientedDiagram} (h : D.IsAAdequate)
    (c : Fin D.numCrossings) : D.stateCircles {c} + 1 = D.stateCircles ∅ :=
  D.stateCircles_add_one_eq (c := c) (fun d hd => by simp [hd]) (by simp)
    fun hr => h c ((mem_closureUnder_iff D.edge_injective
      (D.smoothPartner_involutive _).injective).2 hr)

/-- In a `B`-adequate code changing one smoothing of the all-`B` state loses a circle. -/
theorem IsBAdequate.stateCircles_compl_singleton_add_one {D : UnorientedDiagram}
    (h : D.IsBAdequate) (c : Fin D.numCrossings) :
    D.stateCircles (Finset.univ.erase c) + 1 = D.stateCircles Finset.univ :=
  D.stateCircles_add_one_eq (c := c) (fun d hd => by simp [hd]) (by simp)
    fun hr => h c ((mem_closureUnder_iff D.edge_injective
      (D.smoothPartner_involutive _).injective).2 hr)

end UnorientedDiagram

end Canon
