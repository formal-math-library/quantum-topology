/-
Circles cut at four points and glued again after a half turn.
-/
import Canon.Lemmas.StateCircles.Basic

/-!
# Gluing again after a half turn

Closed curves made by two involutions are cut at four points; the four markers on the inner side
are the fixed points there of the second involution, and so are the four outer ones.  A class of
the cut curves has an even number of markers, so its markers on one side are a pair or all four,
and a half turn, which has no fixed point among the four, permutes the inner classes.  Gluing
after the turn therefore gives as many closed curves.  No planarity is used.

* `StandardForms.OddMutation.Markers`: the data of the cut curves.
* `StandardForms.OddMutation.Markers.card_glued_eq`: the turn keeps the number of classes.
-/

namespace StandardForms.OddMutation

/-- Cut curves: two involutions of a finite set that keep the side, the first without fixed
points, the second fixing just the eight markers. -/
structure Markers (X : Type*) where
  /-- The first involution. -/
  arc : X → X
  /-- The second involution. -/
  bend : X → X
  /-- The side of a point. -/
  side : X → Bool
  /-- The markers of the four points on the two sides. -/
  mark : ZMod 4 → Bool → X
  /-- The first map is an involution. -/
  arc_arc : ∀ x, arc (arc x) = x
  /-- It has no fixed point. -/
  arc_ne : ∀ x, arc x ≠ x
  /-- The second map is an involution. -/
  bend_bend : ∀ x, bend (bend x) = x
  /-- Markers are fixed by it. -/
  bend_mark : ∀ k t, bend (mark k t) = mark k t
  /-- Nothing else is. -/
  exists_of_bend_eq : ∀ x, bend x = x → ∃ k t, x = mark k t
  /-- The first map keeps the side. -/
  side_arc : ∀ x, side (arc x) = side x
  /-- The second map keeps the side. -/
  side_bend : ∀ x, side (bend x) = side x
  /-- A marker is on its side. -/
  side_mark : ∀ k t, side (mark k t) = t
  /-- Markers of different points differ. -/
  mark_injective : ∀ t, Function.Injective fun k => mark k t

namespace Markers

variable {X : Type*} (C : Markers X) {π : ZMod 4 → ZMod 4}

/-- The classes of the cut curves. -/
abbrev cut : Setoid X := StateCircles.circleSetoid C.arc C.bend

/-- The classes after the inner marker at the image of each point is glued to the outer one at
the point. -/
def glued (π : ZMod 4 → ZMod 4) : Setoid X :=
  Relation.EqvGen.setoid fun x y =>
    y = C.arc x ∨ y = C.bend x ∨ ∃ k, x = C.mark (π k) true ∧ y = C.mark k false

/-- A cut class stays on one side. -/
theorem side_eq {x y : X} (h : C.cut x y) : C.side x = C.side y := by
  have hle : C.cut ≤ Setoid.ker C.side := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl)
    exacts [(C.side_arc x).symm, (C.side_bend x).symm]
  exact hle h

/-- A cut class lies in a glued one. -/
theorem cut_le (π : ZMod 4 → ZMod 4) : C.cut ≤ C.glued π := by
  refine Setoid.eqvGen_le ?_
  rintro x y (rfl | rfl)
  exacts [Relation.EqvGen.rel _ _ (Or.inl rfl), Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))]

open Classical in
/-- A class of the cut curves has an even number of markers of a given side. -/
theorem even_card_mark [Finite X] (k : ZMod 4) (t : Bool) :
    Even (Finset.univ.filter fun l => C.cut (C.mark k t) (C.mark l t)).card := by
  classical
  have := Fintype.ofFinite X
  set S : Finset X := Finset.univ.filter fun x => C.cut (C.mark k t) x with hS
  have harc : ∀ x ∈ S, C.arc x ∈ S := fun x hx => by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Setoid.trans' _ hx (Relation.EqvGen.rel _ _ (Or.inl rfl))
  have hbend : ∀ x ∈ S, C.bend x ∈ S := fun x hx => by
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Setoid.trans' _ hx (Relation.EqvGen.rel _ _ (Or.inr rfl))
  have h1 : Even S.card :=
    Finset.even_card_of_involution S C.arc harc (fun x _ => C.arc_arc x) fun x _ => C.arc_ne x
  have h2 : Even (S.filter fun x => C.bend x ≠ x).card := by
    refine Finset.even_card_of_involution _ C.bend (fun x hx => ?_) (fun x _ => C.bend_bend x)
      fun x hx => (Finset.mem_filter.1 hx).2
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hbend x hx.1, by rw [C.bend_bend]; exact hx.2.symm⟩
  have h3 : (S.filter fun x => C.bend x = x).card =
      (Finset.univ.filter fun l => C.cut (C.mark k t) (C.mark l t)).card := by
    symm
    refine Finset.card_bij (fun l _ => C.mark l t) (fun l hl => ?_)
      (fun l _ m _ h => C.mark_injective t h) fun x hx => ?_
    · simpa [hS, C.bend_mark] using hl
    · simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨l, u, rfl⟩ := C.exists_of_bend_eq x hx.2
      have := C.side_eq hx.1
      rw [C.side_mark, C.side_mark] at this
      subst this
      exact ⟨l, by simpa using hx.1, rfl⟩
  rw [← h3]
  have h4 := Finset.card_filter_add_card_filter_not (s := S) fun x => C.bend x = x
  rw [← h4] at h1
  exact (Nat.even_add.1 h1).2 h2

/-- A half turn respects the partition of the markers of a side. -/
theorem cut_mark_map [Finite X] (hπ : ∀ k, π (π k) = k) (hπne : ∀ k, π k ≠ k) {k l : ZMod 4}
    {t : Bool} (h : C.cut (C.mark k t) (C.mark l t)) :
    C.cut (C.mark (π k) t) (C.mark (π l) t) := by
  classical
  rcases eq_or_ne k l with rfl | hkl
  · exact Setoid.refl' _ _
  rcases eq_or_ne (π k) l with rfl | hl
  · rw [hπ]; exact Setoid.symm' _ h
  have hinj : Function.Injective π := Function.LeftInverse.injective hπ
  have hkl' : π l ≠ k := fun he => hl (by rw [← he, hπ])
  have hpp : π k ≠ π l := fun he => hkl (hinj he)
  have hall : ∀ m, m = k ∨ m = l ∨ m = π k ∨ m = π l := fun m =>
    (by decide : ∀ a b c d m : ZMod 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      m = a ∨ m = b ∨ m = c ∨ m = d) k l (π k) (π l) m hkl (hπne k).symm hkl'.symm hl.symm
        (hπne l).symm hpp
  by_contra hne
  -- the class of `π k` has a second marker, which can only be one of the pair
  set A := Finset.univ.filter fun m => C.cut (C.mark (π k) t) (C.mark m t) with hA
  have hself : π k ∈ A := by simp [hA]
  obtain ⟨m, hm, hmk⟩ : ∃ m ∈ A, m ≠ π k := by
    by_contra hno
    have : A = {π k} := Finset.eq_singleton_iff_unique_mem.2
      ⟨hself, fun m hm => by_contra fun h' => hno ⟨m, hm, h'⟩⟩
    have h' := C.even_card_mark (π k) t
    rw [← hA, this, Finset.card_singleton] at h'
    exact Nat.not_even_one h'
  simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hm
  have hk : C.cut (C.mark (π k) t) (C.mark k t) := by
    rcases hall m with rfl | rfl | rfl | rfl
    exacts [hm, Setoid.trans' _ hm (Setoid.symm' _ h), absurd rfl hmk, absurd hm hne]
  -- then that class has just three markers
  have hAeq : A = {k, l, π k} := by
    ext m
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hm => ?_, ?_⟩
    · rcases hall m with rfl | rfl | rfl | rfl <;> simp_all
    · rintro (rfl | rfl | rfl)
      exacts [hk, Setoid.trans' _ hk h, Setoid.refl' _ _]
  have h' := C.even_card_mark (π k) t
  rw [← hA, hAeq, Finset.card_insert_of_notMem (by simp [hkl, (hπne k).symm]),
    Finset.card_insert_of_notMem (by simp [hl.symm]), Finset.card_singleton] at h'
  exact absurd h' (by decide)

/-- The class, glued along one permutation, of the turned cut class of a point. -/
noncomputable def turnClass (π ρ : ZMod 4 → ZMod 4) (x : X) : Quotient (C.glued ρ) :=
  open Classical in
  if h : ∃ k, C.cut x (C.mark k true) then Quotient.mk _ (C.mark (π h.choose) true)
  else Quotient.mk _ x

/-- The turned class of an inner marker is that of the marker at the image. -/
theorem turnClass_of_cut [Finite X] (hπ : ∀ k, π (π k) = k) (hπne : ∀ k, π k ≠ k)
    (ρ : ZMod 4 → ZMod 4) {x : X} {k : ZMod 4} (h : C.cut x (C.mark k true)) :
    C.turnClass π ρ x = Quotient.mk _ (C.mark (π k) true) := by
  have hex : ∃ k, C.cut x (C.mark k true) := ⟨k, h⟩
  rw [turnClass, dif_pos hex]
  exact Quotient.sound (C.cut_le ρ (C.cut_mark_map hπ hπne
    (Setoid.trans' _ (Setoid.symm' _ hex.choose_spec) h)))

/-- A class without inner marker is not moved. -/
theorem turnClass_of_forall (π ρ : ZMod 4 → ZMod 4) {x : X}
    (h : ∀ k, ¬ C.cut x (C.mark k true)) : C.turnClass π ρ x = Quotient.mk _ x := by
  rw [turnClass, dif_neg (by simpa using h)]

/-- The turned class depends on the cut class only. -/
theorem turnClass_congr [Finite X] (hπ : ∀ k, π (π k) = k) (hπne : ∀ k, π k ≠ k)
    (ρ : ZMod 4 → ZMod 4) {x y : X} (h : C.cut x y) :
    C.turnClass π ρ x = C.turnClass π ρ y := by
  by_cases hx : ∃ k, C.cut x (C.mark k true)
  · obtain ⟨k, hk⟩ := hx
    rw [C.turnClass_of_cut hπ hπne ρ hk,
      C.turnClass_of_cut hπ hπne ρ (Setoid.trans' _ (Setoid.symm' _ h) hk)]
  · push Not at hx
    rw [C.turnClass_of_forall π ρ hx,
      C.turnClass_of_forall π ρ fun k hk => hx k (Setoid.trans' _ h hk)]
    exact Quotient.sound (C.cut_le ρ h)

/-- Turning maps classes glued along `ρ` to classes glued along `π ∘ ρ`. -/
theorem turnClass_respects [Finite X] (hπ : ∀ k, π (π k) = k) (hπne : ∀ k, π k ≠ k)
    (ρ : ZMod 4 → ZMod 4) {x y : X} (h : C.glued ρ x y) :
    C.turnClass π (π ∘ ρ) x = C.turnClass π (π ∘ ρ) y := by
  have hle : C.glued ρ ≤ Setoid.ker (C.turnClass π (π ∘ ρ)) := by
    refine Setoid.eqvGen_le ?_
    rintro x y (rfl | rfl | ⟨k, rfl, rfl⟩)
    · exact C.turnClass_congr hπ hπne _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
    · exact C.turnClass_congr hπ hπne _ (Relation.EqvGen.rel _ _ (Or.inr rfl))
    · show C.turnClass π (π ∘ ρ) _ = C.turnClass π (π ∘ ρ) _
      rw [C.turnClass_of_cut hπ hπne _ (Setoid.refl' _ (C.mark (ρ k) true)),
        C.turnClass_of_forall π _ (x := C.mark k false) fun l hl => by
          simpa [C.side_mark] using C.side_eq hl]
      exact Quotient.sound (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨k, rfl, rfl⟩)))
  exact hle h

/-- **The turn keeps the number of closed curves.** -/
theorem card_glued_eq [Finite X] (hπ : ∀ k, π (π k) = k) (hπne : ∀ k, π k ≠ k) :
    Nat.card (Quotient (C.glued π)) = Nat.card (Quotient (C.glued id)) := by
  have key : ∀ ρ, ∀ x, ∃ y, C.turnClass π (π ∘ ρ) y = Quotient.mk (C.glued (π ∘ ρ)) x := by
    intro ρ x
    by_cases hx : ∃ k, C.cut x (C.mark k true)
    · obtain ⟨k, hk⟩ := hx
      exact ⟨C.mark (π k) true, (C.turnClass_of_cut hπ hπne _ (Setoid.refl' _ _)).trans (by
        rw [hπ]; exact Quotient.sound (C.cut_le _ (Setoid.symm' _ hk)))⟩
    · push Not at hx
      exact ⟨x, C.turnClass_of_forall π _ hx⟩
  have hle : ∀ ρ, Nat.card (Quotient (C.glued (π ∘ ρ))) ≤ Nat.card (Quotient (C.glued ρ)) := by
    intro ρ
    refine Nat.card_le_card_of_surjective
      (Quotient.lift (C.turnClass π (π ∘ ρ)) fun x y => C.turnClass_respects hπ hπne ρ) ?_
    intro q
    induction q using Quotient.ind with
    | _ x =>
      obtain ⟨y, hy⟩ := key ρ x
      exact ⟨Quotient.mk _ y, hy⟩
  have hid : π ∘ π = id := funext hπ
  have h1 := hle id
  have h2 := hle π
  rw [Function.comp_id] at h1
  rw [hid] at h2
  exact le_antisymm h1 h2

end Markers

end StandardForms.OddMutation
