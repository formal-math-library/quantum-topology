/-
One walk through members with two sides each.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.LeafChain

/-!
# One run through two-sided members

Each member has two sides, and an involution of the sides joins some of them, each to one of the
opposite hand. When at most three sides are left free and a class without a free side is
everything, the members form one run, closed exactly when fewer than two sides are free.

## Main results

* `NormalSurfaces.Knottedness.exists_sideRun`: the run as a list of the members.
-/

namespace NormalSurfaces.Knottedness

open Equiv StateCircles

variable {E : Type*}

/-- A predicate kept from each member of a list to the next holds of all of them. -/
private theorem forall_of_zip_tail {α : Type*} {Q : α → Prop} : ∀ {l : List α},
    (∀ x ∈ l.head?, Q x) → (∀ p ∈ l.zip l.tail, Q p.1 → Q p.2) → ∀ z ∈ l, Q z
  | [], _, _, z, hz => absurd hz (List.not_mem_nil)
  | [x], h, _, z, hz => by
    rw [List.mem_singleton] at hz
    exact hz ▸ h x rfl
  | x :: y :: l, h, hstep, z, hz => by
    rcases List.mem_cons.1 hz with rfl | hz
    · exact h _ rfl
    refine forall_of_zip_tail (l := y :: l) (fun w hw => ?_) (fun p hp => hstep p ?_) z hz
    · obtain rfl : y = w := Option.some.inj hw
      exact hstep (x, _) (by simp) (h x rfl)
    · simpa using Or.inr hp

/-- Changing the side. -/
def otherSide (E : Type*) : Perm (E × Bool) :=
  (Equiv.refl E).prodCongr (Bool.involutive_not.toPerm _)

/-- Changing the side keeps the member and negates the hand. -/
theorem otherSide_apply (z : E × Bool) : otherSide E z = (z.1, !z.2) := rfl

/-- Changing the side twice changes nothing. -/
theorem otherSide_otherSide (z : E × Bool) : otherSide E (otherSide E z) = z :=
  Prod.ext rfl (Bool.not_not _)

/-- Changing the side fixes nothing. -/
theorem otherSide_ne (z : E × Bool) : otherSide E z ≠ z := fun e => by
  simpa [otherSide] using congrArg Prod.snd e

variable [Finite E]

/-- A free side has another one in its class. -/
theorem two_le_card_freeSides (β : Perm (E × Bool)) (hβ : ∀ z, β (β z) = z) {z : E × Bool}
    (hz : β z = z) : 2 ≤ Nat.card {z // β z = z} := by
  obtain ⟨y, ⟨hy, hy', -⟩, -⟩ :=
    existsUnique_other_fixed (b := β) otherSide_otherSide otherSide_ne hβ hz
  exact Finite.one_lt_card_iff_nontrivial.2 ⟨⟨z, hz⟩, ⟨y, hy'⟩,
    fun e => hy (congrArg Subtype.val e).symm⟩

/-- The list of a walk from a free side, all of its sides of one hand. -/
private theorem exists_handedWalk {β β' : Perm (E × Bool)} {x : E × Bool}
    (hside : ∀ z, β z ≠ z → (β z).2 = !z.2) (hb : ∀ w, β' (β' w) = w) (hx : β' x = x)
    (hmove : ∀ w, β' w ≠ w → β' w = β w) :
    ∃ l : List (E × Bool), (∀ z ∈ l, z.2 = !x.2) ∧ l.Nodup ∧
      (∀ y, circleSetoid (otherSide E) β' x y → ∃ z ∈ l, z.1 = y.1) ∧
      (∀ p ∈ l.zip l.tail, β p.1 = otherSide E p.2) ∧ l.head? = some (otherSide E x) ∧
      ∀ z ∈ l.getLast?, β' z = z ∧ z ≠ x := by
  obtain ⟨l, hnd, hcover, hsteps, hhead, hlast⟩ :=
    exists_walk otherSide_otherSide otherSide_ne hb hx
  refine ⟨l, forall_of_zip_tail (fun z hz => ?_) fun p hp hp₁ => ?_,
    (List.nodup_append.1 hnd).1, fun y hy => ?_, fun p hp => ?_, hhead, hlast⟩
  · rw [hhead, Option.mem_some_iff] at hz
    simp [← hz, otherSide_apply]
  · obtain ⟨he, hne⟩ := hsteps p hp
    rw [hmove _ hne] at he hne
    have := hside p.1 hne
    rw [he, hp₁] at this
    simpa [otherSide_apply] using this
  · rcases (hcover y).2 hy with hz | hz
    exacts [⟨_, hz, rfl⟩, ⟨_, hz, rfl⟩]
  · obtain ⟨he, hne⟩ := hsteps p hp
    rwa [hmove _ hne] at he

/-- The walk from a free side of the first hand passes every member once, from end to end. -/
private theorem exists_memberList {β β' : Perm (E × Bool)} {x : E × Bool} {closed : Bool}
    (hside : ∀ z, β z ≠ z → (β z).2 = !z.2) (hb : ∀ w, β' (β' w) = w) (hx : β' x = x)
    (hxf : x.2 = false) (hmove : ∀ w, β' w ≠ w → β' w = β w)
    (hall : ∀ w, circleSetoid (otherSide E) β' x w)
    (hends : ∀ z, β' z = z → z ≠ x → if closed then β z = x else β x = x ∧ β z = z) :
    ∃ l : List E, l.Nodup ∧ (∀ e, e ∈ l) ∧
      (∀ p ∈ l.zip l.tail, β (p.1, true) = (p.2, false)) ∧
      ∀ v ∈ l.head?, ∀ w ∈ l.getLast?, if closed then β (w, true) = (v, false)
        else β (v, false) = (v, false) ∧ β (w, true) = (w, true) := by
  obtain ⟨l, hl, hnd, hcover, hsteps, hhead, hlast⟩ := exists_handedWalk hside hb hx hmove
  simp only [hxf, Bool.not_false] at hl
  refine ⟨l.map Prod.fst, hnd.map_on fun z hz w hw e =>
      Prod.ext e ((hl z hz).trans (hl w hw).symm),
    fun e => ?_, fun p hp => ?_, fun v hv w hw => ?_⟩
  · obtain ⟨z, hz, hze⟩ := hcover (e, true) (hall _)
    exact List.mem_map.2 ⟨z, hz, hze⟩
  · rw [← List.map_tail, List.zip_map] at hp
    obtain ⟨⟨v, w⟩, hvw, rfl⟩ := List.mem_map.1 hp
    have e₁ : (v.1, true) = v := Prod.ext rfl (hl v (List.of_mem_zip hvw).1).symm
    have e₂ : (w.1, false) = otherSide E w := by
      rw [otherSide_apply, hl w (List.mem_of_mem_tail (List.of_mem_zip hvw).2)]
      rfl
    simp only [Prod.map_fst, Prod.map_snd, e₁, e₂]
    exact hsteps _ hvw
  · rw [List.head?_map, hhead, Option.map_some, Option.mem_some_iff] at hv
    rw [List.getLast?_map] at hw
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hw
    subst hv
    have e₁ : ((otherSide E x).1, false) = x := Prod.ext rfl hxf.symm
    have e₂ : (u.1, true) = u := Prod.ext rfl (hl u (List.mem_of_getLast? hu)).symm
    obtain ⟨hu₁, hu₂⟩ := hlast u hu
    rw [e₁, e₂]
    exact hends u hu₁ hu₂

/-- A free side of the first hand, once some side is free. -/
private theorem exists_freeSide_false {β : Perm (E × Bool)} (hβ : ∀ z, β (β z) = z)
    (hside : ∀ z, β z ≠ z → (β z).2 = !z.2) {z₀ : E × Bool} (hz₀ : β z₀ = z₀) :
    ∃ x, β x = x ∧ x.2 = false := by
  by_cases hc : z₀.2 = false
  · exact ⟨z₀, hz₀, hc⟩
  obtain ⟨l, hl, -, -, -, hhead, hlast⟩ :=
    exists_handedWalk (β' := β) hside hβ hz₀ fun _ _ => rfl
  obtain ⟨z, hz⟩ : ∃ z, z ∈ l.getLast? := by
    cases hl' : l.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hl'
      simp [hl'] at hhead
    | some z => exact ⟨z, rfl⟩
  exact ⟨z, (hlast z hz).1,
    by simpa [Bool.eq_true_of_not_eq_false hc] using hl z (List.mem_of_getLast? hz)⟩

/-- With at most three free sides, all free sides are in one class. -/
private theorem eqv_of_free_of_card_le_three {β : Perm (E × Bool)} (hβ : ∀ z, β (β z) = z)
    (hthree : Nat.card {z // β z = z} ≤ 3) {x w : E × Bool} (hx : β x = x) (hw : β w = w) :
    circleSetoid (otherSide E) β x w := by
  classical
  obtain ⟨y, ⟨hyx, hy, hxy⟩, -⟩ :=
    existsUnique_other_fixed (b := β) otherSide_otherSide otherSide_ne hβ hx
  by_contra hn
  obtain ⟨w', ⟨hw'w, hw', hww'⟩, -⟩ :=
    existsUnique_other_fixed (b := β) otherSide_otherSide otherSide_ne hβ hw
  let T : Finset {z // β z = z} := {⟨x, hx⟩, ⟨y, hy⟩, ⟨w, hw⟩, ⟨w', hw'⟩}
  have n₁ : x ≠ w := by rintro rfl; exact hn (Setoid.refl' _ _)
  have n₂ : x ≠ w' := by rintro rfl; exact hn (Setoid.symm' _ hww')
  have n₃ : y ≠ w := by rintro rfl; exact hn hxy
  have n₄ : y ≠ w' := by rintro rfl; exact hn (Setoid.trans' _ hxy (Setoid.symm' _ hww'))
  have hT : T.card = 4 := Finset.card_eq_four.2 ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨w, hw⟩, ⟨w', hw'⟩,
    fun e => hyx (congrArg Subtype.val e).symm, fun e => n₁ (congrArg Subtype.val e),
    fun e => n₂ (congrArg Subtype.val e), fun e => n₃ (congrArg Subtype.val e),
    fun e => n₄ (congrArg Subtype.val e), fun e => hw'w (congrArg Subtype.val e).symm, rfl⟩
  have : Fintype {z // β z = z} := Fintype.ofFinite _
  have := T.card_le_univ
  rw [hT, ← Nat.card_eq_fintype_card] at this
  omega

omit [Finite E] in
/-- Cutting a closed walk at a joined pair `x`, `β x` keeps its class. -/
private theorem eqv_cut_iff {β β' : Perm (E × Bool)} {x : E × Bool} (hβ : ∀ z, β (β z) = z)
    (hcut : ∀ w, w ≠ x → w ≠ β x → β' w = β w)
    (hxy : circleSetoid (otherSide E) β' x (β x)) {w w' : E × Bool}
    (hww' : circleSetoid (otherSide E) β w w') :
    circleSetoid (otherSide E) β' x w ↔ circleSetoid (otherSide E) β' x w' := by
  induction hww' with
  | rel w w' hww' =>
    rcases hww' with rfl | rfl
    · exact ⟨fun e => Setoid.trans' _ e (circleSetoid_left _ _ _),
        fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_left _ _ _))⟩
    · by_cases hw : w = x
      · subst hw
        exact iff_of_true (Setoid.refl' _ _) hxy
      by_cases hw' : w = β x
      · rw [hw', hβ]
        exact iff_of_true hxy (Setoid.refl' _ _)
      · rw [← hcut w hw hw']
        exact ⟨fun e => Setoid.trans' _ e (circleSetoid_right _ _ _),
          fun e => Setoid.trans' _ e (Setoid.symm' _ (circleSetoid_right _ _ _))⟩
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

open scoped Classical in
/-- The run when no side is free: it is closed. -/
private theorem exists_closedList [Nonempty E] {β : Perm (E × Bool)} (hβ : ∀ z, β (β z) = z)
    (hside : ∀ z, β z ≠ z → (β z).2 = !z.2) (hfree : ∀ z, β z ≠ z)
    (hclass : ∀ z, (∀ w, circleSetoid (otherSide E) β z w → β w ≠ w) →
      ∀ w, circleSetoid (otherSide E) β z w) :
    ∃ l : List E, l.Nodup ∧ (∀ e, e ∈ l) ∧
      (∀ p ∈ l.zip l.tail, β (p.1, true) = (p.2, false)) ∧
      ∀ v ∈ l.head?, ∀ w ∈ l.getLast?, β (w, true) = (v, false) := by
  set x : E × Bool := (Classical.arbitrary E, false)
  set y := β x with hy
  let f : E × Bool → E × Bool := fun w => if w = x ∨ w = y then w else β w
  have hf : Function.Involutive f := fun w => by
    by_cases hw : w = x ∨ w = y
    · simp [f, hw]
    · have hw' : ¬ (β w = x ∨ β w = y) := by
        rintro (e | e)
        · exact hw (Or.inr (by rw [hy, ← e, hβ]))
        · exact hw (Or.inl (β.injective e))
      simp [f, hw, hw', hβ]
  let β' : Perm (E × Bool) := hf.toPerm f
  have hx : β' x = x := by simp [β', f]
  have hfix : ∀ w, β' w = w → w = x ∨ w = y := fun w hw => by
    by_contra hn
    exact hfree w (by simpa [β', f, hn] using hw)
  have hcut : ∀ w, w ≠ x → w ≠ y → β' w = β w := fun w h₁ h₂ => by simp [β', f, h₁, h₂]
  have hxy : circleSetoid (otherSide E) β' x y := by
    obtain ⟨w, ⟨hwx, hw, hxw⟩, -⟩ :=
      existsUnique_other_fixed (b := β') otherSide_otherSide otherSide_ne hf hx
    exact (hfix w hw).resolve_left hwx ▸ hxw
  obtain ⟨l, h₁, h₂, h₃, h₄⟩ := exists_memberList (β := β) (β' := β') (closed := true) hside hf hx
    rfl (fun w hw => by
      by_cases hw' : w = x ∨ w = y
      · exact absurd (by simp [β', f, hw']) hw
      · simp [β', f, hw'])
    (fun w => (eqv_cut_iff hβ hcut hxy (hclass x (fun w _ => hfree w) w)).1 (Setoid.refl' _ _))
    (fun z hz hzx => by
      simp only [↓reduceIte]
      rw [(hfix z hz).resolve_left hzx, hy, hβ])
  exact ⟨l, h₁, h₂, h₃, h₄⟩

/-- **One run through all**: members with two sides each, some sides joined to opposite ones, at
most three left free, are one run when a class without a free side is all of them. -/
theorem exists_sideRun [Nonempty E] (β : Perm (E × Bool))
    (hβ : ∀ z, β (β z) = z) (hside : ∀ z, β z ≠ z → (β z).2 = !z.2)
    (hthree : Nat.card {z // β z = z} ≤ 3)
    (hclass : ∀ z, (∀ w, circleSetoid (otherSide E) β z w → β w ≠ w) →
      ∀ w, circleSetoid (otherSide E) β z w) :
    ∃ (l : List E) (closed : Bool), l.Nodup ∧ (∀ e, e ∈ l) ∧
      (∀ p ∈ l.zip l.tail, β (p.1, true) = (p.2, false)) ∧
      (∀ v ∈ l.head?, ∀ w ∈ l.getLast?, if closed then β (w, true) = (v, false)
        else β (v, false) = (v, false) ∧ β (w, true) = (w, true)) ∧
      (closed = false ↔ 2 ≤ Nat.card {z // β z = z}) := by
  by_cases hopen : ∃ z, β z = z
  · obtain ⟨z₀, hz₀⟩ := hopen
    obtain ⟨x, hx, hxf⟩ := exists_freeSide_false hβ hside hz₀
    have hall : ∀ w, circleSetoid (otherSide E) β x w := fun w => by
      by_contra hn
      exact hn (Setoid.symm' _ (hclass w (fun w' hw' hfix => hn (Setoid.trans' _
        (eqv_of_free_of_card_le_three hβ hthree hx hfix) (Setoid.symm' _ hw'))) x))
    obtain ⟨l, h₁, h₂, h₃, h₄⟩ := exists_memberList (β := β) (β' := β) (closed := false) hside hβ
      hx hxf (fun _ _ => rfl) hall fun z hz _ => ⟨hx, hz⟩
    exact ⟨l, false, h₁, h₂, h₃, h₄, iff_of_true rfl (two_le_card_freeSides β hβ hx)⟩
  · simp only [not_exists] at hopen
    obtain ⟨l, h₁, h₂, h₃, h₄⟩ := exists_closedList hβ hside hopen hclass
    refine ⟨l, true, h₁, h₂, h₃, h₄, iff_of_false (by simp) ?_⟩
    have : IsEmpty {z // β z = z} := ⟨fun z => hopen z.1 z.2⟩
    simp

end NormalSurfaces.Knottedness
