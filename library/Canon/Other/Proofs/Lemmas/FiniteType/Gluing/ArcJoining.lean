import Canon.Other.Proofs.FiniteType.Wheeling.InvolutionGluing
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Components of joined arcs

Arcs joined at glued end points form paths between unglued points and closed circles. We
characterise the pairing of the unglued points by lying on one path, count the circles, and show
that gluing in two steps gives the paths of gluing at once and adds the numbers of circles.
-/

namespace Canon.FiniteType

variable {α : Type*} {ι g : Equiv.Perm α}

/-- One arc or one gluing leads from one point to the other. -/
def ArcStep (ι g : Equiv.Perm α) (p q : α) : Prop := q = ι p ∨ q = g p

/-- The paths and circles formed by the arcs. -/
abbrev ArcComponent (ι g : Equiv.Perm α) : Type _ := Quot (ArcStep ι g)

/-- The circles: components without unglued points. -/
abbrev ClosedComponent (ι g : Equiv.Perm α) : Type _ :=
  {c : ArcComponent ι g // ∀ p, Quot.mk _ p = c → g p ≠ p}

/-- The number of circles formed when the arcs of `ι` are joined by `g`. -/
noncomputable def numCircles (ι g : Equiv.Perm α) : ℕ := Nat.card (ClosedComponent ι g)

/-- An arc does not leave its component. -/
theorem mk_arc (p : α) : Quot.mk (ArcStep ι g) (ι p) = Quot.mk _ p :=
  (Quot.sound (show ArcStep ι g p (ι p) from Or.inl rfl)).symm

/-- A glued point lies on the same component. -/
theorem mk_glue (p : α) : Quot.mk (ArcStep ι g) (g p) = Quot.mk _ p :=
  (Quot.sound (show ArcStep ι g p (g p) from Or.inr rfl)).symm

/-- A set closed under arcs and gluings contains the components of its points. -/
theorem mem_of_mk_eq (hι : Function.Involutive ι) (hg : Function.Involutive g) {S : Set α}
    (hSι : ∀ p ∈ S, ι p ∈ S) (hSg : ∀ p ∈ S, g p ∈ S) {a q : α} (ha : a ∈ S)
    (h : Quot.mk (ArcStep ι g) q = Quot.mk _ a) : q ∈ S := by
  let f : ArcComponent ι g → Prop := Quot.lift (· ∈ S) fun p q hpq => by
    rcases hpq with rfl | rfl
    · exact propext ⟨hSι p, fun h => by simpa [hι p] using hSι _ h⟩
    · exact propext ⟨hSg p, fun h => by simpa [hg p] using hSg _ h⟩
  exact (congrArg f h).mpr ha

variable [Fintype α] [DecidableEq α] (hι : Function.Involutive ι) (hg : Function.Involutive g)

/-- The end of the path from an unglued point is on its component. -/
theorem mk_glueArcs (a : {x // g x = x}) :
    Quot.mk (ArcStep ι g) (glueArcs hι hg a : α) = Quot.mk _ (a : α) := by
  have h : ∀ j : ℕ, Quot.mk (ArcStep ι g) (((ι * g) ^ j) (ι a)) = Quot.mk _ (a : α) := by
    intro j
    induction j with
    | zero => simp [mk_arc]
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, mk_arc, mk_glue, ih]
  exact h _

/-- Joined arcs pair the free points. -/
theorem glueArcs_involutive : Function.Involutive (glueArcs hι hg) := glueEnd_involutive hι hg

/-- The unglued points of a component are the two ends of its path. -/
theorem eq_or_eq_glueArcs {a b : {x // g x = x}}
    (h : Quot.mk (ArcStep ι g) (b : α) = Quot.mk _ (a : α)) : b = a ∨ b = glueArcs hι hg a := by
  set k := Nat.find (exists_iterate_mem_unglued hι hg a.2)
  set p : ℕ → α := fun j => ((ι * g) ^ j) (ι a)
  have hp : ∀ j, p (j + 1) = ι (g (p j)) := fun j => by
    simp [p, pow_succ', Equiv.Perm.mul_apply]
  have hk : g (p k) = p k := Nat.find_spec (exists_iterate_mem_unglued hι hg a.2)
  have hne : ∀ j < k, g (p j) ≠ p j := fun j hj =>
    Nat.find_min (exists_iterate_mem_unglued hι hg a.2) hj
  let S : Set α := {q | q = a ∨ ∃ j ≤ k, q = p j ∨ q = g (p j)}
  have hS : (b : α) ∈ S := by
    refine mem_of_mk_eq hι hg ?_ ?_ (Or.inl rfl) h
    · rintro q (rfl | ⟨j, hj, rfl | rfl⟩)
      · exact Or.inr ⟨0, Nat.zero_le _, Or.inl (by simp [p])⟩
      · rcases j with - | j
        · exact Or.inl (by simp [p, hι (a : α)])
        · exact Or.inr ⟨j, by omega, Or.inr (by rw [hp, hι])⟩
      · rcases lt_or_eq_of_le hj with hj | rfl
        · exact Or.inr ⟨j + 1, hj, Or.inl (hp j).symm⟩
        · rw [hk]
          rcases hj' : k with - | m
          · exact Or.inl (by simp [p, hι (a : α)])
          · exact Or.inr ⟨m, by omega, Or.inr (by rw [hp, hι])⟩
    · rintro q (rfl | ⟨j, hj, rfl | rfl⟩)
      · exact Or.inl a.2
      · exact Or.inr ⟨j, hj, Or.inr rfl⟩
      · exact Or.inr ⟨j, hj, Or.inl (hg _)⟩
  have hend : ∀ j ≤ k, g (p j) = p j → j = k := fun j hj h' =>
    hj.eq_or_lt.resolve_right fun hlt => hne j hlt h'
  rcases hS with h' | ⟨j, hj, h' | h'⟩
  · exact Or.inl (Subtype.ext h')
  · obtain rfl := hend j hj (h' ▸ b.2)
    exact Or.inr (Subtype.ext h')
  · have hfix : g (p j) = p j := by
      have := b.2
      rw [h', hg] at this
      exact this.symm
    obtain rfl := hend j hj hfix
    exact Or.inr (Subtype.ext (h'.trans hfix))

/-- The pairing of unglued points is determined by lying on one component. -/
theorem glueArcs_eq_of_mk_eq {a b : {x // g x = x}}
    (h : Quot.mk (ArcStep ι g) (b : α) = Quot.mk _ (a : α)) (hne : b ≠ a) :
    glueArcs hι hg a = b :=
  ((eq_or_eq_glueArcs hι hg h).resolve_left hne).symm

section Compose

variable {g₁ g₂ : Equiv.Perm α} (hg₁ : Function.Involutive g₁) (hg₂ : Function.Involutive g₂)
  (hsplit : ∀ x, g x = g₁ x ∧ g₂ x = x ∨ g x = g₂ x ∧ g₁ x = x)

/-- The gluings of the second step, on the points left by the first. -/
def restGluing (hd : ∀ x, g₁ x = x → g₁ (g₂ x) = g₂ x) : Equiv.Perm {x // g₁ x = x} where
  toFun x := ⟨g₂ x, hd x x.2⟩
  invFun x := ⟨g₂ x, hd x x.2⟩
  left_inv x := Subtype.ext (hg₂ _)
  right_inv x := Subtype.ext (hg₂ _)

omit [Fintype α] [DecidableEq α] in
/-- The second gluing, on points. -/
@[simp] theorem coe_restGluing (hd : ∀ x, g₁ x = x → g₁ (g₂ x) = g₂ x)
    (x : {x // g₁ x = x}) : (restGluing hg₂ hd x : α) = g₂ x := rfl

include hg₂ hsplit in
/-- The second gluing keeps the points left by the first. -/
theorem fixed_step_apply {x : α} (h : g₁ x = x) : g₁ (g₂ x) = g₂ x := by
  by_cases hx : g₂ x = x
  · rw [hx, h]
  · rcases hsplit (g₂ x) with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact absurd (by rw [hg₂] at h2; exact h2.symm) hx
    · exact h2

include hι hg hg₁ in
/-- Being on one component after gluing at once or in two steps is the same. -/
theorem mk_eq_mk_compose (a b : {x // g₁ x = x}) :
    Quot.mk (ArcStep ι g) (b : α) = Quot.mk _ (a : α) ↔
      Quot.mk (ArcStep (glueArcs hι hg₁)
          (restGluing hg₂ (fun _ h => fixed_step_apply hg₂ hsplit h))) b = Quot.mk _ a := by
  have hfine : ∀ p q : α, Quot.mk (ArcStep ι g₁) p = Quot.mk _ q →
      Quot.mk (ArcStep ι g) p = Quot.mk _ q := by
    intro p q h
    refine congrArg (Quot.lift (fun x => Quot.mk (ArcStep ι g) x) fun x y hxy => ?_) h
    rcases hxy with rfl | rfl
    · exact (mk_arc x).symm
    · rcases hsplit x with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [← h1]; exact (mk_glue x).symm
      · rw [h2]
  constructor
  · intro h
    let S : Set α := {p | ∀ c : {x // g₁ x = x}, Quot.mk (ArcStep ι g₁) (c : α) = Quot.mk _ p →
      Quot.mk (ArcStep (glueArcs hι hg₁)
          (restGluing hg₂ (fun _ h => fixed_step_apply hg₂ hsplit h))) c = Quot.mk _ a}
    refine mem_of_mk_eq hι hg (S := S) ?_ ?_ ?_ h b rfl
    · exact fun p hp c hc => hp c (hc.trans (mk_arc p))
    · intro p hp c hc
      rcases hsplit p with ⟨h1, -⟩ | ⟨h2, h1⟩
      · rw [h1, mk_glue] at hc
        exact hp c hc
      · rw [h2] at hc
        rcases eq_or_eq_glueArcs hι hg₁ (a :=
            ⟨g₂ p, fixed_step_apply hg₂ hsplit h1⟩) hc with hc' | hc' <;> rw [hc']
        · exact (mk_glue (g := restGluing hg₂ (fun _ h => fixed_step_apply hg₂ hsplit h))
              ⟨p, h1⟩).trans (hp ⟨p, h1⟩ rfl)
        · rw [mk_arc]
          exact (mk_glue (g := restGluing hg₂ (fun _ h => fixed_step_apply hg₂ hsplit h))
              ⟨p, h1⟩).trans (hp ⟨p, h1⟩ rfl)
    · intro c hc
      rcases eq_or_eq_glueArcs hι hg₁ hc with hc' | hc' <;> rw [hc']
      exact mk_arc _
  · intro h
    refine congrArg (Quot.lift (fun x : {x // g₁ x = x} => Quot.mk (ArcStep ι g) (x : α))
      fun x y hxy => ?_) h
    rcases hxy with rfl | rfl
    · exact (hfine _ _ (mk_glueArcs hι hg₁ x)).symm
    · rw [coe_restGluing]
      rcases hsplit (x : α) with ⟨-, h2⟩ | ⟨h1, -⟩
      · rw [h2]
      · rw [← h1]; exact (mk_glue _).symm

omit [Fintype α] [DecidableEq α] in
include hsplit in
/-- Unglued after both steps is unglued. -/
theorem fixed_iff_compose (x : α) : g x = x ↔ g₁ x = x ∧ g₂ x = x := by
  rcases hsplit x with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, h']

include hι hg hg₁ in
/-- Gluing in two steps adds the numbers of circles. -/
theorem numCircles_compose :
    numCircles ι g = numCircles ι g₁ +
      numCircles (glueArcs hι hg₁) (restGluing hg₂ (fun _ h => fixed_step_apply hg₂ hsplit h)) := by
  have hmk : ∀ x y : α, ArcStep ι g₁ x y →
      Quot.mk (ArcStep ι g) x = Quot.mk _ y := by
    rintro x y (rfl | rfl)
    · exact (mk_arc x).symm
    · rcases hsplit x with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [← h1]; exact (mk_glue x).symm
      · rw [h2]
  let up₁ : ArcComponent ι g₁ → ArcComponent ι g := Quot.lift (Quot.mk _) hmk
  let up₂ : ArcComponent (glueArcs hι hg₁)
      (restGluing hg₂ (fun _ h => fixed_step_apply hg₂ hsplit h)) → ArcComponent ι g :=
    Quot.lift (fun x => Quot.mk _ (x : α)) fun x y h =>
      (mk_eq_mk_compose hι hg hg₁ hg₂ hsplit y x).2 (Quot.sound h)
  -- a circle of the first step is a whole component
  have hwhole : ∀ c : ClosedComponent ι g₁, ∀ q : α, Quot.mk (ArcStep ι g) q = up₁ c.1 →
      Quot.mk (ArcStep ι g₁) q = c.1 := by
    rintro ⟨c, hc⟩ q hq
    induction c using Quot.ind with
    | _ p =>
      refine mem_of_mk_eq hι hg (S := {x | Quot.mk (ArcStep ι g₁) x = Quot.mk _ p})
        (fun x hx => (mk_arc x).trans hx) (fun x hx => ?_) rfl hq
      rcases hsplit x with ⟨h1, -⟩ | ⟨-, h2⟩
      · rw [h1]; exact (mk_glue x).trans hx
      · exact absurd h2 (hc x hx)
  have h₁ : ∀ c : ClosedComponent ι g₁, ∀ q, Quot.mk (ArcStep ι g) q = up₁ c.1 → g q ≠ q :=
    fun c q hq h => c.2 q (hwhole c q hq) ((fixed_iff_compose hsplit q).1 h).1
  have h₂ : ∀ c : ClosedComponent (glueArcs hι hg₁)
      (restGluing hg₂ (fun _ h => fixed_step_apply hg₂ hsplit h)),
      ∀ q, Quot.mk (ArcStep ι g) q = up₂ c.1 → g q ≠ q := by
    rintro ⟨c, hc⟩ q hq h
    obtain ⟨h1, h2⟩ := (fixed_iff_compose hsplit q).1 h
    induction c using Quot.ind with
    | _ x =>
      exact hc ⟨q, h1⟩ ((mk_eq_mk_compose hι hg hg₁ hg₂ hsplit x ⟨q, h1⟩).1 hq) (Subtype.ext h2)
  unfold numCircles
  rw [← Nat.card_sum]
  refine (Nat.card_congr (Equiv.ofBijective (Sum.elim (fun c => (⟨up₁ c.1, h₁ c⟩ :
    ClosedComponent ι g)) fun c => ⟨up₂ c.1, h₂ c⟩) ⟨?_, ?_⟩)).symm
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩) (⟨d, hd'⟩ | ⟨d, hd'⟩) h <;>
      induction c using Quot.ind <;> induction d using Quot.ind <;> rename_i x y <;>
      simp only [Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq] at h
    · exact congrArg Sum.inl (Subtype.ext (hwhole ⟨_, hd'⟩ x h))
    · exact absurd y.2 (hc y (hwhole ⟨_, hc⟩ y h.symm))
    · exact absurd x.2 (hd' x (hwhole ⟨_, hd'⟩ x h))
    · exact congrArg Sum.inr (Subtype.ext ((mk_eq_mk_compose hι hg hg₁ hg₂ hsplit y x).1 h))
  · rintro ⟨c, hc⟩
    induction c using Quot.ind with
    | _ p =>
      by_cases hx : ∃ x, g₁ x = x ∧ Quot.mk (ArcStep ι g) x = Quot.mk _ p
      · obtain ⟨x, hx, hxp⟩ := hx
        refine ⟨.inr ⟨Quot.mk _ ⟨x, hx⟩, fun y hy hfix => ?_⟩, Subtype.ext hxp⟩
        exact hc y (((mk_eq_mk_compose hι hg hg₁ hg₂ hsplit ⟨x, hx⟩ y).2 hy).trans hxp)
          ((fixed_iff_compose hsplit _).2 ⟨y.2, congrArg Subtype.val hfix⟩)
      · refine ⟨.inl ⟨Quot.mk _ p, fun q hq hfix => hx ⟨q, hfix, ?_⟩⟩, rfl⟩
        exact congrArg up₁ hq

end Compose

section Transport

variable {β : Type*} {ι' g' : Equiv.Perm β}

omit [Fintype α] [DecidableEq α] in
/-- The number of circles does not change under a bijection of the points. -/
theorem numCircles_congr (e : α ≃ β) (heι : ∀ x, e (ι x) = ι' (e x))
    (heg : ∀ x, e (g x) = g' (e x)) : numCircles ι g = numCircles ι' g' := by
  let E : ArcComponent ι g ≃ ArcComponent ι' g' := Quot.congr e fun x y => by
    simp [ArcStep, ← heι, ← heg]
  refine Nat.card_congr (E.subtypeEquiv fun c => ?_)
  induction c using Quot.ind with
  | _ x =>
    refine ⟨fun h p hp => ?_, fun h p hp => ?_⟩
    · obtain ⟨q, rfl⟩ := e.surjective p
      rw [← heg, e.injective.ne_iff]
      exact h q (E.injective hp)
    · have := h (e p) (congrArg E hp)
      rwa [← heg, e.injective.ne_iff] at this

end Transport

end Canon.FiniteType
