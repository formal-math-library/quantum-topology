import Canon.Other.Proofs.FiniteType.Wheeling.InvolutionGluing
import Mathlib.Logic.Relation

/-!
# Joining arcs in stages

A component of the graph of arcs and glueings has at most two unglued points, the two ends of an
arc of the glueing. Hence glueing by `g₁` and then by `g₂` joins the arcs in the same way as
glueing by both at once, and every component reaches the boundary after both glueings exactly if
it does so at each stage. A further relation, for arcs meeting at a vertex, may be carried along.
-/

namespace Canon.FiniteType

variable {α : Type*}

/-- One step along an arc of `ι` or across a glueing of `g`. -/
def GlueStep (ι g : Equiv.Perm α) (x y : α) : Prop :=
  y = ι x ∨ y = g x

/-- Two points lie in one component of the arcs joined by glueing. -/
def GlueConn (ι g : Equiv.Perm α) : α → α → Prop :=
  Relation.ReflTransGen (GlueStep ι g)

/-- Two points are joined by arcs, glueings and the relation `V`. -/
def GlueReach (ι g : Equiv.Perm α) (V : α → α → Prop) : α → α → Prop :=
  Relation.ReflTransGen fun x y ↦ GlueStep ι g x y ∨ V x y

/-- From every point arcs, glueings and `V` lead to an unglued point of `B`. -/
def GlueReachesBoundary (ι g : Equiv.Perm α) (V : α → α → Prop) (B : α → Prop) : Prop :=
  ∀ x, ∃ b, B b ∧ g b = b ∧ GlueReach ι g V x b

variable {ι g : Equiv.Perm α} {V : α → α → Prop}

/-- One step lies in one component. -/
theorem GlueConn.step {x y : α} (h : GlueStep ι g x y) : GlueConn ι g x y :=
  Relation.ReflTransGen.single h

/-- Lying in one component is transitive. -/
theorem GlueConn.trans {x y z : α} (h : GlueConn ι g x y) (h' : GlueConn ι g y z) :
    GlueConn ι g x z :=
  Relation.ReflTransGen.trans h h'

/-- For involutions lying in one component is symmetric. -/
theorem GlueConn.symm (hι : Function.Involutive ι) (hg : Function.Involutive g) {x y : α}
    (h : GlueConn ι g x y) : GlueConn ι g y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    refine GlueConn.trans (GlueConn.step ?_) ih
    rcases h with rfl | rfl
    · exact Or.inl (hι _).symm
    · exact Or.inr (hg _).symm

/-- Points of one component are joined. -/
theorem GlueConn.reach {x y : α} (h : GlueConn ι g x y) : GlueReach ι g V x y :=
  Relation.ReflTransGen.mono (fun _ _ ↦ Or.inl) x y h

/-- Being joined is transitive. -/
theorem GlueReach.trans {x y z : α} (h : GlueReach ι g V x y) (h' : GlueReach ι g V y z) :
    GlueReach ι g V x z :=
  Relation.ReflTransGen.trans h h'

variable [Fintype α] [DecidableEq α] (hι : Function.Involutive ι) (hg : Function.Involutive g)

/-- An unglued point and the other end of its arc lie in one component. -/
theorem glueConn_glueEnd (a : {x // g x = x}) : GlueConn ι g a (glueEnd hι hg a) := by
  have h : ∀ j : ℕ, GlueConn ι g a (((ι * g) ^ j) (ι a)) := by
    intro j
    induction j with
    | zero => exact GlueConn.step (Or.inl rfl)
    | succ j ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact ih.trans ((GlueConn.step (Or.inr rfl)).trans (GlueConn.step (Or.inl rfl)))
  exact h _

/-- A component has no unglued points but the two ends of its arc. -/
theorem GlueConn.eq_or_eq_glueEnd {a : {x // g x = x}} {b : α} (h : GlueConn ι g a b)
    (hb : g b = b) : b = a ∨ b = glueEnd hι hg a := by
  set k := Nat.find (exists_iterate_mem_unglued hι hg a.2) with hk
  set p : ℕ → α := fun j ↦ ((ι * g) ^ j) (ι a) with hp
  have hsucc : ∀ j, p (j + 1) = ι (g (p j)) := fun j ↦ by
    simp [p, pow_succ', Equiv.Perm.mul_apply]
  -- the points of the path from `a`
  suffices H : ∀ y, GlueConn ι g a y →
      y = a ∨ ∃ j ≤ k, y = p j ∨ (j < k ∧ y = g (p j)) by
    rcases H b h with rfl | ⟨j, hj, rfl | ⟨hj', rfl⟩⟩
    · exact Or.inl rfl
    · rcases hj.lt_or_eq with hlt | rfl
      · exact absurd hb (Nat.find_min (exists_iterate_mem_unglued hι hg a.2) hlt)
      · exact Or.inr rfl
    · refine absurd ?_ (Nat.find_min (exists_iterate_mem_unglued hι hg a.2) hj')
      have := congrArg g hb
      rw [hg, hg] at this
      exact this
  intro y hy
  induction hy with
  | refl => exact Or.inl rfl
  | @tail u y _ hstep ih =>
    rcases ih with rfl | ⟨j, hj, rfl | ⟨hj', rfl⟩⟩
    · rcases hstep with rfl | rfl
      · exact Or.inr ⟨0, Nat.zero_le _, Or.inl (by simp [p])⟩
      · exact Or.inl a.2
    · rcases hstep with rfl | rfl
      · rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact Or.inl (by simp [p, hι (a : α)])
        · refine Or.inr ⟨j - 1, by omega, Or.inr ⟨by omega, ?_⟩⟩
          conv_lhs => rw [show j = j - 1 + 1 by omega, hsucc, hι]
      · rcases hj.lt_or_eq with hlt | rfl
        · exact Or.inr ⟨j, hj, Or.inr ⟨hlt, rfl⟩⟩
        · exact Or.inr ⟨k, le_rfl, Or.inl
            (Nat.find_spec (exists_iterate_mem_unglued hι hg a.2))⟩
    · rcases hstep with rfl | rfl
      · exact Or.inr ⟨j + 1, hj', Or.inl (hsucc j).symm⟩
      · exact Or.inr ⟨j, hj, Or.inl (hg _)⟩

/-- Joined arcs are told by components: the partner of an unglued point is the other unglued
point of its component. -/
theorem glueEnd_eq_of_glueConn {a b : {x // g x = x}} (hne : b ≠ a)
    (h : GlueConn ι g a b) : glueEnd hι hg a = b :=
  ((GlueConn.eq_or_eq_glueEnd hι hg h b.2).resolve_left
    fun e ↦ hne (Subtype.ext e)).symm |> Subtype.ext

section Stages

variable {g₁ : Equiv.Perm α} (hg₁ : Function.Involutive g₁)
  {h : Equiv.Perm {x // g₁ x = x}} (hh : Function.Involutive h)
  (h₁ : ∀ x, g₁ x ≠ x → g x = g₁ x) (h₂ : ∀ x : {x // g₁ x = x}, g x = h x)

include h₁ in
omit [Fintype α] [DecidableEq α] in
/-- Components of the first glueing lie in components of both. -/
theorem glueConn_of_left {x y : α} (hxy : GlueConn ι g₁ x y) : GlueConn ι g x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u y _ hstep ih =>
    rcases hstep with rfl | rfl
    · exact ih.trans (GlueConn.step (Or.inl rfl))
    · by_cases hu : g₁ u = u
      · rwa [hu]
      · exact ih.trans (GlueConn.step (Or.inr (h₁ u hu).symm))

include h₁ h₂ in
/-- Components of the second stage lie in components of both glueings. -/
theorem glueConn_of_stage {x y : {x // g₁ x = x}}
    (hxy : GlueConn (glueArcs hι hg₁) h x y) : GlueConn ι g x y := by
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u y _ hstep ih =>
    rcases hstep with rfl | rfl
    · exact ih.trans (glueConn_of_left h₁ (glueConn_glueEnd hι hg₁ u))
    · exact ih.trans (GlueConn.step (Or.inr (h₂ u).symm))

include h₁ h₂ in
/-- Joining by `g₁` and then by `g₂` is joining by both at once. -/
theorem glueArcs_stages (hι' : ∀ x, ι x ≠ x) (a : {x : {x // g₁ x = x} // h x = x}) :
    (glueArcs hι hg ⟨a.1.1, (h₂ a.1).trans (congrArg Subtype.val a.2)⟩ : α) =
      ((glueArcs (ι := glueArcs hι hg₁) (glueEnd_involutive hι hg₁) hh a :
        {x // g₁ x = x}) : α) := by
  set c := glueArcs (ι := glueArcs hι hg₁) (glueEnd_involutive hι hg₁) hh a with hc
  have hconn : GlueConn ι g a.1.1 c.1.1 :=
    glueConn_of_stage (hι := hι) hg₁ h₁ h₂
      (glueConn_glueEnd (ι := glueArcs hι hg₁) (glueEnd_involutive hι hg₁) hh a)
  have hne : c ≠ a := glueArcs_apply_ne (ι := glueArcs hι hg₁) (glueEnd_involutive hι hg₁) hh
    (fun x ↦ glueArcs_apply_ne hι hg₁ hι' x) a
  have := glueEnd_eq_of_glueConn hι hg
    (a := ⟨a.1.1, (h₂ a.1).trans (congrArg Subtype.val a.2)⟩)
    (b := ⟨c.1.1, (h₂ c.1).trans (congrArg Subtype.val c.2)⟩)
    (fun e ↦ hne (Subtype.ext (Subtype.ext (congrArg Subtype.val e :)))) hconn
  exact congrArg Subtype.val this

variable {B : α → Prop}

include h₁ h₂ in
/-- Every component reaches the boundary after both glueings exactly if it does at both stages. -/
theorem glueReachesBoundary_stages (hV : ∀ x y, V x y → g₁ x = x ∧ g₁ y = y)
    (hB : ∀ x : {x // g₁ x = x}, h x ≠ x → B x) :
    GlueReachesBoundary ι g V B ↔ GlueReachesBoundary ι g₁ V B ∧
      GlueReachesBoundary (glueArcs hι hg₁) h (fun x y ↦ V x y) fun x ↦ B x := by
  constructor
  · intro H
    constructor
    · intro x
      obtain ⟨b, hb, hgb, hxb⟩ := H x
      have hb₁ : g₁ b = b := by
        by_contra e
        exact e ((h₁ b e).symm.trans hgb)
      clear hgb
      induction hxb using Relation.ReflTransGen.head_induction_on with
      | refl => exact ⟨b, hb, hb₁, Relation.ReflTransGen.refl⟩
      | @head x y hxy _ ih =>
        obtain ⟨c, hc, hgc, hyc⟩ := ih
        rcases hxy with (rfl | rfl) | hv
        · exact ⟨c, hc, hgc, .head (Or.inl (Or.inl rfl)) hyc⟩
        · by_cases hx : g₁ x = x
          · by_cases hx' : h ⟨x, hx⟩ = ⟨x, hx⟩
            · exact ⟨c, hc, hgc, by rwa [h₂ ⟨x, hx⟩, hx'] at hyc⟩
            · exact ⟨x, hB ⟨x, hx⟩ hx', hx, Relation.ReflTransGen.refl⟩
          · exact ⟨c, hc, hgc, .head (Or.inl (Or.inr (h₁ x hx))) hyc⟩
        · exact ⟨c, hc, hgc, .head (Or.inr hv) hyc⟩
    · intro a
      obtain ⟨b, hb, hgb, hab⟩ := H a.1
      have hb₁ : g₁ b = b := by
        by_contra e
        exact e ((h₁ b e).symm.trans hgb)
      have hhb : h ⟨b, hb₁⟩ = ⟨b, hb₁⟩ := Subtype.ext ((h₂ ⟨b, hb₁⟩).symm.trans hgb)
      refine ⟨⟨b, hb₁⟩, hb, hhb, ?_⟩
      suffices key : ∀ y, GlueReach ι g V y b → ∀ c : {x // g₁ x = x}, GlueConn ι g₁ c y →
          GlueReach (glueArcs hι hg₁) h (fun x y ↦ V x y) c ⟨b, hb₁⟩ from
        key _ hab a Relation.ReflTransGen.refl
      -- a point reached from `c` at the first stage is `c` or the other end of its arc
      have ends : ∀ (c : {x // g₁ x = x}) (y : α) (hy : g₁ y = y), GlueConn ι g₁ c y →
          GlueReach (glueArcs hι hg₁) h (fun x y ↦ V x y) c ⟨y, hy⟩ := by
        intro c y hy hcy
        rcases GlueConn.eq_or_eq_glueEnd hι hg₁ hcy hy with e | e
        · subst e
          exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (Or.inl (Or.inl (Subtype.ext e)))
      intro y hyb
      induction hyb using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun c hc ↦ ends c b hb₁ hc
      | @head y z hyz _ ih =>
        intro c hcy
        rcases hyz with (rfl | rfl) | hv
        · exact ih c (hcy.trans (GlueConn.step (Or.inl rfl)))
        · by_cases hy : g₁ y = y
          · refine (ends c y hy hcy).trans (GlueReach.trans
              (Relation.ReflTransGen.single (Or.inl (Or.inr (b := h ⟨y, hy⟩ = h ⟨y, hy⟩) rfl)))
              (ih (h ⟨y, hy⟩) ?_))
            rw [h₂ ⟨y, hy⟩]
            exact Relation.ReflTransGen.refl
          · refine ih c (hcy.trans (GlueConn.step (Or.inr ?_)))
            exact h₁ y hy
        · obtain ⟨hy, hz⟩ := hV _ _ hv
          exact (ends c y hy hcy).trans (GlueReach.trans
            (Relation.ReflTransGen.single (Or.inr hv))
            (ih ⟨z, hz⟩ Relation.ReflTransGen.refl))
  · rintro ⟨H₁, H₂⟩ x
    obtain ⟨c, -, hc, hxc⟩ := H₁ x
    obtain ⟨b, hb, hhb, hcb⟩ := H₂ ⟨c, hc⟩
    refine ⟨b, hb, (h₂ b).trans (congrArg Subtype.val hhb), GlueReach.trans (y := c) ?_ ?_⟩
    · refine Relation.ReflTransGen.rec ?_ (fun {u v} _ huv ih ↦ ih.trans ?_) hxc
      · exact Relation.ReflTransGen.refl
      · rcases huv with hs | hv
        · exact (glueConn_of_left h₁ (GlueConn.step hs)).reach
        · exact Relation.ReflTransGen.single (Or.inr hv)
    · suffices ∀ u v, GlueReach (glueArcs hι hg₁) h (fun x y ↦ V x y) u v →
          GlueReach ι g V u.1 v.1 from this _ _ hcb
      intro u v huv
      induction huv with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        refine ih.trans ?_
        rcases hstep with hs | hv
        · exact (glueConn_of_stage (hι := hι) hg₁ h₁ h₂ (GlueConn.step hs)).reach
        · exact Relation.ReflTransGen.single (Or.inr hv)

end Stages


section Extend

variable {g₁ : Equiv.Perm α} {h : Equiv.Perm {x // g₁ x = x}}

/-- Both glueings at once: `h` on the points that `g₁` leaves unglued, `g₁` on the others. -/
def extendGluing (hg₁ : Function.Involutive g₁) (hh : Function.Involutive h) : Equiv.Perm α :=
  Function.Involutive.toPerm (fun x ↦ if hx : g₁ x = x then (h ⟨x, hx⟩ : α) else g₁ x) fun x ↦ by
    by_cases hx : g₁ x = x
    · simp [hx, (h ⟨x, hx⟩).2, hh _]
    · have : g₁ (g₁ x) ≠ g₁ x := fun e ↦ hx (g₁.injective e)
      simp only [dif_neg hx]
      exact (dif_neg this).trans (hg₁ x)

variable (hg₁ : Function.Involutive g₁) (hh : Function.Involutive h) in
omit [Fintype α] in
/-- Both glueings at once form an involution. -/
theorem extendGluing_involutive : Function.Involutive (extendGluing hg₁ hh) :=
  Function.Involutive.toPerm_involutive _

variable (hg₁ : Function.Involutive g₁) (hh : Function.Involutive h) in
omit [Fintype α] in
/-- Both glueings at once agree with the first where it glues. -/
theorem extendGluing_of_ne {x : α} (hx : g₁ x ≠ x) : extendGluing hg₁ hh x = g₁ x :=
  dif_neg hx

variable (hg₁ : Function.Involutive g₁) (hh : Function.Involutive h) in
omit [Fintype α] in
/-- Both glueings at once agree with the second on the points left by the first. -/
theorem extendGluing_coe (x : {x // g₁ x = x}) : extendGluing hg₁ hh x = h x :=
  dif_pos x.2

end Extend

section Sum

variable {β : Type*} [Fintype β] [DecidableEq β] {ι' g' : Equiv.Perm β}
  (hι' : Function.Involutive ι') (hg' : Function.Involutive g')
  (hιs : Function.Involutive (Equiv.sumCongr ι ι'))
  (hgs : Function.Involutive (Equiv.sumCongr g g'))

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- Components of a disjoint union: those on the left. -/
theorem glueReach_inl {V : α → α → Prop} {V' : β → β → Prop} {x y : α}
    (h : GlueReach ι g V x y) :
    GlueReach (Equiv.sumCongr ι ι') (Equiv.sumCongr g g') (Sum.LiftRel V V') (.inl x) (.inl y) :=
  Relation.ReflTransGen.lift Sum.inl (fun u v huv ↦ by
    rcases huv with (rfl | rfl) | hv
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (.inl hv)) x y h

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- Components of a disjoint union: those on the right. -/
theorem glueReach_inr {V : α → α → Prop} {V' : β → β → Prop} {x y : β}
    (h : GlueReach ι' g' V' x y) :
    GlueReach (Equiv.sumCongr ι ι') (Equiv.sumCongr g g') (Sum.LiftRel V V') (.inr x) (.inr y) :=
  Relation.ReflTransGen.lift Sum.inr (fun u v huv ↦ by
    rcases huv with (rfl | rfl) | hv
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (.inr hv)) x y h

/-- Joining arcs in a disjoint union, on the left. -/
theorem glueArcs_sum_inl (hne : ∀ x, ι x ≠ x) (a : {x // g x = x}) :
    (glueArcs hιs hgs ⟨.inl a, congrArg Sum.inl a.2⟩ : α ⊕ β) = .inl (glueArcs hι hg a : α) := by
  refine congrArg Subtype.val (glueEnd_eq_of_glueConn hιs hgs
    (a := ⟨.inl a, congrArg Sum.inl a.2⟩)
    (b := ⟨.inl (glueArcs hι hg a : α), congrArg Sum.inl (glueArcs hι hg a).2⟩)
    (fun e ↦ glueArcs_apply_ne hι hg hne a
      (Subtype.ext (Sum.inl_injective (congrArg Subtype.val e :)))) ?_)
  refine Relation.ReflTransGen.lift Sum.inl (fun u v huv ↦ ?_) _ _ (glueConn_glueEnd hι hg a)
  rcases huv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Joining arcs in a disjoint union, on the right. -/
theorem glueArcs_sum_inr (hne : ∀ x, ι' x ≠ x) (a : {x // g' x = x}) :
    (glueArcs hιs hgs ⟨.inr a, congrArg Sum.inr a.2⟩ : α ⊕ β) =
      .inr (glueArcs hι' hg' a : β) := by
  refine congrArg Subtype.val (glueEnd_eq_of_glueConn hιs hgs
    (a := ⟨.inr a, congrArg Sum.inr a.2⟩)
    (b := ⟨.inr (glueArcs hι' hg' a : β), congrArg Sum.inr (glueArcs hι' hg' a).2⟩)
    (fun e ↦ glueArcs_apply_ne hι' hg' hne a
      (Subtype.ext (Sum.inr_injective (congrArg Subtype.val e :)))) ?_)
  refine Relation.ReflTransGen.lift Sum.inr (fun u v huv ↦ ?_) _ _ (glueConn_glueEnd hι' hg' a)
  rcases huv with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
/-- A disjoint union reaches the boundary exactly if both parts do. -/
theorem glueReachesBoundary_sum {V : α → α → Prop} {V' : β → β → Prop} {B : α → Prop}
    {B' : β → Prop} :
    GlueReachesBoundary (Equiv.sumCongr ι ι') (Equiv.sumCongr g g') (Sum.LiftRel V V')
        (Sum.elim B B') ↔
      GlueReachesBoundary ι g V B ∧ GlueReachesBoundary ι' g' V' B' := by
  constructor
  · intro H
    have key : ∀ u v, GlueReach (Equiv.sumCongr ι ι') (Equiv.sumCongr g g')
        (Sum.LiftRel V V') u v →
        (∀ x, u = .inl x → ∃ y, v = .inl y ∧ GlueReach ι g V x y) ∧
        (∀ x, u = .inr x → ∃ y, v = .inr y ∧ GlueReach ι' g' V' x y) := by
      intro u v huv
      induction huv with
      | refl =>
        exact ⟨fun x hx ↦ ⟨x, hx, Relation.ReflTransGen.refl⟩,
          fun x hx ↦ ⟨x, hx, Relation.ReflTransGen.refl⟩⟩
      | @tail y z _ hstep ih =>
        constructor
        · intro x hx
          obtain ⟨y, rfl, hr⟩ := ih.1 x hx
          rcases hstep with (rfl | rfl) | hv
          · exact ⟨ι y, rfl, hr.tail (Or.inl (Or.inl rfl))⟩
          · exact ⟨g y, rfl, hr.tail (Or.inl (Or.inr rfl))⟩
          · cases hv with
            | inl hv => exact ⟨_, rfl, hr.tail (Or.inr hv)⟩
        · intro x hx
          obtain ⟨y, rfl, hr⟩ := ih.2 x hx
          rcases hstep with (rfl | rfl) | hv
          · exact ⟨ι' y, rfl, hr.tail (Or.inl (Or.inl rfl))⟩
          · exact ⟨g' y, rfl, hr.tail (Or.inl (Or.inr rfl))⟩
          · cases hv with
            | inr hv => exact ⟨_, rfl, hr.tail (Or.inr hv)⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨b, hb, hgb, hr⟩ := H (.inl x)
      obtain ⟨y, rfl, hy⟩ := (key _ _ hr).1 x rfl
      exact ⟨y, hb, Sum.inl_injective hgb, hy⟩
    · obtain ⟨b, hb, hgb, hr⟩ := H (.inr x)
      obtain ⟨y, rfl, hy⟩ := (key _ _ hr).2 x rfl
      exact ⟨y, hb, Sum.inr_injective hgb, hy⟩
  · rintro ⟨H, H'⟩ (x | x)
    · obtain ⟨b, hb, hgb, hr⟩ := H x
      exact ⟨.inl b, hb, congrArg Sum.inl hgb, glueReach_inl hr⟩
    · obtain ⟨b, hb, hgb, hr⟩ := H' x
      exact ⟨.inr b, hb, congrArg Sum.inr hgb, glueReach_inr hr⟩

end Sum

section Transport

variable {β : Type*} {ι' g' : Equiv.Perm β}

omit [Fintype α] [DecidableEq α] in
/-- Reaching the boundary is carried by a bijection of the points that keeps all the data. -/
theorem glueReachesBoundary_congr (e : α ≃ β) (hι : ∀ x, e (ι x) = ι' (e x))
    (hg : ∀ x, e (g x) = g' (e x)) {V : α → α → Prop} {V' : β → β → Prop}
    (hV : ∀ x y, V' (e x) (e y) ↔ V x y) {B : α → Prop} {B' : β → Prop}
    (hB : ∀ x, B' (e x) ↔ B x) :
    GlueReachesBoundary ι g V B ↔ GlueReachesBoundary ι' g' V' B' := by
  have hstep : ∀ x y, GlueStep ι' g' (e x) (e y) ∨ V' (e x) (e y) ↔
      GlueStep ι g x y ∨ V x y := fun x y ↦ by
    refine or_congr (or_congr ?_ ?_) (hV x y)
    · rw [← hι, e.injective.eq_iff]
    · rw [← hg, e.injective.eq_iff]
  constructor
  · intro H x
    obtain ⟨b, hb, hgb, hr⟩ := H (e.symm x)
    refine ⟨e b, (hB b).2 hb, by rw [← hg, hgb], ?_⟩
    have := Relation.ReflTransGen.lift (p := fun p q ↦ GlueStep ι' g' p q ∨ V' p q) e
      (fun u v huv ↦ (hstep u v).2 huv) _ _ hr
    simpa [Function.onFun, e.apply_symm_apply, GlueReach] using this
  · intro H x
    obtain ⟨b, hb, hgb, hr⟩ := H (e x)
    obtain ⟨b, rfl⟩ := e.surjective b
    refine ⟨b, (hB b).1 hb, e.injective ((hg b).trans hgb), ?_⟩
    have := Relation.ReflTransGen.lift (p := fun p q ↦ GlueStep ι g p q ∨ V p q) e.symm
      (fun u v huv ↦ (hstep (e.symm u) (e.symm v)).1 (by simpa using huv)) _ _ hr
    simpa [Function.onFun, GlueReach] using this

end Transport

end Canon.FiniteType
