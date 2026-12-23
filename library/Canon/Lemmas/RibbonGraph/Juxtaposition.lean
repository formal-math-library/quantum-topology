/-
Juxtaposition of coloured ribbon diagrams over the square: the disjoint union of two diagrams
and the image of a diagram under a block (Cooke, Excision of skein categories and factorisation
homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.Block
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.CategoryTheory.EqToHom

/-!
# Juxtaposition of ribbon diagrams

The tensor product of two ribbon diagrams over the square puts the first diagram into one half
of the cube and the second into the other half. This file builds such diagrams in three steps.

* `RibbonGraphB.sum`, `RibbonGraphB.Colouring.sum`: the disjoint union of two coloured ribbon
  graphs.
* `RibbonGraphB.Diagram.union`: the union of two diagrams with no point in common, a diagram
  between the unions of their boundaries, with figure the union of the two figures
  (`RibbonGraphB.Diagram.figure_union`).
* `RibbonGraphB.Diagram.moveBy`: the image of a diagram under the map of space given by one
  block that preserves orientation and carries the open square into itself, with figure the
  image of the figure (`RibbonGraphB.Diagram.figure_moveBy`).
* `RibbonGraphB.exists_diagram_juxtapose`: two diagrams moved by two blocks with disjoint images
  form one diagram.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff Topology

universe v u

namespace RibbonGraphB

/-- The disjoint union of two ribbon graphs: the ribbons and coupons of the first come first. -/
abbrev sum (Γ₁ Γ₂ : RibbonGraphB) : RibbonGraphB where
  ribbons := Γ₁.ribbons + Γ₂.ribbons
  coupons := Γ₁.coupons + Γ₂.coupons
  dir := Fin.addCases Γ₁.dir Γ₂.dir
  annular := Fin.addCases Γ₁.annular Γ₂.annular
  legs c top := Fin.addCases
    (fun c => (Γ₁.legs c top).map fun b => (Fin.castAdd Γ₂.ribbons b.1, b.2))
    (fun c => (Γ₂.legs c top).map fun b => (Fin.natAdd Γ₁.ribbons b.1, b.2)) c
  legs_nodup c top := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simp only [Fin.addCases_left]
      refine (Γ₁.legs_nodup c top).map fun a b h => ?_
      simp only [Prod.mk.injEq, Fin.castAdd_inj] at h
      exact Prod.ext h.1 h.2
    · simp only [Fin.addCases_right]
      refine (Γ₂.legs_nodup c top).map fun a b h => ?_
      simp only [Prod.mk.injEq, Fin.natAdd_inj] at h
      exact Prod.ext h.1 h.2
  legs_disjoint c top c' top' h := by
    refine Fin.addCases (fun c h => ?_) (fun c h => ?_) c h <;>
      refine Fin.addCases (fun c' h => ?_) (fun c' h => ?_) c' h
    · simp only [Fin.addCases_left]
      intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, hb, hab⟩ := List.mem_map.1 hx'
      simp only [Prod.mk.injEq, Fin.castAdd_inj] at hab
      have : b = a := Prod.ext hab.1 hab.2
      subst this
      refine Γ₁.legs_disjoint c top c' top' (fun h' => h ?_) ha hb
      simp only [Prod.mk.injEq] at h' ⊢
      exact ⟨by rw [h'.1], h'.2⟩
    · simp only [Fin.addCases_left, Fin.addCases_right]
      intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, hb, hab⟩ := List.mem_map.1 hx'
      simp only [Prod.mk.injEq] at hab
      have := congrArg Fin.val hab.1
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · simp only [Fin.addCases_left, Fin.addCases_right]
      intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, hb, hab⟩ := List.mem_map.1 hx'
      simp only [Prod.mk.injEq] at hab
      have := congrArg Fin.val hab.1
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · simp only [Fin.addCases_right]
      intro x hx hx'
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      obtain ⟨b, hb, hab⟩ := List.mem_map.1 hx'
      simp only [Prod.mk.injEq, Fin.natAdd_inj] at hab
      have : b = a := Prod.ext hab.1 hab.2
      subst this
      refine Γ₂.legs_disjoint c top c' top' (fun h' => h ?_) ha hb
      simp only [Prod.mk.injEq] at h' ⊢
      exact ⟨by rw [h'.1], h'.2⟩
  annular_not_leg r e c top := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simp only [Fin.addCases_left]
      intro hr hx
      obtain ⟨a, ha, hab⟩ := List.mem_map.1 hx
      simp only [Prod.mk.injEq, Fin.castAdd_inj] at hab
      have : a = (r, e) := Prod.ext hab.1 hab.2
      subst this
      exact Γ₁.annular_not_leg _ _ c top hr ha
    · simp only [Fin.addCases_left, Fin.addCases_right]
      intro _ hx
      obtain ⟨a, ha, hab⟩ := List.mem_map.1 hx
      simp only [Prod.mk.injEq] at hab
      have := congrArg Fin.val hab.1
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · simp only [Fin.addCases_left, Fin.addCases_right]
      intro _ hx
      obtain ⟨a, ha, hab⟩ := List.mem_map.1 hx
      simp only [Prod.mk.injEq] at hab
      have := congrArg Fin.val hab.1
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · simp only [Fin.addCases_right]
      intro hr hx
      obtain ⟨a, ha, hab⟩ := List.mem_map.1 hx
      simp only [Prod.mk.injEq, Fin.natAdd_inj] at hab
      have : a = (r, e) := Prod.ext hab.1 hab.2
      subst this
      exact Γ₂.annular_not_leg _ _ c top hr ha

variable (Γ₁ Γ₂ : RibbonGraphB)

/-- The legs of a coupon of the first graph in the disjoint union. -/
theorem sum_legs_castAdd (c : Fin Γ₁.coupons) (top : Bool) :
    (Γ₁.sum Γ₂).legs (Fin.castAdd Γ₂.coupons c) top =
      (Γ₁.legs c top).map fun b => (Fin.castAdd Γ₂.ribbons b.1, b.2) := by
  simp [sum]

/-- The legs of a coupon of the second graph in the disjoint union. -/
theorem sum_legs_natAdd (c : Fin Γ₂.coupons) (top : Bool) :
    (Γ₁.sum Γ₂).legs (Fin.natAdd Γ₁.coupons c) top =
      (Γ₂.legs c top).map fun b => (Fin.natAdd Γ₁.ribbons b.1, b.2) := by
  simp [sum]

/-- A base of a ribbon of the first graph is free in the disjoint union exactly when it is free
in the first graph. -/
theorem sum_isFree_castAdd (b : Fin Γ₁.ribbons × Bool) :
    (Γ₁.sum Γ₂).IsFree (Fin.castAdd Γ₂.ribbons b.1, b.2) ↔ Γ₁.IsFree b := by
  have hann : (Γ₁.sum Γ₂).annular (Fin.castAdd Γ₂.ribbons b.1) = Γ₁.annular b.1 := by
    simp
  unfold IsFree
  rw [hann]
  refine and_congr_right fun _ => ⟨fun h c top hb => ?_, fun h c top => ?_⟩
  · refine h (Fin.castAdd Γ₂.coupons c) top ?_
    rw [sum_legs_castAdd]
    exact List.mem_map.2 ⟨b, hb, rfl⟩
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · rw [sum_legs_castAdd]
      intro hx
      obtain ⟨a, ha, hab⟩ := List.mem_map.1 hx
      simp only [Prod.mk.injEq, Fin.castAdd_inj] at hab
      have : a = b := Prod.ext hab.1 hab.2
      subst this
      exact h c top ha
    · rw [sum_legs_natAdd]
      intro hx
      obtain ⟨a, ha, hab⟩ := List.mem_map.1 hx
      simp only [Prod.mk.injEq] at hab
      have := congrArg Fin.val hab.1
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega

/-- A base of a ribbon of the second graph is free in the disjoint union exactly when it is free
in the second graph. -/
theorem sum_isFree_natAdd (b : Fin Γ₂.ribbons × Bool) :
    (Γ₁.sum Γ₂).IsFree (Fin.natAdd Γ₁.ribbons b.1, b.2) ↔ Γ₂.IsFree b := by
  have hann : (Γ₁.sum Γ₂).annular (Fin.natAdd Γ₁.ribbons b.1) = Γ₂.annular b.1 := by
    simp
  unfold IsFree
  rw [hann]
  refine and_congr_right fun _ => ⟨fun h c top hb => ?_, fun h c top => ?_⟩
  · refine h (Fin.natAdd Γ₁.coupons c) top ?_
    rw [sum_legs_natAdd]
    exact List.mem_map.2 ⟨b, hb, rfl⟩
  · refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · rw [sum_legs_castAdd]
      intro hx
      obtain ⟨a, ha, hab⟩ := List.mem_map.1 hx
      simp only [Prod.mk.injEq] at hab
      have := congrArg Fin.val hab.1
      simp only [Fin.val_natAdd, Fin.val_castAdd] at this
      omega
    · rw [sum_legs_natAdd]
      intro hx
      obtain ⟨a, ha, hab⟩ := List.mem_map.1 hx
      simp only [Prod.mk.injEq, Fin.natAdd_inj] at hab
      have : a = b := Prod.ext hab.1 hab.2
      subst this
      exact h c top ha

/-- The direction of a ribbon of the first graph at a base is the same in the disjoint union. -/
theorem sum_upward_castAdd (b : Fin Γ₁.ribbons × Bool) (below : Bool) :
    (Γ₁.sum Γ₂).upward (Fin.castAdd Γ₂.ribbons b.1, b.2) below = Γ₁.upward b below := by
  simp [upward]

/-- The direction of a ribbon of the second graph at a base is the same in the disjoint
union. -/
theorem sum_upward_natAdd (b : Fin Γ₂.ribbons × Bool) (below : Bool) :
    (Γ₁.sum Γ₂).upward (Fin.natAdd Γ₁.ribbons b.1, b.2) below = Γ₂.upward b below := by
  simp [upward]

section Colouring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {Γ₁ Γ₂}

/-- The object carried by a base of a coupon of the first graph is the same in the disjoint
union, for the colours of the two graphs put together. -/
theorem sum_baseColour_castAdd (col₁ : Fin Γ₁.ribbons → C) (col₂ : Fin Γ₂.ribbons → C)
    (c : Fin Γ₁.coupons) (top : Bool) :
    (Γ₁.sum Γ₂).baseColour (Fin.addCases col₁ col₂) (Fin.castAdd Γ₂.coupons c) top =
      Γ₁.baseColour col₁ c top := by
  unfold baseColour
  rw [sum_legs_castAdd, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  show (if (Γ₁.sum Γ₂).upward (Fin.castAdd Γ₂.ribbons b.1, b.2) (!top) then
    Fin.addCases col₁ col₂ (Fin.castAdd Γ₂.ribbons b.1) else
    (Fin.addCases (motive := fun _ => C) col₁ col₂ (Fin.castAdd Γ₂.ribbons b.1))ᘁ) = _
  rw [sum_upward_castAdd, Fin.addCases_left]
  rfl

/-- The object carried by a base of a coupon of the second graph is the same in the disjoint
union, for the colours of the two graphs put together. -/
theorem sum_baseColour_natAdd (col₁ : Fin Γ₁.ribbons → C) (col₂ : Fin Γ₂.ribbons → C)
    (c : Fin Γ₂.coupons) (top : Bool) :
    (Γ₁.sum Γ₂).baseColour (Fin.addCases col₁ col₂) (Fin.natAdd Γ₁.coupons c) top =
      Γ₂.baseColour col₂ c top := by
  unfold baseColour
  rw [sum_legs_natAdd, List.map_map]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  show (if (Γ₁.sum Γ₂).upward (Fin.natAdd Γ₁.ribbons b.1, b.2) (!top) then
    Fin.addCases col₁ col₂ (Fin.natAdd Γ₁.ribbons b.1) else
    (Fin.addCases (motive := fun _ => C) col₁ col₂ (Fin.natAdd Γ₁.ribbons b.1))ᘁ) = _
  rw [sum_upward_natAdd, Fin.addCases_right]
  rfl

/-- The colouring of the disjoint union of two coloured ribbon graphs. -/
def Colouring.sum (κ₁ : Γ₁.Colouring C) (κ₂ : Γ₂.Colouring C) : (Γ₁.sum Γ₂).Colouring C where
  ribbon := Fin.addCases κ₁.ribbon κ₂.ribbon
  coupon c := Fin.addCases
    (motive := fun c => (Γ₁.sum Γ₂).baseColour (Fin.addCases κ₁.ribbon κ₂.ribbon) c false ⟶
      (Γ₁.sum Γ₂).baseColour (Fin.addCases κ₁.ribbon κ₂.ribbon) c true)
    (fun c => eqToHom (sum_baseColour_castAdd κ₁.ribbon κ₂.ribbon c false) ≫ κ₁.coupon c ≫
      eqToHom (sum_baseColour_castAdd κ₁.ribbon κ₂.ribbon c true).symm)
    (fun c => eqToHom (sum_baseColour_natAdd κ₁.ribbon κ₂.ribbon c false) ≫ κ₂.coupon c ≫
      eqToHom (sum_baseColour_natAdd κ₁.ribbon κ₂.ribbon c true).symm) c

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Conjugating a morphism by identities of equal objects does not change it as an arrow. -/
theorem arrow_mk_eqToHom_comp {X Y X' Y' : C} (f : X ⟶ Y) (h : X' = X) (h' : Y = Y') :
    Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f := by
  subst h
  subst h'
  simp

/-- The colour of a coupon of the first graph is the same arrow in the disjoint union. -/
theorem Colouring.sum_coupon_castAdd (κ₁ : Γ₁.Colouring C) (κ₂ : Γ₂.Colouring C)
    (c : Fin Γ₁.coupons) :
    Arrow.mk ((κ₁.sum κ₂).coupon (Fin.castAdd Γ₂.coupons c)) = Arrow.mk (κ₁.coupon c) := by
  simp only [Colouring.sum, Fin.addCases_left]
  exact arrow_mk_eqToHom_comp _ _ _

/-- The colour of a coupon of the second graph is the same arrow in the disjoint union. -/
theorem Colouring.sum_coupon_natAdd (κ₁ : Γ₁.Colouring C) (κ₂ : Γ₂.Colouring C)
    (c : Fin Γ₂.coupons) :
    Arrow.mk ((κ₁.sum κ₂).coupon (Fin.natAdd Γ₁.coupons c)) = Arrow.mk (κ₂.coupon c) := by
  simp only [Colouring.sum, Fin.addCases_right]
  exact arrow_mk_eqToHom_comp _ _ _

end Colouring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

variable {A B A' B' X Y : Boundary C}

/-- Every point of a ribbon of a diagram is a point of the diagram. -/
theorem strand_mem_support (D : Diagram A B) (r : Fin D.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : D.strand r s ∈ D.support :=
  Or.inl (mem_iUnion.2 ⟨r, mem_image_of_mem _ hs⟩)

/-- Every point of a coupon of a diagram is a point of the diagram. -/
theorem plaque_mem_support (D : Diagram A B) (c : Fin D.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : D.plaque c q ∈ D.support :=
  Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩)

/-- The union of two diagrams that have no point in common, between the unions of their
boundaries. -/
def union (F : Diagram A B) (G : Diagram A' B') (hdisj : Disjoint F.support G.support)
    (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts) : Diagram X Y where
  graph := F.graph.sum G.graph
  colouring := F.colouring.sum G.colouring
  strand := Fin.addCases F.strand G.strand
  framing := Fin.addCases F.framing G.framing
  plaque := Fin.addCases F.plaque G.plaque
  boundary_covered top a ha := by
    have ha' : a ∈ (if top then B else A).pts ∨ a ∈ (if top then B' else A').pts := by
      cases top
      · simpa [hX] using ha
      · simpa [hY] using ha
    rcases ha' with h | h
    · obtain ⟨b, hb, hb'⟩ := F.boundary_covered top a h
      exact ⟨(Fin.castAdd _ b.1, b.2), (sum_isFree_castAdd _ _ b).2 hb, by simpa using hb'⟩
    · obtain ⟨b, hb, hb'⟩ := G.boundary_covered top a h
      exact ⟨(Fin.natAdd _ b.1, b.2), (sum_isFree_natAdd _ _ b).2 hb, by simpa using hb'⟩
  plaque_upward c q hq := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa using F.plaque_upward c q hq
    · simpa using G.plaque_upward c q hq
  strand_contDiff r := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simpa using F.strand_contDiff r
    · simpa using G.strand_contDiff r
  framing_contDiff r := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simpa using F.framing_contDiff r
    · simpa using G.framing_contDiff r
  plaque_contDiff c := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa using F.plaque_contDiff c
    · simpa using G.plaque_contDiff c
  framing_independent r s hs := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simpa using F.framing_independent r s hs
    · simpa using G.framing_independent r s hs
  plaque_immersion c q hq := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa using F.plaque_immersion c q hq
    · simpa using G.plaque_immersion c q hq
  annular_periodic r := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · simpa using F.annular_periodic r
    · simpa using G.annular_periodic r
  strand_injective r r' s s' hs hs' := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
      refine Fin.addCases (fun r' => ?_) (fun r' => ?_) r'
    · intro h
      simp only [Fin.addCases_left] at h
      obtain ⟨h1, h2⟩ := F.strand_injective r r' s s' hs hs' h
      exact ⟨by rw [h1], by simpa using h2⟩
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ F.strand_mem_support r hs)
        (fun h' => disjoint_left.1 hdisj h' (G.strand_mem_support r' hs'))
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ G.strand_mem_support r hs)
        (fun h' => disjoint_right.1 hdisj h' (F.strand_mem_support r' hs'))
    · intro h
      simp only [Fin.addCases_right] at h
      obtain ⟨h1, h2⟩ := G.strand_injective r r' s s' hs hs' h
      exact ⟨by rw [h1], by simpa using h2⟩
  plaque_injective c c' q q' hq hq' := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
      refine Fin.addCases (fun c' => ?_) (fun c' => ?_) c'
    · intro h
      simp only [Fin.addCases_left] at h
      obtain ⟨h1, h2⟩ := F.plaque_injective c c' q q' hq hq' h
      exact ⟨by rw [h1], h2⟩
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ F.plaque_mem_support c hq)
        (fun h' => disjoint_left.1 hdisj h' (G.plaque_mem_support c' hq'))
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ G.plaque_mem_support c hq)
        (fun h' => disjoint_right.1 hdisj h' (F.plaque_mem_support c' hq'))
    · intro h
      simp only [Fin.addCases_right] at h
      obtain ⟨h1, h2⟩ := G.plaque_injective c c' q q' hq hq' h
      exact ⟨by rw [h1], h2⟩
  strand_plaque r c s q hs hq := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r <;>
      refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · intro h
      simp only [Fin.addCases_left] at h
      obtain ⟨e, top, hmem, h1, h2⟩ := F.strand_plaque r c s q hs hq h
      refine ⟨e, top, ?_, h1, h2⟩
      rw [sum_legs_castAdd]
      exact List.mem_map.2 ⟨(r, e), hmem, rfl⟩
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ F.strand_mem_support r hs)
        (fun h' => disjoint_left.1 hdisj h' (G.plaque_mem_support c hq))
    · intro h
      simp only [Fin.addCases_left, Fin.addCases_right] at h
      exact absurd (h ▸ G.strand_mem_support r hs)
        (fun h' => disjoint_right.1 hdisj h' (F.plaque_mem_support c hq))
    · intro h
      simp only [Fin.addCases_right] at h
      obtain ⟨e, top, hmem, h1, h2⟩ := G.strand_plaque r c s q hs hq h
      refine ⟨e, top, ?_, h1, h2⟩
      rw [sum_legs_natAdd]
      exact List.mem_map.2 ⟨(r, e), hmem, rfl⟩
  legs_attached c top := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · obtain ⟨xs, h1, h2, h3⟩ := F.legs_attached c top
      refine ⟨xs, h1, h2, ?_⟩
      rw [sum_legs_castAdd, List.forall₂_map_left_iff]
      simpa using h3
    · obtain ⟨xs, h1, h2, h3⟩ := G.legs_attached c top
      refine ⟨xs, h1, h2, ?_⟩
      rw [sum_legs_natAdd, List.forall₂_map_left_iff]
      simpa using h3
  strand_mem_openCube r s hs := by
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · intro h
      simp only [Fin.addCases_left]
      exact F.strand_mem_openCube r s hs fun e he =>
        h e ((sum_isFree_castAdd _ _ (r, e)).2 he)
    · intro h
      simp only [Fin.addCases_right]
      exact G.strand_mem_openCube r s hs fun e he =>
        h e ((sum_isFree_natAdd _ _ (r, e)).2 he)
  plaque_mem_openCube c q hq := by
    refine Fin.addCases (fun c => ?_) (fun c => ?_) c
    · simpa using F.plaque_mem_openCube c q hq
    · simpa using G.plaque_mem_openCube c q hq
  free_end b := by
    obtain ⟨r, e⟩ := b
    refine Fin.addCases (fun r => ?_) (fun r => ?_) r
    · intro hb
      obtain ⟨top, a, ha, h1, h2, h3⟩ := F.free_end (r, e) ((sum_isFree_castAdd _ _ (r, e)).1 hb)
      refine ⟨top, a, ?_, ?_, ?_, ?_⟩
      · cases top
        · simpa [hX] using Or.inl ha
        · simpa [hY] using Or.inl ha
      · simpa [Colouring.sum] using h1
      · rw [h2]
        exact (sum_upward_castAdd _ _ (r, e) top).symm
      · simpa using h3
    · intro hb
      obtain ⟨top, a, ha, h1, h2, h3⟩ := G.free_end (r, e) ((sum_isFree_natAdd _ _ (r, e)).1 hb)
      refine ⟨top, a, ?_, ?_, ?_, ?_⟩
      · cases top
        · simpa [hX] using Or.inr ha
        · simpa [hY] using Or.inr ha
      · simpa [Colouring.sum] using h1
      · rw [h2]
        exact (sum_upward_natAdd _ _ (r, e) top).symm
      · simpa using h3

/-- The figure of the union of two diagrams is the union of their figures. -/
theorem figure_union (F : Diagram A B) (G : Diagram A' B') (hdisj : Disjoint F.support G.support)
    (hX : X.pts = A.pts ∪ A'.pts) (hY : Y.pts = B.pts ∪ B'.pts) :
    (F.union G hdisj hX hY).figure = F.figure ⊔ G.figure := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, strandFigure, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      revert r
      refine fun r => Fin.addCases (fun r => ?_) (fun r => ?_) r
      · exact Or.inl ⟨r, s, hs, a, ha, b, hb, c, by simp [union, Colouring.sum]⟩
      · exact Or.inr ⟨r, s, hs, a, ha, b, hb, c, by simp [union, Colouring.sum]⟩
    · rintro (⟨r, s, hs, a, ha, b, hb, c, rfl⟩ | ⟨r, s, hs, a, ha, b, hb, c, rfl⟩)
      · exact ⟨Fin.castAdd _ r, s, hs, a, ha, b, hb, c, by simp [union, Colouring.sum]⟩
      · exact ⟨Fin.natAdd _ r, s, hs, a, ha, b, hb, c, by simp [union, Colouring.sum]⟩
  · ext w
    simp only [figure, couponFigure, Prod.snd_sup, sup_eq_union, mem_union, mem_range]
    have hl : ∀ c : Fin F.graph.coupons,
        (unitSquare.domRestrict ((F.union G hdisj hX hY).plaque (Fin.castAdd _ c)),
          Arrow.mk ((F.union G hdisj hX hY).colouring.coupon (Fin.castAdd _ c))) =
        (unitSquare.domRestrict (F.plaque c), Arrow.mk (F.colouring.coupon c)) := fun c =>
      Prod.ext (by simp [union]) (Colouring.sum_coupon_castAdd F.colouring G.colouring c)
    have hr : ∀ c : Fin G.graph.coupons,
        (unitSquare.domRestrict ((F.union G hdisj hX hY).plaque (Fin.natAdd _ c)),
          Arrow.mk ((F.union G hdisj hX hY).colouring.coupon (Fin.natAdd _ c))) =
        (unitSquare.domRestrict (G.plaque c), Arrow.mk (G.colouring.coupon c)) := fun c =>
      Prod.ext (by simp [union]) (Colouring.sum_coupon_natAdd F.colouring G.colouring c)
    constructor
    · rintro ⟨c, rfl⟩
      revert c
      refine fun c => Fin.addCases (fun c => ?_) (fun c => ?_) c
      · exact Or.inl ⟨c, (hl c).symm⟩
      · exact Or.inr ⟨c, (hr c).symm⟩
    · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
      · exact ⟨Fin.castAdd _ c, hl c⟩
      · exact ⟨Fin.natAdd _ c, hr c⟩

end Diagram


namespace Block

/-- The linear part of the map of space that moves every horizontal plane by one block:
horizontal vectors are moved by the linear part of the block and heights are kept. -/
def linTube (m : Block) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ where
  toFun d := ((m.lin (d.1, d.2.1)).1, (m.lin (d.1, d.2.1)).2, d.2.2)
  map_add' x y := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [lin_fst, Prod.fst_add, Prod.snd_add]; ring
    · simp only [lin_snd, Prod.fst_add, Prod.snd_add]; ring
    · simp
  map_smul' c x := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [lin_fst, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · simp only [lin_snd, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
    · simp

/-- The linear part of the map of space given by one block, on a vector. -/
theorem linTube_apply (m : Block) (d : ℝ × ℝ × ℝ) :
    m.linTube d = ((m.lin (d.1, d.2.1)).1, (m.lin (d.1, d.2.1)).2, d.2.2) :=
  rfl

/-- The map of space given by one block is affine, with linear part `linTube`. -/
theorem tube_const_eq (m : Block) (p : ℝ × ℝ × ℝ) :
    tube (fun _ => m) p = tube (fun _ => m) 0 + m.linTube p := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [tube, app_fst, linTube_apply, lin_fst, Prod.fst_add, Prod.fst_zero, Prod.snd_zero]
    ring
  · simp only [tube, app_snd, linTube_apply, lin_snd, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
      Prod.snd_zero]
    ring
  · simp [tube, linTube_apply]

/-- The derivative of the map of space given by one block is its linear part. -/
theorem hasFDerivAt_tube_const (m : Block) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (tube fun _ => m) (LinearMap.toContinuousLinearMap m.linTube) p := by
  have h : (tube fun _ => m) = fun p => tube (fun _ => m) 0 +
      LinearMap.toContinuousLinearMap m.linTube p := by
    funext p
    exact tube_const_eq m p
  rw [h]
  exact (LinearMap.toContinuousLinearMap m.linTube).hasFDerivAt.const_add _

/-- The map of space given by one block is smooth. -/
theorem contDiff_tube_const (m : Block) : ContDiff ℝ ∞ (tube fun _ => m) := by
  have h : (tube fun _ => m) = fun p => tube (fun _ => m) 0 +
      LinearMap.toContinuousLinearMap m.linTube p := by
    funext p
    exact tube_const_eq m p
  rw [h]
  exact contDiff_const.add (LinearMap.toContinuousLinearMap m.linTube).contDiff

/-- The linear part of the map of space given by one block is smooth. -/
theorem contDiff_linTube (m : Block) : ContDiff ℝ ∞ m.linTube :=
  (LinearMap.toContinuousLinearMap m.linTube).contDiff

/-- The derivative of the map of space given by one block, on a vector. -/
theorem fderiv_tube_const (m : Block) (p d : ℝ × ℝ × ℝ) :
    fderiv ℝ (tube fun _ => m) p d = m.linTube d := by
  rw [(hasFDerivAt_tube_const m p).fderiv]
  rfl

/-- The derivative of a map followed by the map of space given by one block. -/
theorem fderiv_tube_const_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (m : Block)
    {f : E → ℝ × ℝ × ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (d : E) :
    fderiv ℝ (fun y => tube (fun _ => m) (f y)) x d = m.linTube (fderiv ℝ f x d) := by
  have h := (hasFDerivAt_tube_const m (f x)).comp x hf.hasFDerivAt
  show fderiv ℝ ((tube fun _ => m) ∘ f) x d = _
  rw [h.fderiv]
  rfl

/-- The velocity of a curve followed by the map of space given by one block. -/
theorem deriv_tube_const_comp (m : Block) {γ : ℝ → ℝ × ℝ × ℝ} {s : ℝ}
    (hγ : DifferentiableAt ℝ γ s) :
    deriv (fun s => tube (fun _ => m) (γ s)) s = m.linTube (deriv γ s) := by
  have h := (hasFDerivAt_tube_const m (γ s)).comp_hasDerivAt s hγ.hasDerivAt
  show deriv ((tube fun _ => m) ∘ γ) s = _
  rw [h.deriv]
  rfl

/-- The map of space given by one block with nonzero determinant is injective. -/
theorem tube_const_injective {m : Block} (h : m.det ≠ 0) :
    Function.Injective (tube fun _ => m) := by
  intro p q hpq
  have h1 : m.app (p.1, p.2.1) = m.app (q.1, q.2.1) :=
    Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) hpq)
      (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hpq)
  have h2 := app_injective h h1
  have h3 : (tube (fun _ => m) p).2.2 = (tube (fun _ => m) q).2.2 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hpq
  exact Prod.ext (congrArg (fun z : ℝ × ℝ => z.1) h2)
    (Prod.ext (congrArg (fun z : ℝ × ℝ => z.2) h2) h3)

/-- The linear part of the map of space given by one block with nonzero determinant is
injective. -/
theorem linTube_injective {m : Block} (h : m.det ≠ 0) : Function.Injective m.linTube := by
  intro p q hpq
  have h1 : m.lin (p.1, p.2.1) = m.lin (q.1, q.2.1) :=
    Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) hpq)
      (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hpq)
  have h2 : ((p.1, p.2.1) : ℝ × ℝ) = (q.1, q.2.1) := by
    rw [← lin_inv_lin h (p.1, p.2.1), ← lin_inv_lin h (q.1, q.2.1), h1]
  have h3 : (m.linTube p).2.2 = (m.linTube q).2.2 :=
    congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) hpq
  exact Prod.ext (congrArg (fun z : ℝ × ℝ => z.1) h2)
    (Prod.ext (congrArg (fun z : ℝ × ℝ => z.2) h2) h3)

/-- The map of space given by one block multiplies the determinant of three vectors by the
determinant of the block. -/
theorem det3_linTube (m : Block) (a b c : ℝ × ℝ × ℝ) :
    det3 (m.linTube a) (m.linTube b) (m.linTube c) = m.det * det3 a b c := by
  simp only [det3, linTube_apply, lin_fst, lin_snd, det]
  ring

/-- The map of space given by a block that carries the open square into itself carries the
open cube into itself. -/
theorem tube_const_mem_openCube {m : Block} (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) : tube (fun _ => m) p ∈ openCube :=
  ⟨hm _ hp.1, hp.2⟩

end Block

/-- A curve attached to a base of a square stays attached when both are moved by the map of
space given by one block that preserves orientation. -/
theorem IsLegAt.tube_const {γ ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x : ℝ}
    {m : Block} (hdet : 0 < m.det) (hγ : Differentiable ℝ γ) (hκ : Differentiable ℝ κ)
    (h : IsLegAt γ ν κ e top x) :
    IsLegAt (fun s => Block.tube (fun _ => m) (γ s)) (fun s => m.linTube (ν s))
      (fun q => Block.tube (fun _ => m) (κ q)) e top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  refine ⟨by simp only [h1], ⟨a, b, hb, ?_⟩, ?_⟩
  · rw [Block.deriv_tube_const_comp m (hγ _), Block.fderiv_tube_const_comp m (hκ _),
      Block.fderiv_tube_const_comp m (hκ _), ← map_smul, h2, map_add, map_smul, map_smul]
  · rw [Block.fderiv_tube_const_comp m (hκ _), Block.fderiv_tube_const_comp m (hκ _),
      Block.det3_linTube]
    exact mul_pos hdet h3

/-- A curve that ends vertically at a point of a face of the cube still does so when it is
moved by the map of space given by one block, at the moved point with the moved framing. -/
theorem IsVerticalEnd.tube_const {γ ν : ℝ → ℝ × ℝ × ℝ} {e top : Bool} {p v : ℝ × ℝ} (m : Block)
    (h : IsVerticalEnd γ ν e top p v) :
    IsVerticalEnd (fun s => Block.tube (fun _ => m) (γ s)) (fun s => m.linTube (ν s)) e top
      (m.app p) (m.lin v) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp only [h1]; rfl, by simp only [h2]; rfl, ?_⟩
  filter_upwards [h3] with s hs
  refine ⟨?_, ?_, ?_⟩
  · show ((m.app ((γ s).1, (γ s).2.1)).1 : ℝ) = _
    rw [hs.1, hs.2.1]
  · show ((m.app ((γ s).1, (γ s).2.1)).2 : ℝ) = _
    rw [hs.1, hs.2.1]
  · simp only [hs.2.2]


/-- A boundary moved by a block that preserves orientation and carries the open square into
itself: positions are moved by the block and framing vectors by its linear part. -/
def Boundary.moveBy (A : Boundary C) (m : Block) (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) : Boundary C where
  pts := (fun a => (m.app a.1, m.lin a.2.1, a.2.2)) '' A.pts
  finite := A.finite.image _
  mem_openSquare := by
    rintro _ ⟨a, ha, rfl⟩
    exact hm _ (A.mem_openSquare a ha)
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩ h0
    refine A.framing_ne_zero a ha ?_
    have h1 : m.inv.lin (m.lin a.2.1) = m.inv.lin 0 := congrArg m.inv.lin h0
    rw [Block.lin_inv_lin hdet.ne'] at h1
    rw [h1]
    simp [Block.lin]
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    have h1 : a.1 = b.1 := Block.app_injective hdet.ne' h
    rw [A.position_injective a ha b hb h1]

namespace Diagram

variable {A B : Boundary C}

/-- A diagram moved by the map of space given by one block that preserves orientation and
carries the open square into itself. -/
def moveBy (F : Diagram A B) (m : Block) (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) :
    Diagram (A.moveBy m hdet hm) (B.moveBy m hdet hm) where
  graph := F.graph
  colouring := F.colouring
  strand r s := Block.tube (fun _ => m) (F.strand r s)
  framing r s := m.linTube (F.framing r s)
  plaque c q := Block.tube (fun _ => m) (F.plaque c q)
  boundary_covered top a ha := by
    have ha' : ∃ a₀ ∈ (if top then B else A).pts, a = (m.app a₀.1, m.lin a₀.2.1, a₀.2.2) := by
      cases top
      · obtain ⟨a₀, h₀, rfl⟩ := ha
        exact ⟨a₀, h₀, rfl⟩
      · obtain ⟨a₀, h₀, rfl⟩ := ha
        exact ⟨a₀, h₀, rfl⟩
    obtain ⟨a₀, h₀, rfl⟩ := ha'
    obtain ⟨b, hb, hb'⟩ := F.boundary_covered top a₀ h₀
    exact ⟨b, hb, by rw [hb']; rfl⟩
  plaque_upward c q hq := by
    rw [Block.fderiv_tube_const_comp m
      (((F.plaque_contDiff c).differentiable (by simp)).differentiableAt)]
    exact F.plaque_upward c q hq
  strand_contDiff r := (Block.contDiff_tube_const m).comp (F.strand_contDiff r)
  framing_contDiff r := (Block.contDiff_linTube m).comp (F.framing_contDiff r)
  plaque_contDiff c := (Block.contDiff_tube_const m).comp (F.plaque_contDiff c)
  framing_independent r s hs := by
    rw [Block.deriv_tube_const_comp m
      (((F.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    have h := LinearIndependent.pair_iff.1 (F.framing_independent r s hs)
    refine LinearIndependent.pair_iff.2 fun a b hab => h a b ?_
    apply Block.linTube_injective hdet.ne'
    rw [map_add, map_smul, map_smul, map_zero]
    exact hab
  plaque_immersion c q hq := by
    intro x y hxy
    rw [Block.fderiv_tube_const_comp m
      (((F.plaque_contDiff c).differentiable (by simp)).differentiableAt),
      Block.fderiv_tube_const_comp m
      (((F.plaque_contDiff c).differentiable (by simp)).differentiableAt)] at hxy
    exact F.plaque_immersion c q hq (Block.linTube_injective hdet.ne' hxy)
  annular_periodic r hr :=
    ⟨fun s => by simp only [(F.annular_periodic r hr).1 s],
      fun s => by simp only [(F.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' h :=
    F.strand_injective r r' s s' hs hs' (Block.tube_const_injective hdet.ne' h)
  plaque_injective c c' q q' hq hq' h :=
    F.plaque_injective c c' q q' hq hq' (Block.tube_const_injective hdet.ne' h)
  strand_plaque r c s q hs hq h :=
    F.strand_plaque r c s q hs hq (Block.tube_const_injective hdet.ne' h)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := F.legs_attached c top
    exact ⟨xs, h1, h2, h3.imp fun b x hb => hb.tube_const hdet
      ((F.strand_contDiff b.1).differentiable (by simp))
      ((F.plaque_contDiff c).differentiable (by simp))⟩
  strand_mem_openCube r s hs h :=
    Block.tube_const_mem_openCube hm (F.strand_mem_openCube r s hs h)
  plaque_mem_openCube c q hq := Block.tube_const_mem_openCube hm (F.plaque_mem_openCube c q hq)
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3⟩ := F.free_end b hb
    refine ⟨top, (m.app a.1, m.lin a.2.1, a.2.2), ?_, h1, h2, h3.tube_const m⟩
    cases top
    · exact mem_image_of_mem _ ha
    · exact mem_image_of_mem _ ha

/-- The figure of a moved diagram is the image of the figure of the diagram. -/
theorem figure_moveBy (F : Diagram A B) (m : Block) (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) :
    (F.moveBy m hdet hm).figure = F.figure.map (Block.tube fun _ => m) := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, Figure.map, strandFigure, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [moveBy, Block.fderiv_tube_const, map_add, map_smul]
      rw [Block.deriv_tube_const_comp m
        (((F.strand_contDiff r).differentiable (by simp)).differentiableAt)]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [moveBy, Block.fderiv_tube_const, map_add, map_smul]
      rw [Block.deriv_tube_const_comp m
        (((F.strand_contDiff r).differentiable (by simp)).differentiableAt)]
  · show (F.moveBy m hdet hm).couponFigure = _
    simp only [figure, Figure.map, couponFigure]
    rw [← range_comp]
    rfl

end Diagram

namespace Diagram

variable {A B A' B' X Y : Boundary C}

/-- Every point of a diagram lies over the open square. -/
theorem fst_mem_openSquare_of_mem_support (D : Diagram A B) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.support) : (p.1, p.2.1) ∈ openSquare := by
  rcases hp with hp | hp
  · obtain ⟨r, hr⟩ := mem_iUnion.1 hp
    obtain ⟨s, hs, rfl⟩ := hr
    by_cases h : ∀ e, D.graph.IsFree (r, e) → s ≠ level e
    · exact (D.strand_mem_openCube r s hs h).1
    · push Not at h
      obtain ⟨e, he, rfl⟩ := h
      obtain ⟨top, a, ha, -, -, hv⟩ := D.free_end (r, e) he
      rw [hv.1]
      cases top
      · exact A.mem_openSquare a ha
      · exact B.mem_openSquare a ha
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := hc
    exact (D.plaque_mem_openCube c q hq).1

/-- Every point of a moved diagram is the image of a point of the diagram. -/
theorem exists_of_mem_support_moveBy (F : Diagram A B) (m : Block) (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ (F.moveBy m hdet hm).support) :
    ∃ p₀ ∈ F.support, p = Block.tube (fun _ => m) p₀ := by
  rcases hp with hp | hp
  · obtain ⟨r, hr⟩ := mem_iUnion.1 hp
    obtain ⟨s, hs, rfl⟩ := hr
    exact ⟨_, F.strand_mem_support r hs, rfl⟩
  · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
    obtain ⟨q, hq, rfl⟩ := hc
    exact ⟨_, F.plaque_mem_support c hq, rfl⟩

end Diagram

/-- Two diagrams moved by two blocks whose images of the open square are disjoint form one
diagram: its figure is the union of the images of the two figures, and its boundaries are the
unions of the moved boundaries. -/
theorem exists_diagram_juxtapose {A B A' B' X Y : Boundary C} (F : Diagram A B)
    (G : Diagram A' B') {m m' : Block} (hdet : 0 < m.det)
    (hm : ∀ p ∈ openSquare, m.app p ∈ openSquare) (hdet' : 0 < m'.det)
    (hm' : ∀ p ∈ openSquare, m'.app p ∈ openSquare)
    (hne : ∀ p ∈ openSquare, ∀ q ∈ openSquare, m.app p ≠ m'.app q)
    (hX : X.pts = (fun a => (m.app a.1, m.lin a.2.1, a.2.2)) '' A.pts ∪
      (fun a => (m'.app a.1, m'.lin a.2.1, a.2.2)) '' A'.pts)
    (hY : Y.pts = (fun a => (m.app a.1, m.lin a.2.1, a.2.2)) '' B.pts ∪
      (fun a => (m'.app a.1, m'.lin a.2.1, a.2.2)) '' B'.pts) :
    ∃ H : Diagram X Y, H.figure =
      F.figure.map (Block.tube fun _ => m) ⊔ G.figure.map (Block.tube fun _ => m') := by
  have hdisj : Disjoint (F.moveBy m hdet hm).support (G.moveBy m' hdet' hm').support := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨p₀, h₀, rfl⟩ := F.exists_of_mem_support_moveBy m hdet hm hp
    obtain ⟨q₀, h₀', hq⟩ := G.exists_of_mem_support_moveBy m' hdet' hm' hp'
    refine hne _ (F.fst_mem_openSquare_of_mem_support h₀) _
      (G.fst_mem_openSquare_of_mem_support h₀') ?_
    exact Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) hq)
      (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) hq)
  refine ⟨(F.moveBy m hdet hm).union (G.moveBy m' hdet' hm') hdisj hX hY, ?_⟩
  have e := Diagram.figure_union (F.moveBy m hdet hm) (G.moveBy m' hdet' hm') hdisj hX hY
  rw [Diagram.figure_moveBy, Diagram.figure_moveBy] at e
  exact e

end RibbonGraphB
