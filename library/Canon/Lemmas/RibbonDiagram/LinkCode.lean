import Canon.RibbonDiagram.LinkCode
import Canon.Lemmas.RibbonDiagram.LinkPicture

/-!
# The link diagram drawn by a closed diagram of a ribbon graph

Lemmas on the link diagram `RibbonDiagramB.linkCode` of a closed diagram, read off the picture
`RibbonDiagramB.draw`.

* The colour of a component of the drawn link diagram is the colour of the strand through each
  of its darts (`linkCode_colour_componentOf`).
* A closed diagram draws a link diagram exactly when it has no coupon
  (`noCoupon_of_linkCode_isSome`, `linkCode_isSome_of_noCoupon`).
-/

namespace RibbonDiagramB

namespace LinkPicture

open CategoryTheory

universe v u

section General

variable {C : Type u}

/-- Equal pictures have the same link diagram. -/
theorem toCode_congr {s s' : LinkState C} (h : s = s')
    (hχ : s.ok = true → Diagram.IsPlanarPairing s.edge)
    (hχ' : s'.ok = true → Diagram.IsPlanarPairing s'.edge) : s.toCode hχ = s'.toCode hχ' := by
  subst h
  rfl

/-- A state whose mark `ok` is false gives no link diagram. -/
theorem toCode_eq_none (s : LinkState C) (hχ : s.ok = true → Diagram.IsPlanarPairing s.edge)
    (h : s.ok = false) : s.toCode hχ = none := by
  unfold LinkState.toCode
  rw [dif_neg]
  simp [h]

/-- Under the invariant, two ends of crossings at which the same arc ends carry the same
colour. -/
theorem colour_eq_of_arcAt_eq {s : LinkState C} {Q : ℕ × C → Prop} (h : Inv s Q)
    (d e : Fin s.crossings.length × ZMod 4) (hde : s.arcAt d = s.arcAt e) :
    s.colour d = s.colour e :=
  h.2.2.2.1 _ _ (h.2.2.2.2 _ (List.get_mem _ d.1) _ (quad_mem_occs _ d.2))
    (h.2.2.2.2 _ (List.get_mem _ e.1) _ (quad_mem_occs _ e.2)) hde

/-- Under the invariant, the two ends of an arc carry the same colour. -/
theorem colour_edge {s : LinkState C} {Q : ℕ × C → Prop} (h : Inv s Q)
    (d : Fin s.crossings.length × ZMod 4) : s.colour (s.edge d) = s.colour d := by
  unfold LinkState.edge
  cases hf : (LinkState.darts s.crossings.length).find?
      fun e => decide (e ≠ d ∧ s.arcAt e = s.arcAt d) with
  | none => rfl
  | some e =>
    have he := List.find?_some hf
    exact colour_eq_of_arcAt_eq h e d (of_decide_eq_true he).2

/-- Opposite ends of a crossing carry the same colour. -/
theorem colour_opp (s : LinkState C) (d : Fin s.crossings.length × ZMod 4) :
    s.colour (d.1, d.2 + 2) = s.colour d := by
  have key : ∀ (x y : C) (i : ZMod 4), quad (x, y, x, y) (i + 2) = quad (x, y, x, y) i := by
    intro x y i
    have hi : ∀ i : ZMod 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases hi i with rfl | rfl | rfl | rfl <;> rfl
  exact key _ _ _

/-- Under the invariant, all the darts of a component of the link diagram of a finished
picture carry the same colour. -/
theorem colour_eq_of_component {s : LinkState C} {Q : ℕ × C → Prop} (h : Inv s Q)
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (d e : Fin s.crossings.length × ZMod 4)
    (hde : (s.diagram h₁ h₂ hχ).componentSetoid.r d e) : s.colour d = s.colour e := by
  induction hde with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact (colour_edge h x).symm
    · exact (colour_opp s x).symm
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Under the invariant, the colour of a component, which is read at the first of its darts,
is the colour of the strand through each of its darts. -/
theorem componentColour_componentOf {s : LinkState C} {Q : ℕ × C → Prop} (h : Inv s Q)
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (d : Fin s.crossings.length × ZMod 4) :
    s.componentColour h₁ h₂ hχ ((s.diagram h₁ h₂ hχ).componentOf d) = s.colour d := by
  have hf := (Option.some_get (s.exists_dart h₁ h₂ hχ
    (Quotient.mk (s.diagram h₁ h₂ hχ).componentSetoid d))).symm
  have hp := List.find?_some hf
  exact colour_eq_of_component h h₁ h₂ hχ _ _ (Quotient.exact (of_decide_eq_true hp))

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colour of a component of the link diagram drawn by a closed diagram does not depend on
the dart at which it is read: it is the colour of the strand through every dart of the
component. -/
theorem componentColour_draw
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hok : (draw L [] (0, [], fun x => x, [], true)).2.ok = true)
    (h₁ : ∀ d, (draw L [] (0, [], fun x => x, [], true)).2.edge
      ((draw L [] (0, [], fun x => x, [], true)).2.edge d) = d)
    (h₂ : ∀ d, (draw L [] (0, [], fun x => x, [], true)).2.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing (draw L [] (0, [], fun x => x, [], true)).2.edge)
    (d : Fin (draw L [] (0, [], fun x => x, [], true)).2.crossings.length × ZMod 4) :
    (draw L [] (0, [], fun x => x, [], true)).2.componentColour h₁ h₂ hχ
        (((draw L [] (0, [], fun x => x, [], true)).2.diagram h₁ h₂ hχ).componentOf d) =
      (draw L [] (0, [], fun x => x, [], true)).2.colour d := by
  obtain ⟨Q, -, hI, -, -⟩ := draw_spec L [] (0, [], fun x => x, [], true) (fun _ => False) rfl
    ⟨fun x _ => rfl, fun x hx => absurd hx (Nat.not_lt_zero x), fun p hp => hp.elim,
      fun p q hp => hp.elim, fun k hk => absurd hk (List.not_mem_nil)⟩
    (fun a ha => absurd ha (List.not_mem_nil)) hok
  exact componentColour_componentOf hI h₁ h₂ hχ d

/-- The colour that `linkCode` gives to a component does not depend on the dart at which it is
read: when `linkCode L` is the link diagram of the finished picture `s` with the colours `c`,
the colour `c` of the component of a dart `d` is the colour of the strand through `d`, for
every dart `d` of the diagram. -/
theorem linkCode_colour_componentOf
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (s : LinkState C) (hs : s = (draw L [] (0, [], fun x => x, [], true)).2)
    (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (o : (s.diagram h₁ h₂ hχ).Orientation) (c : (s.diagram h₁ h₂ hχ).Component → C)
    (hL : linkCode L = some ⟨s.diagram h₁ h₂ hχ, o, c⟩) (d : Fin s.crossings.length × ZMod 4) :
    c ((s.diagram h₁ h₂ hχ).componentOf d) = s.colour d := by
  subst hs
  unfold linkCode LinkState.toCode at hL
  split at hL
  · rename_i h
    have hc : LinkState.componentColour _ h₁ h₂ hχ = c :=
      congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj hL)).2)
    rw [← hc]
    exact componentColour_draw L h.1 h₁ h₂ hχ d
  · exact absurd hL (by simp)

end General

/-! ### Closed diagrams without coupons draw link diagrams -/

section Total

variable {C : Type u}

/-- A finished picture without open strands in which every arc has two ends with opposite marks
gives a link diagram, as soon as its crossings and arcs satisfy Euler's formula. -/
theorem isSome_toCode {s : LinkState C} (h : Paired s 0) (hok : s.ok = true)
    (hχ : s.ok = true → Diagram.IsPlanarPairing s.edge) : (s.toCode hχ).isSome = true := by
  obtain ⟨h₁, h₂, h₃⟩ := edge_pairs h
  unfold LinkState.toCode
  rw [dif_pos ⟨hok, h₁, h₂, h₃⟩]
  rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A closed diagram that draws a link diagram has no coupon. -/
theorem noCoupon_of_linkCode_isSome
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (h : (linkCode L).isSome = true) : NoCoupon L := by
  by_contra hL
  have h0 : linkCode L = none := toCode_eq_none _ _ (draw_ok_of_coupon L hL _ _)
  rw [h0] at h
  exact absurd h (by simp)

/-- A closed diagram without coupons draws a link diagram: in its picture the arcs join the
ends of the crossings in pairs, compatibly with the directions. -/
theorem linkCode_isSome_of_noCoupon
    (L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit) (hL : NoCoupon L) :
    (linkCode L).isSome = true :=
  isSome_toCode (paired_draw_closed L hL).1 (paired_draw_closed L hL).2 _

end Total

end LinkPicture

end RibbonDiagramB
