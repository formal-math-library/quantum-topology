import Canon.Other.Proofs.Lemmas.Knot.Flyping.FlipNodes
import Canon.Other.Proofs.Lemmas.Knot.Flyping.PushedState
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Pi

/-!
# Colours of a pushed state

A colouring of the chains of chords off the curve of a leaf, in faces of either colour, that is
constant on the curves of the pushed state and vanishes on the link. Where a join or a cancelled
pair is passed, the two colours at a point differ by the switch. These functions measure what
components a flip can cut off.

## Main definitions

* `Canon.Flyping.Leaf.colours`, `Canon.Flyping.Leaf.switch`
* `Canon.Flyping.Leaf.FaceCircle`, `Canon.Flyping.Leaf.HoleCircle`: chains without origins.
* `Canon.Flyping.Leaf.TopTie`, `Canon.Flyping.Leaf.topImage`
-/

namespace Canon.Flyping.Leaf

open Relation

variable {C : Type} {F : Frame C} {S : State F} (L : Leaf S)

/-- Two items of white faces follow each other on a chain of chords and joins. -/
def FaceChain (p q : S.FaceItem) : Prop := S.faceMate p = q ∨ L.partner p = q

/-- Two items of black faces follow each other on a chain of chords, joins and cancelled
pairs. -/
def HoleChain (p q : S.HoleItem) : Prop := S.holeMate p = q ∨ L.holePartner p = q

/-- The chains in white faces off the curve from which nothing comes. -/
abbrev FaceCircle : Type :=
  {c : Quotient (EqvGen.setoid L.FaceChain) //
    ∀ p, ⟦p⟧ = c → ¬ L.Curve (.inl p) ∧ ∀ x, L.origin x ≠ p}

/-- The chains in black faces off the curve from which nothing comes. -/
abbrev HoleCircle : Type :=
  {c : Quotient (EqvGen.setoid L.HoleChain) //
    ∀ q, ⟦q⟧ = c → ¬ L.Curve (S.holeTop q) ∧ ∀ x, L.holeOrigin x ≠ q}

/-- Colours of the chains: zero on the curve and where they reach the link, constant along chains
and equal at the points where new arcs pass. -/
def colours : Submodule (ZMod 2) ((S.FaceItem → ZMod 2) × (S.HoleItem → ZMod 2)) where
  carrier := {g |
    (∀ p, g.1 (S.faceMate p) = g.1 p ∧ g.1 (L.partner p) = g.1 p) ∧
    (∀ q, g.2 (S.holeMate q) = g.2 q ∧ g.2 (L.holePartner q) = g.2 q) ∧
    (∀ p, L.Curve (.inl p) → g.1 p = 0) ∧ (∀ q, L.Curve (S.holeTop q) → g.2 q = 0) ∧
    (∀ x, g.1 (L.origin (.inl x)) = 0) ∧ (∀ l, g.2 (L.holeOrigin (.inl l)) = 0) ∧
    (∀ v, g.1 (L.origin (.inr v)) = g.2 (L.holeOrigin (.inr v))) ∧
    ∀ v, g.1 (L.origin (.inr (L.pushedMarks.eventFlip v))) = g.1 (L.origin (.inr v))}
  zero_mem' := by simp
  add_mem' := fun {g g'} h h' => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
    obtain ⟨h₁', h₂', h₃', h₄', h₅', h₆', h₇', h₈'⟩ := h'
    exact ⟨fun p => by simp [h₁, h₁'], fun q => by simp [h₂, h₂'],
      fun p hp => by simp [h₃ p hp, h₃' p hp], fun q hq => by simp [h₄ q hq, h₄' q hq],
      fun x => by simp [h₅, h₅'], fun l => by simp [h₆, h₆'], fun v => by simp [h₇, h₇'],
      fun v => by simp [h₈, h₈']⟩
  smul_mem' := fun t g h => by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
    exact ⟨fun p => by simp [h₁], fun q => by simp [h₂], fun p hp => by simp [h₃ p hp],
      fun q hq => by simp [h₄ q hq], fun x => by simp [h₅], fun l => by simp [h₆],
      fun v => by simp [h₇], fun v => by simp [h₈]⟩

/-- The two colours at a point of a black face differ by the switch there. -/
def switch : L.colours →ₗ[ZMod 2] (S.HoleItem → ZMod 2) where
  toFun g q := g.1.2 q + Sum.elim (fun _ => 0) (fun v => g.1.1 (.inr v)) q
  map_add' g g' := funext fun q => by
    rcases q with l | v <;> simp
    abel
  map_smul' t g := funext fun q => by
    rcases q with l | v <;> simp [mul_add]

/-- The arcs of the upper sphere off the curve, with an arc between the points of each join and
of each cancelled pair. -/
def TopTie (a b : {a : S.TopPoint // ¬ L.Curve a}) : Prop :=
  S.TopStep (.inl a.1) (.inl b.1) ∨
    ∃ q, a.1 = S.holeTop q ∧ b.1 = S.holeTop (L.holePartner q)

/-- The point of the upper sphere from which a point of the pushed state comes. -/
noncomputable def topImage : L.pushedMarks.TopPoint → {a : S.TopPoint // ¬ L.Curve a}
  | .inl p => ⟨.inl (L.origin p), (L.origin_spec p).1⟩
  | .inr l => ⟨S.holeTop (L.holeOrigin (.inl l)), (L.slotOrigin_spec _).1⟩

variable {L}

/-- The curve of a leaf is the node of its region's boundary. -/
theorem curve_iff_node [Fintype C] (hF : F.IsSpherical) (hS : S.IsNonCrossing)
    {T : S.TopRegion} {γ : S.TopNode} (hL : ∀ g, L.Region g ↔ S.regionAt g = T)
    (hγ : S.IsBoundary T γ) (a : S.TopPoint) : L.Curve a ↔ (⟦a⟧ : S.TopNode) = γ := by
  have key : ∀ x : S.SideItem, ¬ (S.regionAt (S.before x) = T ∧ S.regionAt (S.after x) = T) :=
    fun x h => S.regionAt_before_ne_after hF hS x (h.1.trans h.2.symm)
  rcases a with p | l
  · show _ ↔ S.node (.inl p) = γ
    rw [hγ, L.face_iff, hL, hL]
    have := key (.inl p)
    simp only [Marks.before, Marks.after, Sum.elim_inl] at this ⊢
    tauto
  · show L.Curve (S.holeTop (.inl l)) ↔ S.node (.inr (.inl l)) = γ
    rw [hγ, L.hole_iff, hL, hL]
    have := key (.inr (.inl l))
    simp only [Marks.before, Marks.after, Sum.elim_inr] at this ⊢
    tauto

end Canon.Flyping.Leaf
