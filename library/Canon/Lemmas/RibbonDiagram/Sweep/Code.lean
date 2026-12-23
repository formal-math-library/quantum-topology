import Canon.RibbonDiagram.LinkCode
import Canon.Lemmas.RibbonDiagram.Sweep.Basic

/-!
# The link diagram of a finished picture

The orientation of the link diagram of a finished picture.
-/

universe v u

namespace RibbonDiagramB

open LinkPicture SweepEvent

variable {C : Type u}

/-- The orientation of the link diagram of a finished picture. -/
def LinkState.orientation (s : LinkState C) (h₁ : ∀ d, s.edge (s.edge d) = d)
    (h₂ : ∀ d, s.edge d ≠ d)
    (hχ : Diagram.IsPlanarPairing s.edge)
    (h₃ : ∀ d, s.out (s.edge d) = !s.out d) :
    (s.diagram h₁ h₂ hχ).Orientation where
  out := s.out
  out_edge := h₃
  out_opp := s.out_opp
  loopDir := fun i => (s.circles.get i).2

/-- The link diagram of a finished picture, when it has one. -/
theorem LinkState.toCode_eq_some {s : LinkState C}
    {hs : s.ok = true → Diagram.IsPlanarPairing s.edge}
    {X : Σ D : Diagram.PD, D.Orientation × (D.Component → C)} (h : s.toCode hs = some X) :
    ∃ (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
      (hχ : Diagram.IsPlanarPairing s.edge) (h₃ : ∀ d, s.out (s.edge d) = !s.out d),
      X = ⟨s.diagram h₁ h₂ hχ, s.orientation h₁ h₂ hχ h₃, s.componentColour h₁ h₂ hχ⟩ := by
  unfold LinkState.toCode at h
  split at h
  · rename_i hh
    exact ⟨hh.2.1, hh.2.2.1, hs hh.1, hh.2.2.2, (Option.some.inj h).symm⟩
  · exact absurd h (by simp)

open CategoryTheory in
/-- The link diagram drawn by a closed diagram, when it has one, is the link diagram of its
finished picture. -/
theorem linkCode_eq_some {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C]
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {s : LinkState C} (hs : s = (draw L [] (0, [], fun x => x, [], true)).2)
    {X : Σ D : Diagram.PD, D.Orientation × (D.Component → C)} (h : linkCode L = some X) :
    ∃ (h₁ : ∀ d, s.edge (s.edge d) = d) (h₂ : ∀ d, s.edge d ≠ d)
      (hχ : Diagram.IsPlanarPairing s.edge) (h₃ : ∀ d, s.out (s.edge d) = !s.out d),
      X = ⟨s.diagram h₁ h₂ hχ, s.orientation h₁ h₂ hχ h₃, s.componentColour h₁ h₂ hχ⟩ := by
  subst hs
  exact LinkState.toCode_eq_some h

end RibbonDiagramB
