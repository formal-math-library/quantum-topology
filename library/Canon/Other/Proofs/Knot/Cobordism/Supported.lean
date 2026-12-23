import Canon.Other.Proofs.Knot.Cobordism.Basic
import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Column

/-!
# Cobordisms supported over a disc

A cobordism of links that is a product outside a round disc of the plane is a cobordism between
the tangle diagrams over that disc, with vertical boundary; isotopies of such cobordisms rest
outside the disc.

## Main definitions

* `Canon.LinkCobordism.IsSupportedOver`: a product outside the disc and near its rim;
* `Canon.LinkCobordism.IsIsotopicOver`: isotopy that rests outside the disc and near its rim.
-/

noncomputable section

open Set
open scoped ContDiff

namespace Canon.LinkCobordism

variable {L₀ L₁ : Link}

/-- A cobordism between the tangle diagrams over the disc of centre `c` and radius `r`: outside a
smaller concentric disc the cobordism is the product of the first link with the interval.


-/
def IsSupportedOver (T : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ r' ∈ Ioo 0 r, ∀ p : SpaceTime, shadowPoint p ∉ openRoundDisc c r' →
    (p ∈ T.carrier ↔ p.2 ∈ Icc (0 : ℝ) 1 ∧ p.1 ∈ L₀.image)

/-- Isotopy of cobordisms between the tangles over a disc: an isotopy relative to both ends which
also fixes every point over the outside of a smaller concentric disc.


-/
def IsIsotopicOver (T T' : LinkCobordism L₀ L₁) (c : ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ r' ∈ Ioo 0 r, ∃ F : ℝ → SpaceTime ≃ SpaceTime,
    ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => F q.1 q.2) ∧
    ContDiff ℝ ∞ (fun q : ℝ × SpaceTime => (F q.1).symm q.2) ∧
    F 0 = Equiv.refl _ ∧
    (∀ s x, F s (x, 0) = (x, 0) ∧ F s (x, 1) = (x, 1)) ∧
    (∀ s p, (F s p).2 ∈ Icc (0 : ℝ) 1 ↔ p.2 ∈ Icc (0 : ℝ) 1) ∧
    (∀ s p, shadowPoint p ∉ openRoundDisc c r' → F s p = p) ∧
    F 1 '' T.carrier = T'.carrier ∧
    ∀ p u v, T.IsPositiveFrame p u v →
      T'.IsPositiveFrame (F 1 p) (fderiv ℝ (F 1) p u) (fderiv ℝ (F 1) p v)

/-- Isotopy over a disc is isotopy relative to the boundary. -/
theorem IsIsotopicOver.isIsotopicRelBoundary {T T' : LinkCobordism L₀ L₁} {c : ℝ × ℝ} {r : ℝ}
    (h : T.IsIsotopicOver T' c r) : T.IsIsotopicRelBoundary T' :=
  let ⟨_, _, F, h₁, h₂, h₃, h₄, h₅, _, h₇, h₈⟩ := h
  ⟨F, h₁, h₂, h₃, h₄, h₅, h₇, h₈⟩

end Canon.LinkCobordism

end
