/-
Links of a marked surface that are pushed onto disjoint curves.
-/
import Canon.Skein.DiagramSkein.Statements.DrawnLink

/-!
# Links that are pushed onto disjoint curves

A link of a marked surface with a diagram without crossings can be moved until the push along the
boundary is injective on its bands.  It is then a copy of the curves in the surface, with its
framing parallel to the surface.

## Main definition

* `MixedLemmas.Skein.IsFlatlyDrawnBy o L C`: the link `L` is pushed onto the curves `C`.
-/

open scoped Manifold ContDiff
open _root_.Skein

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {B : Set F}

/-- The link `L` of the marked surface `(F, B)` is pushed along a flow, which moves the marked
points forward along the boundary, to the graph of a smooth function, and its centre lines are
pushed onto the curves `C`. -/
def IsFlatlyDrawnBy (o : Manifold.Orientation (𝓡∂ 2) F) (L : MarkedLink (𝓡∂ 2) B) (C : Set F) :
    Prop :=
  ∃ (φ : ℝ → F → F) (η : F → ℝ) (n m : ℕ) (c : Fin n → ℝ × ℝ → F × ℝ)
    (a : Fin m → ℝ × ℝ → F × ℝ), IsForwardFlow o B φ ∧ ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ η ∧
    IsMarkedLinkParam (𝓡∂ 2) B c a ∧ L.1 = bandSystemSet c a ∧
    (∀ j, (a j (0, 0)).1 ∈ B ∧ (a j (1, 0)).1 ∈ B) ∧
    (∀ x ∈ L.1, x.2 = η (push φ x)) ∧ C = push φ '' relCoreSet c a

end MixedLemmas.Skein
