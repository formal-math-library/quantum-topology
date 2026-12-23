/-
Families of surfaces whose collars are constant and have room between them.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Ends
import Canon.Lemmas.StatementNotions.OpenModuli.Pullback

/-!
# Thick families of surfaces

A family of surfaces with open boundaries is thick if its collars do not depend on the parameter and
are parts of wider ends that are disjoint from each other.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.IsThick`
-/

open ChainFactorization Manifold

universe u

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ} {X : SurfaceFamily α β n}

/-- The collars are constant and parts of wider ends that are disjoint from each other. -/
def IsThick (X : SurfaceFamily α β n) : Prop :=
  ∃ (R : ℝ) (o : Manifold.Orientation (𝓡∂ 2) X.carrier)
    (e : Fin α.numOpen ⊕ Fin β.numOpen → EuclideanHalfSpace 2 → X.carrier), 8 < R ∧ IsEnds R o e ∧
      ∀ b k z, 1 < ‖z.1‖ → ‖z.1‖ < 8 → X.ends b k z = e k z

theorem IsThick.comap (h : X.IsThick) (θ : Fin (m + 1) → Fin (n + 1)) : (X.comap θ).IsThick := by
  obtain ⟨R, o, e, hR, he, h⟩ := h
  exact ⟨R, o, e, hR, he, fun b => h _⟩

end StatementNotions.OpenModuli.SurfaceFamily
