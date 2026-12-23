/-
Pullback of orientations of families of surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.PairOrientation
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.Singular
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TotalSpace

/-!
# Pullback of orientations of families of surfaces

A map of vertices of simplices pulls families of surfaces back, and their orientations with them.

## Main definitions

* `StatementNotions.OpenModuli.SurfaceFamily.DetOrientation.comap`
-/

open ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {m n : ℕ}

/-- The orientation of the pullback of a family of surfaces. -/
def DetOrientation.comap (θ : Fin (m + 1) → Fin (n + 1)) {X : SurfaceFamily α β n}
    (o : X.DetOrientation) : (X.comap θ).DetOrientation :=
  o.pull (X.comapMap θ) (X.mapsTo_comapMap θ) (bijective_map_of_isQuis (X.isQuis_comapMap θ))

end StatementNotions.OpenModuli.SurfaceFamily
