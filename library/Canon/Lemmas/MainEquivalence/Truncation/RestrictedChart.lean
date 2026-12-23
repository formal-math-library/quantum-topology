import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.MainEquivalence.ContractingChart

/-!
# Contracting charts of a part of a prestack

A contracting chart that lies in a part of the points is one of this part.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.ContractingChart.restrict`
-/

noncomputable section

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack.ContractingChart

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {V : ObjectProperty X.obj}
  {hV : ∀ {a b : X.obj}, (a ⟶ b) → V a → V b}

/-- A contracting chart in a part of the points. -/
def restrict (c : X.ContractingChart) (hc : V c.point) :
    (restrictPoints X V hV).ContractingChart where
  base := c.base
  commRing := c.commRing
  algebra := c.algebra
  smooth := c.smooth
  n := c.n
  weight := c.weight
  weight_pos := c.weight_pos
  point := ⟨c.point, hc⟩
  coordinates := c.coordinates
  hasInfinitesimalLifting _ _ p hp hp' f := by
    obtain ⟨g, hg⟩ := c.hasInfinitesimalLifting p.hom hp hp' f.hom
    exact ⟨V.homMk g, V.hom_ext hg⟩
  exists_scaling := by
    obtain ⟨y, e, f, g, h⟩ := c.exists_scaling
    exact ⟨⟨y, hV f hc⟩, e, V.homMk f, V.homMk g, h⟩

end DerivedGeometry.ClassicalPrestack.ContractingChart

end
