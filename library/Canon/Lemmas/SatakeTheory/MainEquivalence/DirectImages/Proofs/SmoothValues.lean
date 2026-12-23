import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.SatakeTheory.MainEquivalence.DirectImages.Proofs.EdgeHoms

/-!
# Values of functions on smooth charts at points

## Main definitions

* `SatakeTheory.MainEquivalence.ChartHom`: maps of a sheaf on an affine over a prestack.
* `SatakeTheory.MainEquivalence.smoothPoint`, `SatakeTheory.MainEquivalence.smoothAlgebra`: a smooth
  chart as a point of the prestack, and its algebra.
* `SatakeTheory.MainEquivalence.smoothValue`: the value of functions on a smooth chart at a point.
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet DerivedGeometry SatakeTheory.CoarseFunctor
  DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {S : Prestack k}

/-- Maps of degree `m` between the pullbacks of a sheaf to the affine under a point. -/
abbrev ChartHom (M : StableHomotopy (isStableCategory_qcoh S)) (m : ℤ) (z : S.points _⦋0⦌) :=
  (hoPull (pointSlice.toBase S z)).obj M ⟶ (hoPull (pointSlice.toBase S z)).obj (M⟦m⟧)

/-- A smooth chart as a point of the prestack. -/
abbrev smoothPoint (y : (smoothPoints S : SSet.{u + 1}) _⦋0⦌) : S.points _⦋0⦌ :=
  ((smoothPoints S).ι ≫ dgPoints.point S).app _ y

/-- The dg algebra of a smooth chart. -/
abbrev smoothAlgebra (y : (smoothPoints S : SSet.{u + 1}) _⦋0⦌) : CommDGAlgCat.{u} k :=
  (algebraOf ((smoothPoints.algebra S).app _ y)).1

/-- The value at a point over an ordinary algebra of the functions on a smooth chart. -/
def smoothValue (y : (smoothPoints S : SSet.{u + 1}) _⦋0⦌) {s : DiscretePoint S.proj}
    (ε : Edge (smoothPoint y) s.pt) : (smoothAlgebra y).zeroHomology →ₐ[k] s.R :=
  s.ringIso.hom.hom.comp
    ((pointMap (animatedAlgebras.piZero k) S.proj ε).hom.comp (dgPoints.piZeroEquiv y.1).toAlgHom)

end SatakeTheory.MainEquivalence
