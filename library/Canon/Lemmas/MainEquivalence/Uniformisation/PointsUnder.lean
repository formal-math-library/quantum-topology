import Canon.Lemmas.MainEquivalence.Uniformisation.MovingCover

/-!
# Discs at the points under those of an affine scheme

Let an affine scheme map to an affine open of a curve with a coordinate.  Its points with values in
algebras give points of the curve, and so discs in it.  For the open itself these are the discs at a
moving point, for a point of it those at a fixed point.

## Main definitions

* `ClassicalLanglands.DiscFamily.restrict`: coverings for special data.
* `SatakeTheory.MainEquivalence.discsUnder`: the discs.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SatakeTheory.OpenWindow
open LanglandsStatement.PuncturedDiscData (testHom_comp)

namespace ClassicalLanglands

universe v v' w w'

variable {k : Type u} [Field k] {J : Type v} [Category.{w} J] {J' : Type v'} [Category.{w'} J']
  {Φ : J ⥤ CommAlgCat.{u} k} {X : Over (Spec (CommRingCat.of k))}

/-- The coverings for the data in the image of a functor. -/
def DiscFamily.restrict (C : DiscFamily Φ X) (F : J' ⥤ J) : DiscFamily (F ⋙ Φ) X where
  off := F.op ⋙ C.off
  disc := F.op ⋙ C.disc
  meet := F.op ⋙ C.meet
  offMap := F.op.whiskerLeft C.offMap
  discMap := F.op.whiskerLeft C.discMap
  toOff := F.op.whiskerLeft C.toOff
  toDisc := F.op.whiskerLeft C.toDisc
  isPullback A := C.isPullback (F.op.obj A)
  hasGlueCharts A := C.hasGlueCharts (F.op.obj A)

end ClassicalLanglands

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : CommAlgCat.{u} k}
  (ν : testScheme C ⟶ X)

/-- The point of the curve under a point of an affine scheme. -/
abbrev pointUnder (A : Under C) : testScheme A.right ⟶ X :=
  testHom A.hom ≫ ν

theorem pointUnder_eq {A B : Under C} (f : A ⟶ B) :
    pointUnder ν B = testHom f.right ≫ pointUnder ν A := by
  rw [pointUnder, pointUnder, ← Category.assoc, ← testHom_comp, Under.w]

variable {ν} {V : X.left.Opens} (hν : ⊤ ≤ ν.left ⁻¹ᵁ V)

/-- The points of the curve under those of an affine scheme. -/
def pointsUnder : Under C ⥤ MovingPoint V where
  obj A := ⟨A.right, pointUnder ν A, fun _ _ => hν trivial⟩
  map f := ⟨f.right, pointUnder_eq ν f⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) (I : Type u) [Fintype I] [Nonempty I]

/-- **The discs at the points under those of an affine scheme.** -/
def discsUnder : DiscFamily (Under.forget C) X :=
  (movingCover hV hs I).restrict (pointsUnder hν)

end SatakeTheory.MainEquivalence

end
