import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.PowerCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.ConstantTuples

/-!
# A framed bundle near a point of a curve

A point `x` of a curve is a tuple with one entry and, by the diagonals, a tuple with any number of
equal entries.  A bundle near `x` with a frame at `x` is a bundle near this tuple whose value at the
entry is the trivial torsor.

## Main definitions

* `SatakeTheory.CoarseFunctor.curvePoint`: the point of the curve.
* `SatakeTheory.CoarseFunctor.framedTuple`: the framed bundle near the tuple.
* `SatakeTheory.CoarseFunctor.framedPoint`: its frame.

## Main results

* `SatakeTheory.CoarseFunctor.diagonal_tupleEntry`: the entries of the diagonal.
* `SatakeTheory.CoarseFunctor.framedTuple_spreadProj`,
  `SatakeTheory.CoarseFunctor.framedTuple_entryValue`: the tuple and the value of the framed bundle.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack InfinityCat
  MonoidalCategory LanglandsStatement LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)
open LanglandsTheory.CrystalPoint (schemePrestack)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  (x : (Prestack.algebraPoints X).sections) {H : Type u} [CommRing H] [HopfAlgebra k H]
  {B : Prestack k} (η : classifyingPoints k H ⟶ B.obj)

/-- The trivial torsor, as a map to the classifying stack. -/
abbrev frame : pointSlice B (η.left.app _ (trivialTorsor k H)) ⟶ B :=
  pointSlice.toBase B _

/-- The point of the curve. -/
abbrev curvePoint : point k ⟶ (schemePrestack X).deRham :=
  FramedFamily.constantPoint (Labels.{u} 0) x ≫ tupleEntry (0 : Fin 1)

variable {x η}

/-- The entries of the diagonal are the point. -/
theorem diagonal_tupleEntry (b : ℕ) (a : Fin (b + 1)) :
    (FramedFamily.constantPoint (Labels.{u} 0) x ≫
      tuplesDiagonal X fun _ : Labels.{u} b => default) ≫ tupleEntry a = curvePoint x :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (tuplesDiagonal_tupleEntry _ a))

variable (u : point k ⟶ (framedBundles x η).obj (𝟙_ (FramedFamily x)))

/-- A framed bundle at the point, as a bundle near the tuple with one entry. -/
abbrev framedTuple : point k ⟶ spreadPrestack X B (Labels.{u} 0) :=
  u ≫ FramedFamily.constantSpread (Labels.{u} 0) _ _

/-- The frame. -/
abbrev framedPoint : point k ⟶ pointSlice B (η.left.app _ (trivialTorsor k H)) :=
  u ≫ liftedPoint _ (pointValue x B) _ _ _

/-- The framed bundle lies over the tuple. -/
theorem framedTuple_spreadProj :
    framedTuple u ≫ spreadProj X B _ = FramedFamily.constantPoint (Labels.{u} 0) x := by
  refine (Category.assoc _ _ _).trans ((congrArg (u ≫ ·)
    (FramedFamily.constantSpread_spreadProj (Labels.{u} 0) _ _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Prestack.toPoint_ext _ _)).trans
    (Category.id_comp _))

/-- The value of the framed bundle is the trivial torsor. -/
theorem framedTuple_entryValue :
    framedTuple u ≫ entryValue X B default = framedPoint u ≫ frame η :=
  (Category.assoc _ _ _).trans ((congrArg (u ≫ ·)
    (FramedFamily.constantSpread_entryValue _ _ _ _)).trans (Category.assoc _ _ _).symm)

end SatakeTheory.CoarseFunctor

end
