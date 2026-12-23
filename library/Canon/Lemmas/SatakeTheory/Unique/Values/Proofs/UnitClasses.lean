import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.ChainUnits
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn

/-!
# Products of units with classes of the curve

A unit on the chains over the operation on one label is the structure sheaf at the trivial chains,
and there is one trivial chain over each point of the curve.  So a class of sheaves with connection
on the curve is known from the product of its pullback with the unit.

## Main definitions and results

* `SatakeTheory.LocalHecke.tuplePoint`: the point of a tuple with one label.
* `SatakeTheory.LocalHecke.injective_mul_of_isChainUnit`: classes of the curve are known from their
  products with a unit.
* `SatakeTheory.LocalHecke.injective_mul_stepClass`: the same for values whose crystals are units.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial DerivedGeometry ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory
open DerivedGeometry.Prestack hiding dmodPullback
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity colour)

noncomputable section

namespace SatakeTheory.LocalHecke

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The point of the curve of a tuple with one label. -/
def tuplePoint : colourTuples X (colour (identity (heckeColour.{u} 0))) ⟶
    (Scheme.schemePoints (CommRingCat.of k)).obj X where
  app _ := ↾fun x => x.1 (0 : Fin 1)
  naturality _ _ _ := rfl

/-- A tuple with one label is a point of the curve. -/
instance : IsIso (tuplePoint (k := k) (X := X)) := by
  have (A : CommAlgCat.{u} k) : IsIso ((tuplePoint (k := k) (X := X)).app A) := by
    refine (isIso_iff_bijective _).2 ⟨fun x y h => Subtype.ext (funext fun i => ?_), fun x => ?_⟩
    · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact h
    · exact ⟨⟨fun _ => x, fun i j h => absurd
        (Subsingleton.elim (α := Fin 1) i j ▸ Setoid.refl' _ i) h⟩, rfl⟩
  exact NatIso.isIso_of_isIso_app _

end Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)

/-- The trivial chain at a point lies over this point. -/
theorem trivialFibre_comp_stepPoint :
    (trivialFibre hL hH (identity (heckeColour.{u} 0))).comp (stepPoint hL) =
      ClassicalPrestack.ofFunctorMap (tuplePoint (k := k) (X := X)) :=
  ClassicalPrestack.ext_of_valueAt fun _ => rfl

/-- **Classes of the curve are known from their products with a unit** on chains. -/
theorem injective_mul_of_isChainUnit {M : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))}
    (hM : IsChainUnit hL hH M.as.as) :
    Function.Injective fun c : SheafClasses (CrystalPoint.schemePrestack X).deRham =>
      pullbackClass (ClassicalPrestack.deRhamMap (stepPoint hL)) c * sheafClass M.as.as := by
  let t := ClassicalPrestack.deRhamMap (trivialFibre hL hH (identity (heckeColour.{u} 0)))
  have hα : IsIso (t ≫ ClassicalPrestack.deRhamMap (stepPoint hL)) := by
    rw [← Hecke.deRhamMap_comp, trivialFibre_comp_stepPoint]
    exact inferInstanceAs (IsIso ((functorDeRham k).map tuplePoint))
  have key (c : SheafClasses (CrystalPoint.schemePrestack X).deRham) : pullbackClass t
      (pullbackClass (ClassicalPrestack.deRhamMap (stepPoint hL)) c * sheafClass M.as.as) =
        pullbackClass (t ≫ ClassicalPrestack.deRhamMap (stepPoint hL)) c := by
    rw [map_mul, hM.pullbackClass_eq, mul_one, pullbackClass_pullbackClass]
  intro c d h
  exact (bijective_pullbackClass (isPointwiseEquivalence_of_isIso _)).1 ((key c).symm.trans
    ((congrArg (pullbackClass t) h).trans (key d)))

/-- **Classes of the curve are known from their products with a value** whose crystal is a unit. -/
theorem injective_mul_stepClass [InnerFibration (automorphicFamily.proj k H X)]
    {y : (twistedIndex k H X).Fiber (steps 1)}
    (hy : IsChainUnit hL hH ((stepCrystals hL).obj y).as.as) :
    Function.Injective fun c : SheafClasses (schemeDeRham X) =>
      pullbackClass (kindCurve hL true) c * stepClass hL y := by
  intro c d h
  refine injective_mul_of_isChainUnit hL hH hy ?_
  have key (c : SheafClasses (schemeDeRham X)) :
      pullbackClass (ClassicalPrestack.deRhamMap (stepPoint hL)) c *
        sheafClass ((stepCrystals hL).obj y).as.as =
          pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom
            (pullbackClass (kindCurve hL true) c * stepClass hL y) := by
    have hf : (chainsIso hL (identity (heckeColour.{u} 0))).hom ≫ kindCurve hL true =
      ClassicalPrestack.deRhamMap (stepPoint hL) := Iso.hom_inv_id_assoc _ _
    rw [← hf]
    exact (congrArg₂ (· * ·) (pullbackClass_pullbackClass _ _ _).symm
      (sheafClass_stepCrystals hL y)).trans (map_mul _ _ _).symm
  exact (key c).trans ((congrArg _ h).trans (key d).symm)

end SatakeTheory.LocalHecke
