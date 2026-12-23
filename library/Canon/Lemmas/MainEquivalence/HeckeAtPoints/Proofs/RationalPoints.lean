import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.DeRhamPoints
import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.ConstantPoints
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction

/-!
# Points of the de Rham prestack of a curve

A map from the point to the de Rham prestack of a curve is a rational point of the curve.  So it is
each entry of the constant tuple of this point.

## Main results

* `SatakeTheory.MainEquivalence.exists_constant_entryPoint`
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsTheory
  LanglandsStatement SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductSnd)
open DerivedGeometry.Prestack (point toPoint)

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- **Points of the de Rham prestack of a curve** are rational points, and so entries of constant
tuples. -/
theorem exists_constant_entryPoint {k : Type u} [Field k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} (ι : Type u) (y : point k ⟶ schemeDeRham X) :
    ∃ (p : testScheme (CommAlgCat.of k k) ⟶ X) (z : point k ⟶ tuplesDeRham X ι),
      (∀ B : ClassicalPrestack k, deRhamMap (withConstant (fun _ => p) B) ≫ Tori.tuplePart B ι =
        toPoint _ ≫ z) ∧ ∀ i, z ≫ Tori.entryPoint X i = y := by
  obtain ⟨t, rfl⟩ := LanglandsSpectral.RK1.exists_point_deRham_eq X y
  let x (_ : ι) : testScheme (CommAlgCat.of k k) ⟶ X := Over.mkIdTerminal.from _ ≫ t
  obtain ⟨z, hz⟩ := exists_point_withConstant x
  refine ⟨_, z, hz, fun i => ?_⟩
  let B : ClassicalPrestack k := schemePrestack (Over.mk (𝟙 (Spec (CommRingCat.of k))))
  let b : point k ⟶ B.deRham := BasePoint.baseSection k
  have h₁ : b ≫ deRhamMap (withConstant x B) ≫ Tori.tuplePart B ι = z := by
    rw [hz, ← Category.assoc, Prestack.toPoint_ext (b ≫ toPoint _) (𝟙 _), Category.id_comp]
  let α : (Scheme.schemePoints (CommRingCat.of k)).obj (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ⟶
      (Scheme.schemePoints (CommRingCat.of k)).obj X :=
    { app c := ↾fun _ => groundTuple x c i
      naturality _ _ f := by
        ext
        exact (testHom_groundTuple x f i).symm }
  have h₂ : α = (Scheme.schemePoints (CommRingCat.of k)).map t := by
    ext c w
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ t) (Over.mkIdTerminal.hom_ext _ _))
  have h₃ : Tori.tuplePart B ι ≫ Tori.entryPoint X i =
      deRhamMap ((fiberProductSnd _ _).comp (Tori.tupleEntry X i)) :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Tori.stackTuples_entryPoint X i)).trans
      (ClassicalPrestack.deRhamMap_comp _ _).symm)
  have h₄ : (withConstant x B).comp ((fiberProductSnd _ _).comp (Tori.tupleEntry X i)) =
      ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map t) :=
    congrArg ClassicalPrestack.ofFunctorMap h₂
  have h₅ := (ClassicalPrestack.deRhamMap_comp (withConstant x B)
    ((fiberProductSnd _ _).comp (Tori.tupleEntry X i))).symm.trans (congrArg deRhamMap h₄)
  rw [← h₁, Category.assoc, Category.assoc, h₃]
  exact congrArg (b ≫ ·) h₅

end SatakeTheory.MainEquivalence

end
