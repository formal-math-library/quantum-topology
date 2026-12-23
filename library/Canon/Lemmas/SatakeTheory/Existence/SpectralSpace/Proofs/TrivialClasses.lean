import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.JoinRetract
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.SpectralKernel
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.SheafMaps
import Canon.Lemmas.SatakeTheory.Unique.Linear.TupleFamily

/-!
# Classes of sheaves at the trivial bundles

The trivial bundles over the tuples of points have one value at every label.  So the sheaf of a
representation over one label, restricted to them, is pulled back from the point.

## Main results

* `SatakeTheory.ofPoint_labelEval`: the value of the trivial bundles at a label.
* `SatakeTheory.colourClass_ofPoint`: the class of the sheaf of a representation.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
  DerivedGeometry.Prestack LanglandsSpectral.LineBundleMaps
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (π : point k ⟶ W)

/-- The values of points that have one value at all classes of labels. -/
theorem spectralSpace.ofPoint_value {K : SSet.{u + 1}} (t : K ⟶ (operationTuples X).left)
    {w : K ⟶ pullback (spectralSpace X W).hom (classesOver X).hom}
    (hw : w ≫ pullback.fst _ _ = t ≫ spectralSpace.ofPoint X π) :
    w ≫ spectralSpace.value X W = t ≫ operationTuples.toAlgebras X ≫ Hom.points π := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app hw n) x
  have h₀ := variablePower.app_snd_pullback (spectralSpace X W).hom (classesOver X).hom (w.app n x)
  exact (variablePower.value_congr h _ h₀ (h₀.trans (congrArg _ h))).trans
    (variablePower.value_constant _ (Over.w π.hom) _ _ _)

/-- **The trivial bundles have one value** at every label. -/
theorem ofPoint_labelEval {ρ : FactorisationOperation.{u + 1}} {j : ℕ}
    {c : operationPoints (spectralSpace.toOperation X W) ρ ⟶ (labelsOver X).left}
    (hc : IsLabelAt ρ j c) : spectralPrestack.ofPoint X π ρ ≫
      labelEval (leftFibrations_lift_spectralSpace X W) hc = toPoint _ ≫ π := by
  have h := operationPointsMap_snd (spectralSpace.ofPoint_toOperation (X := X) π) ρ
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
    ((Category.assoc _ _ _).symm.trans ((spectralSpace.ofPoint_value π (pullback.snd _ _) ?_).trans
      (Category.assoc _ _ _).symm))))
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _)))).trans h)

variable [CharZero k] [InnerFibration (tupleFamily.proj X)]

/-- **The sheaf of a representation at the trivial bundles** over one label is pulled back from the
point. -/
theorem colourClass_ofPoint {H : Type u} [CommRing H] [HopfAlgebra k H]
    {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η) {V : FDComod.{u, u} k H}
    {c : SheafClasses W} (hc : IsRepresentationClass η (degreeZero V) c)
    {O : (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) _⦋0⦌}
    (hO : IsGivenAtLabels X η 0 (PowerRepresentation.ofComodule V) O)
    {x : (fibre (tupleFamily.proj X) (nerveEquiv.symm (steps.{u + 1} 1)) : SSet.{u + 1}) _⦋0⦌}
    (hx : x.1 = (sheafFamily.pullback (spectralSpace.ofPoint X π)
      (spectralSpace.ofPoint_toOperation π) (spectralSpace.ofPoint_toAlgebras π)).app _ O) :
    colourClass (leftFibrations_lift_operationTuples X) x (0 : Fin 1) =
      pullbackClass (toPoint _) (pullbackClass π c) := by
  have hV := leftFibrations_lift_spectralSpace X W
  have := (isCoCartesianFibration_spectralSheaves X W).1
  have hOs : O ∈ (fibre (sheafFamily.proj (spectralSpace.toOperation X W)
      (spectralSpace.toAlgebras X W)) (nerveEquiv.symm (steps 1)) : Subcomplex _).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 hO.choose
  let t := sheafFamily.pullback (spectralSpace.ofPoint X π) (spectralSpace.ofPoint_toOperation π)
    (spectralSpace.ofPoint_toAlgebras π)
  obtain rfl : x = (fibreMap t (sheafFamily.pullback_proj _ _ _) (nerveEquiv.symm (steps 1))).app _
    ⟨O, hOs⟩ := Subtype.ext hx
  have h := areNaturallyEquivalent_fibreMap_colourSheaf hV (leftFibrations_lift_operationTuples X)
    (spectralSpace.ofPoint_toOperation π) (spectralSpace.ofPoint_toAlgebras π) (steps.{u + 1} 1)
      (0 : Fin 1)
  have := quasicategory_fibre (sheafFamily.proj (spectralSpace.toOperation X W)
    (spectralSpace.toAlgebras X W)) (nerveEquiv.symm (steps.{u + 1} 1))
  refine (sheafClass_app_eq h _).trans ((pullbackClass_sheafClass _ _).symm.trans
    ((congrArg _ (colourClass_eq_stepClass hV hη hO hc hOs)).trans
      ((pullbackClass_pullbackClass _ _ _).trans (Eq.trans ?_
        (pullbackClass_pullbackClass _ _ _).symm))))
  exact congrArg (fun f => pullbackClass f c) (ofPoint_labelEval π _)

end SatakeTheory

end
