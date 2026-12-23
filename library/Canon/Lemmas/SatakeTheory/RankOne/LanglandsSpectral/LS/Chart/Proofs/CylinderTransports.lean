import Canon.Lemmas.LanglandsSpectral.LS.Chart.EdgeTransports
import Canon.Lemmas.LanglandsSpectral.LS.SplitPredicates
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.Proofs.Cylinder
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteSections.Charts
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.Proofs.DeRhamFinitePoints

/-!
# Connected deformations of local systems on a chart from strict cylinders

On a chart with a natural coordinate, a local system over `T ⊕ N[n]` is determined on components
by its restriction to `T` as soon as, over the cylinder `z ⊗ (T ⊕ N[n]) → z ⊗ T` of the points
with sheets `z`, restriction of families to the end is injective on components.

## Main results

* `LanglandsSpectral.injectiveAlong_modelsCylinder`
* `LanglandsSpectral.injectiveOnShift_localSystems_of_strictCylinder`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
  InfinityCat.mappingFibration
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
open DerivedGeometry.DGQuotient (commQuotient commQuotientMap)
open LanglandsStatement (localSystems schemeDeRham)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (pointsFunctorOf)
open SSet (ι₁ leftFibrations edgeClass)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {U : Over (Spec (CommRingCat.of k))}
  [LocallyOfFiniteType U.hom] [IsSeparated U.hom]
  {c : ∀ R : CommAlgCat.{u} k, (pointsFunctorOf k U).obj R → R}
  (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : (pointsFunctorOf k U).obj R),
    c S ((pointsFunctorOf k U).map f p) = f.hom (c R p))
  (hT : InfinityCat.IsEquivalence (toAnimated k))

include hT

/-- **Families on a chart over a path of models are injective at the end** when the families over
the cylinder of the points with sheets are. -/
theorem injectiveAlong_modelsCylinder {A B : CommDGAlgCat.{u} k} (p : A ⟶ B)
    {W : Over (animatedAlgebras k : SSet.{u + 1})} (hW : leftFibrations W.hom)
    (h : InjectiveAlong W ι₁ (strictCylinder p hmap ≫ strictBase)) :
    InjectiveAlong (mappingFibration (schemeDeRham U).obj W) ι₁ (modelsCylinder p) := by
  obtain ⟨f, g, hf, -, sq, -⟩ := Prestack.exists_toStrictCylinder p hmap hT
    (fun V hV => LanglandsStatement.isLocalAlong_dgPoints_schemeDeRham U hV) hW
  intro x y hxy
  refine hf.bijective_mapπ₀.1 (h.injective
    (show ι₁ ≫ strictCylinder p hmap ≫ strictBase = strictEnd p hmap ≫ strictBase by
      simp only [Category.assoc]) ?_)
  exact ((SSet.mapπ₀_comp_apply f _ x).symm.trans ((congrArg (SSet.mapπ₀ · x) sq.symm).trans
    (SSet.mapπ₀_comp_apply _ g x))).trans ((congrArg _ hxy).trans
      ((SSet.mapπ₀_comp_apply f _ y).symm.trans ((congrArg (SSet.mapπ₀ · y) sq.symm).trans
        (SSet.mapπ₀_comp_apply _ g y))).symm)

/-- **Connected deformations on a chart from those of strict families.** -/
theorem injectiveOnShift_localSystems_of_strictCylinder (Z : Prestack k) (n : ℤ)
    (h : ∀ (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N],
      InjectiveAlong Z.obj ι₁ (strictCylinder
        (commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann) hmap ≫ strictBase)) :
    InjectiveOnShift (localSystems U Z).obj n := by
  intro T _ _ N _ _ _ _ _ _ x x' y hx hx'
  have := animatedAlgebras.quasicategory k
  let p := commQuotientMap (splitSquareZero k T N n).isDGIdeal_ann
  let d : (Δ[1] : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    levelsEdge ≫ modelsPoints (resolvedModels (arrowModel p)) (isSemifree_resolvedModels _)
  let e₀ := (DerivedGeometry.edgeOfHom (resolvedAlgebra (squareZeroShift k T N n))
    (resolvedAlgebra _)
    (homOfMap (resolutionMap p))).map (toAnimated k)
  have he : e₀.edge = SSet.yonedaEquiv d :=
    congrArg (fun x => (toAnimated k).app _ ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app _
      x)) (ComposableArrows.ext₁ rfl rfl
        ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  have hK : snd _ _ ≫ SSet.yonedaEquiv.symm e₀.edge = modelsCylinder p := by
    rw [he, Equiv.symm_apply_apply]
    exact (Category.assoc _ _ _).symm
  refine π₀_mk_eq_of_injectiveAlong (localSystems U Z).property e₀ ?_ hx hx'
  rw [hK]
  exact injectiveAlong_modelsCylinder hmap hT p Z.property (h T N)

end SatakeTheory.RankOne.LanglandsSpectral

end
