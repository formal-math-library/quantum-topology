import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.DerivativeDescent
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.Proofs.ClassifyingInjective
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.Proofs.CylinderTransports
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.Proofs.SplitCospanLocality
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Chart.Proofs.TensorSplitEdges

/-!
# Connected deformations of local systems on a chart

Let `U` be separated of finite type over a field of characteristic zero with a natural coordinate
and a chart sheet, and `G` an affine group of finite type.  Two local systems on `U` over
`T ⊕ N[n]` with one restriction to `T` are in one component for every `n ≥ 1`.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 10.3.

## Main results

* `LanglandsSpectral.injectiveOnShift_localSystems_chart`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry SatakeTheory.RankOne.DerivedGeometry InfinityCat
open DerivedGeometry.DeRhamLine DerivedGeometry.DeRhamLine.LinePoint
  SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.LinePoint
open LanglandsStatement.FormalLine (SheetsOf IsChartSheet)
open LanglandsStatement (localSystems)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (pointsFunctorOf)

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

/-- **Local systems on a chart have one component of deformations over `T ⊕ N[n]`**, `n ≥ 1`. -/
theorem injectiveOnShift_localSystems_chart {k : Type u} [Field k] [CharZero k]
    {U : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType U.hom] [IsSeparated U.hom]
    {c : ∀ R : CommAlgCat.{u} k, (pointsFunctorOf k U).obj R → R}
    (hmap : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) (p : (pointsFunctorOf k U).obj R),
      c S ((pointsFunctorOf k U).map f p) = f.hom (c R p))
    {t : SheetsOf (coordinateSheets hmap)} (ht : IsChartSheet t finitePoints_thickening_mem)
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] {Z : Prestack k}
    {η : classifyingPoints k H ⟶ Z.obj} (hη : IsClassifyingStack k H η) {n : ℤ} (hn : 1 ≤ n) :
    InjectiveOnShift (localSystems U Z).obj n := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  have := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  refine injectiveOnShift_localSystems_of_strictCylinder hmap (isEquivalence_toAnimated k) Z _ ?_
  intro T _ _ N _ _ _ _ _ _
  have hm : (0 : ℤ) ≤ (m : ℤ) + 1 := by omega
  have hQ : ∀ i < 0, (DGQuotient.commQuotient
      (splitSquareZero k T N ((m : ℤ) + 1)).isDGIdeal_ann).obj.deg i = ⊥ :=
    fun i hi => splitSquareZero_quotient_discrete k T N _ i hi.ne
  choose p hp using ht.exists_hom
  refine (injectiveAlong_strictCylinder_iff _ hmap Z.property
    (squareZeroShift_connective k T N hm) hQ).2 ?_
  refine (injectiveAlong_iff_of_isHomologyBijective Z.property _
    (tensorToExtensionEdges hmap T N _) (fun l j => ?_)
    (fun l j => extensionEdges_connective _ T N hm l j)
    (isHomologyBijective_tensorToExtensionEdges hmap T N _)).2 ?_
  · refine deg_tensor_eq_bot (fun i hi => (Submodule.eq_bot_iff _).2 fun _ hx =>
      CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg hi.ne hx) ?_
    match j with
    | 0 => exact squareZeroShift_connective k T N hm
    | 1 => exact hQ
  · exact edgeInjective_extensionEdges finitePoints_thickening_mem T N t hp
      (fun {w} => ht.hom_ext (w := w)) Z.property
      (fun j => injectiveOnShift_classifyingStack hη (Int.natCast_nonneg j))
      (fun i j a => SplitSemilinearSequence.isLocalAlong_cone_classifyingStack _ j hη
        (Or.inr inferInstance))
      (fun j hj a => SplitSemilinearSequence.isLocalAlong_cone_classifyingStack _ j hη (Or.inl hj))
      (isPostnikovLocal_classifyingStack hη) m

end SatakeTheory.RankOne.LanglandsSpectral

end
