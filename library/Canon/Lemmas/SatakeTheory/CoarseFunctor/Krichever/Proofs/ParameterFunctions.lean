import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.FunctionScalars
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.TensorCharts

/-!
# Functions on the product of an affine prestack with a chart

Let `S` be the affine prestack of an algebra `R`, and let `Y` be the chart of a classical point of
a de Rham prestack with algebra `A`.  The functions on `S × Y` are the elements of the tensor
product of `R` and `A`.  Functions on `S` and on `Y` give the elements of the two factors.

## Main results

* `SatakeTheory.CoarseFunctor.IsTensorPoints.exists_functions`: functions on `S`.
* `SatakeTheory.CoarseFunctor.IsChartPoint.functionAt_pullFunction_snd`: functions on `Y`.
* `SatakeTheory.CoarseFunctor.IsTensorPoints.functionAt_pullFunction_map`: maps of charts.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement
open AlgebraicGeometry (Spec)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {S : Prestack k}
  {R : CommAlgCat.{u} k}
  {P : nerve (ReductionPoint X) ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
  {q : ReductionPoint X} {Y : Prestack k} {c : Y ⟶ schemeDeRham X}
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌}

section Edges

variable {A B : CommAlgCat.{u} k} {m : A ⟶ B} {z z' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  (e : Edge z z')
  (he : (dgPoints.algebra Y).app _ e.edge = (resolvedPoints k).app _ (nerve.edgeMk m).edge)

include he

/-- The source of a map of dg points over a map of resolutions. -/
theorem isOverResolution_source : IsOverResolution z A :=
  (e.map (dgPoints.algebra Y)).src_eq.symm.trans ((congrArg _ he).trans
    ((nerve.edgeMk m).map (resolvedPoints k)).src_eq)

/-- The target of a map of dg points over a map of resolutions. -/
theorem isOverResolution_target : IsOverResolution z' B :=
  (e.map (dgPoints.algebra Y)).tgt_eq.symm.trans ((congrArg _ he).trans
    ((nerve.edgeMk m).map (resolvedPoints k)).tgt_eq)

/-- The values of a function along a map of dg points. -/
theorem functionAt_edge (h : IsOverResolution z A) (h' : IsOverResolution z' B)
    (a : End (unitObject Y)) : functionAt h' a = m.hom (functionAt h a) :=
  (congrArg (resolvedRing (unitObject Y) h') (sheafValueMap_functionValue _ e a).symm).trans
    (resolvedRing_sheafValueMap (unitObject Y) h h' e he _)

end Edges

/-- The initial point of the product is a point over the tensor product. -/
theorem IsChartPoint.isOverResolution (hv : IsChartPoint R P q c y v) :
    IsOverResolution v ((tensorAlgebra X R).obj q) := by
  obtain ⟨e, he⟩ := hv.exists_edge
  have h := isOverResolution_target e he
  exact (ConcreteCategory.congr_hom
    (NatTrans.congr_app (dgPointsMap_algebra (prod.snd S Y)) (op ⦋0⦌)) v).symm.trans h

/-- **Functions on the chart**, as functions on the product. -/
theorem IsChartPoint.functionAt_pullFunction_snd (hv : IsChartPoint R P q c y v)
    (hy : IsOverResolution y q.1.obj) (a : End (unitObject Y)) :
    functionAt hv.isOverResolution (pullFunction (prod.snd S Y) a) =
      ((includeRight X R).app q).hom (functionAt hy a) := by
  obtain ⟨e, he⟩ := hv.exists_edge
  exact functionAt_pullFunction hy hv.isOverResolution e he a

/-- **Functions on the affine prestack**, as functions on the products with the charts of the
classical points under one point `x`. -/
theorem IsTensorPoints.exists_functions (hP : IsTensorPoints R P) (x : ReductionPoint X) :
    ∃ φ : R ≃ₐ[k] End (unitObject S), ∀ {q : ReductionPoint X} (_ : x ⟶ q) {Y : Prestack k}
      {c : Y ⟶ schemeDeRham X} {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      {v : (dgPoints (prod S Y) : SSet.{u + 1}) _⦋0⦌} (hv : IsChartPoint R P q c y v) (r : R),
        functionAt hv.isOverResolution (pullFunction (prod.fst S Y) (φ r)) =
          ((includeLeft X R).app q).hom r := by
  obtain ⟨H, hH, hH₁, hHa⟩ := hP.exists_fst
  have he (q : ReductionPoint X) := algebra_component_edge hHa rfl hH₁ q
  have hw (q : ReductionPoint X) :
      IsOverResolution ((ι₀ ≫ H).app (op ⦋0⦌) (nerveEquiv.symm q)) R :=
    isOverResolution_source _ (he q)
  let φ : End (unitObject S) ≃ₐ[k] R :=
    AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective (functionAt (hw x))
      (bijective_functionAt (hH x) (hw x))) fun r => by
        refine (congrArg (functionAt (hw x)) (Algebra.algebraMap_eq_smul_one r)).trans ?_
        rw [functionAt_smul, map_one, Algebra.algebraMap_eq_smul_one]
  refine ⟨φ.symm, fun {q} i {Y c y v} hv r => ?_⟩
  have e₁ : (dgPointsMap (prod.fst S (schemeDeRham X))).app _
      (P.app (op ⦋0⦌) (nerveEquiv.symm q)) = (dgPointsMap (prod.fst S Y)).app _ v := by
    rw [← hv.map_eq, ← NatTrans.comp_app_apply, ← dgPointsMap_comp, prod.map_fst, Category.comp_id]
  -- the value at `x` is the value at `q`
  have h₁ : functionAt (hw q) (φ.symm r) = r := by
    have h₀ := congrArg (ι₀ ≫ ·) hHa
    simp only [ι₀_nerveHomotopy_assoc] at h₀
    refine (functionAt_edge (m := 𝟙 R) ((nerve.edgeMk i).map (ι₀ ≫ H)) ?_ (hw x) (hw q) _).trans
      (φ.apply_symm_apply r)
    exact (congrArg (fun φ => φ.app _ (nerve.edgeMk i).edge) h₀).trans
      (congrArg ((resolvedPoints k).app _) (CategoryTheory.nerveMap_app_mk₁ _ i))
  exact (functionAt_pullFunction (hw q) hv.isOverResolution
    ((MapEdge.component H rfl hH₁ (nerveEquiv.symm q)).ofEq rfl e₁) (he q) _).trans
      (congrArg ((includeLeft X R).app q).hom h₁)

/-- The algebras of the points over the tensor products. -/
theorem IsTensorPoints.comp_algebra (hP : IsTensorPoints R P) :
    P ≫ dgPoints.algebra (prod S (schemeDeRham X)) =
      nerveMap (tensorAlgebra X R) ≫ resolvedPoints k := by
  obtain ⟨H, -, hH₁, hHa⟩ := hP.exists_fst
  have h := congrArg (ι₁ ≫ ·) hHa
  simp only [ι₁_nerveHomotopy_assoc, reassoc_of% hH₁, dgPointsMap_algebra] at h
  exact h

/-- **Functions on products** are natural in maps of charts. -/
theorem IsTensorPoints.functionAt_pullFunction_map (hP : IsTensorPoints R P)
    (hv : IsChartPoint R P q c y v) {q' : ReductionPoint X} {Y' : Prestack k}
    {c' : Y' ⟶ schemeDeRham X} {y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    {v' : (dgPoints (prod S Y') : SSet.{u + 1}) _⦋0⦌} (hv' : IsChartPoint R P q' c' y' v')
    {g : Y' ⟶ Y} (hg : g ≫ c = c') {m : q ⟶ q'} (E : Edge y ((dgPointsMap g).app (op ⦋0⦌) y'))
    (hE : (dgPoints.algebra Y).app (op ⦋1⦌) E.edge = (resolvedPoints k).app (op ⦋1⦌)
      (nerve.edgeMk ((ReductionPoint.forget X).map m)).edge) (a : End (unitObject (prod S Y))) :
    functionAt hv'.isOverResolution (pullFunction (prod.map (𝟙 S) g) a) =
      ((tensorAlgebra X R).map m).hom (functionAt hv.isOverResolution a) := by
  obtain ⟨E', hE'⟩ := hP.exists_edge_map hv hv' hg E hE
  refine functionAt_pullFunction hv.isOverResolution hv'.isOverResolution E' ?_ a
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app
    (dgPointsMap_algebra (prod.map (𝟙 S) c)) (op ⦋1⦌)) E'.edge).symm.trans ?_
  refine (congrArg ((dgPoints.algebra (prod S (schemeDeRham X))).app (op ⦋1⦌)) hE').trans ?_
  exact (congrArg (fun φ => φ.app _ (nerve.edgeMk m).edge) hP.comp_algebra).trans
    (congrArg ((resolvedPoints k).app _) (CategoryTheory.nerveMap_app_mk₁ _ m))

end SatakeTheory.CoarseFunctor

end
