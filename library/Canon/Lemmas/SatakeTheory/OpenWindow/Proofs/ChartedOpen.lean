import Canon.Lemmas.SatakeTheory.Existence.PointCharts.Proofs.CoveredWindow
import Canon.Lemmas.SatakeTheory.OpenWindow.ClassWindow
import Canon.Lemmas.SatakeTheory.OpenWindow.LabelledClass
import Canon.Lemmas.SatakeTheory.OpenWindow.LoopPoints

/-!
# The charted part of the Grassmannian over an open of the curve

The points with roots over an open of the curve whose chain has a chart with spinors have the same
crystals as all points over the open.

## Main definitions and results

* `SatakeTheory.OpenWindow.grassmannianChains`: the chains of the points.
* `SatakeTheory.OpenWindow.openGrassmannian`: the points over an open.
* `SatakeTheory.OpenWindow.chartedOpen`: those with a chart.
* `SatakeTheory.OpenWindow.isEquivalence_chartedOpen`: their crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open LanglandsStatement.FactorisationOperation (identity Label)
open LanglandsTheory.LoopFamilies (isHecke_of_eq)
open SatakeTheory.OneLabel (chainsOver HoldsSmoothLocally)

namespace SatakeTheory.OpenWindow

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

variable (k H X) in
/-- The chains of the points of the Grassmannian. -/
def grassmannianChains : (grassmannianGerbe k H X 0).toBasedCategory ⥤ᵇ
    (chainsOver k H X (identity (heckeColour 0))).toBasedCategory where
  obj a := ⟨a.obj.point.chain, a.obj.operation_eq⟩
  map {a b} f := ⟨f.hom.hom.chain, IsHomLift.of_fac' _ _ _ a.obj.operation_eq b.obj.operation_eq
    (f.hom.operation_eq.trans (by simp; exact (eqToHom_trans _ _).symm))⟩
  map_id _ := rfl
  map_comp _ _ := rfl
  w := rfl

variable {A B : RootedGrassmannianPoint k H X 0} {V : X.left.Opens}

theorem IsLabelIn.of_hom (hA : IsLabelIn V A) (f : A ⟶ B) : IsLabelIn V B := fun i => by
  rw [f.hom.chain.points_eq i]
  exact le_preimage_comp _ (hA _)

/-- The point on the curve. -/
theorem IsLabelIn.eq_point (hA : IsLabelIn V A) (i : Label A.point.chain.operation) :
    A.point.chain.points i = hA.isDiscIn.point :=
  hA.isDiscIn.eq_point ((ChainNode.mem_pointsAt _).2 ⟨i, trivial, rfl⟩)

theorem IsLabelIn.point_eq (hA : IsLabelIn V A) {v : testScheme A.point.chain.algebra ⟶ X}
    (h : ∀ i, A.point.chain.points i = v) : hA.isDiscIn.point = v := by
  obtain ⟨i, -, hi⟩ := (ChainNode.mem_pointsAt _).1 hA.isDiscIn.point_mem
  exact hi.symm.trans (h i)

variable (H V) in
/-- The points of the Grassmannian over an open of the curve. -/
abbrev openGrassmannian : ClassicalPrestack k :=
  ClassicalPrestack.restrictPoints (grassmannianGerbe k H X 0) (fun a => IsLabelIn V a.obj)
    fun f h => h.of_hom f.hom

variable (H V) in
/-- Their inclusion. -/
abbrev openGrassmannianι :
    (openGrassmannian H V).toBasedCategory ⥤ᵇ (grassmannianGerbe k H X 0).toBasedCategory :=
  restrictPointsι (grassmannianGerbe k H X 0) (fun a => IsLabelIn V a.obj)
    fun f h => h.of_hom f.hom

variable [IsAlgClosed k] [CharZero k] (V) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)

/-- The chain of the point has a chart with spinors. -/
def isChartedIn : ObjectProperty (openGrassmannian H V).obj := fun a =>
  hasSpinorChart 𝒜 F a.obj.obj.point.chain

variable {V 𝒜 F} [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

include hH

theorem isChartedIn.map {a b : (openGrassmannian H V).obj} (f : a ⟶ b)
    (h : isChartedIn V 𝒜 F a) : isChartedIn V 𝒜 F b :=
  have : Subsingleton (Label b.obj.obj.point.chain.operation) :=
    subsingleton_label ((grassmannianChains k H X).obj b.obj)
  h.imp fun _ h => h.map hH f.hom.hom.hom.chain b.obj.obj.isHecke

/-- **Points have charts smooth locally.** -/
theorem holdsSmoothLocally_isChartedIn :
    HoldsSmoothLocally (X := openGrassmannian H V) (isChartedIn V 𝒜 F) :=
  (holdsSmoothLocally_isSpinorChart (𝒜 := 𝒜) hH F rfl).comp ((openGrassmannianι H V).comp
    (grassmannianChains k H X)) fun {_ b} f h =>
      have := subsingleton_label b
      h.imp fun _ h => h.map hH f.1 (isHecke_of_eq b.2 rfl)

omit hH in
variable (V 𝒜 F) in
/-- The points over an open with a chart with spinors. -/
abbrev chartedOpen : ClassicalPrestack k :=
  ClassicalPrestack.restrictPoints (openGrassmannian H V) (isChartedIn V 𝒜 F) (isChartedIn.map hH)

/-- **Crystals on the Grassmannian over an open are those on the charted points.** -/
theorem isEquivalence_chartedOpen : InfinityCat.IsEquivalence (ClassicalPrestack.dmodPullback
    (restrictPointsι (openGrassmannian H V) (isChartedIn V 𝒜 F) (isChartedIn.map hH))) :=
  OneLabel.isEquivalence_dmodPullback_restrictPointsι _ (holdsSmoothLocally_isChartedIn hH)

end SatakeTheory.OpenWindow

end
