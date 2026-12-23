import Canon.Lemmas.DerivedGeometry.SupportConditions.ChartAtlas.DiscretePoints
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.ChartSystems

/-!
# Models of the points over ordinary algebras

The points of a prestack over ordinary algebras may be the objects of a category over the algebras.
For the stack of local systems of a curve this is the category of torsors with connection on two
charts.

## Main definition and result

* `SatakeTheory.MainEquivalence.IsPointModel`: a category of points.
* `SatakeTheory.MainEquivalence.IsSystemMap.exists_isPointModel`: torsors with connection.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite ClassicalLanglands LanglandsStatement
  DerivedGeometry InfinityCat SSet LanglandsSpectral

namespace SatakeTheory.MainEquivalence

section

variable {k : Type u} [Field k] {Y : Prestack k} {T : Type (u + 1)} [Category.{u} T]
  {a : T ⥤ CommAlgCat.{u} k}
  (Φ : Over.mk (nerveMap a ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶ Y.obj)

/-- The point of `Y` given by an object. -/
def modelPoint (U : T) : DiscretePoint Y.proj :=
  ⟨Φ.left.app (op ⦋0⦌) (ComposableArrows.mk₀ U), a.obj U,
    (ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w Φ) (op ⦋0⦌)) _).trans
      (congrArg ((animatedAlgebras.ofAlgebraFunctor k).app _) (ComposableArrows.ext₀ rfl))⟩

/-- The points of `Y` over ordinary algebras are the objects of the category `T` over algebras. -/
structure IsPointModel : Prop where
  full : (nerveClasses Φ.left).Full
  faithful : (nerveClasses Φ.left).Faithful
  exists_edge (x : DiscretePoint Y.proj) :
    ∃ (U : T) (e : Edge (modelPoint Φ U).pt x.pt), IsInvertibleEdge e

end

/-- **The points of the stack of local systems** are the torsors with connection on two charts. -/
theorem IsSystemMap.exists_isPointModel {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    {φ : SystemMap H X BG} (hφ : IsSystemMap η φ) {C : Picard.TwoChartCover X.hom}
    {F : C.toTwoChartCurve.CoordinateFields} (hF : F.IsDual) :
    ∃ Φ : Over.mk (nerveMap (TwoChartSystem.algebra H F) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj, IsPointModel Φ ∧
        ∀ (A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))))
          {T : BunG.TwoChartTorsor H C.toTwoChartCurve A.toBunPoint.algebra} {D : T.Connection F},
          A.IsGivenBy D → ∃ e : Edge (φ.left.app (op ⦋0⦌) (nerveEquiv.symm ⟨A, trivial⟩))
            (modelPoint Φ ⟨⟨A.toBunPoint.algebra, T⟩, D⟩).pt, IsInvertibleEdge e := by
  obtain ⟨Φ, h, h', hΦ, hA⟩ := exists_chartSystemMap hφ hF
  exact ⟨Φ, ⟨h, h', fun x => hΦ x.pt x.R x.over⟩, hA⟩

end SatakeTheory.MainEquivalence
