import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictPoints
import Canon.Lemmas.MainEquivalence.StackBundles.SectionMaps
import Canon.MainEquivalence.EvaluationBundle

/-!
# The vector bundle of sections on square roots

Let `c` be a representation of a group.  On the square roots of a line bundle on the stack of its
bundles on a curve, over the part where the bundles of `c` have no first cohomology one twist below
`m`, the sections of the twist `m` are a vector bundle.  Restriction of sections to a closed
subscheme of the chart at infinity is a map to the evaluation bundle.

## Main definitions

* `LanglandsStatement.vanishingPart`, `LanglandsStatement.vanishingGerbe`: the part.
* `LanglandsStatement.sectionBundle`: the vector bundle of sections.
* `LanglandsStatement.StackBundle.restrict`: the restriction of a vector bundle to a part.
* `LanglandsStatement.sectionEvaluation`: the restriction of sections.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry
open ClassicalLanglands ClassicalLanglands.BunG HopfAlgebra
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Presentation
open SatakeTheory.CoarseFunctor.Joint (IsFrameLength)

noncomputable section

namespace LanglandsStatement

/-- The restriction of a vector bundle to a part. -/
def StackBundle.restrict {k : Type u} [CommRing k] {X : ClassicalPrestack k} {r : ℕ}
    (V : StackBundle X r) (P : ObjectProperty X.obj) (hP : ∀ {a b : X.obj}, (a ⟶ b) → P a → P b) :
    StackBundle (X.restrictPoints P hP) r where
  module x := V.module x.obj
  finite x := V.finite x.obj
  projective x := V.projective x.obj
  rankAtStalk_eq x := V.rankAtStalk_eq x.obj
  map f := V.map f.hom
  span_range_map f := V.span_range_map f.hom
  map_id x := V.map_id x.obj
  map_comp f g := V.map_comp f.hom g.hom

attribute [local instance] AffineTorsor.rowsModule

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {n a : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c)
  (L : StackLine (bunStack X ((Spec (.of H)).asOver (Spec (.of k))))) (m : ℤ)

/-- The square roots at bundles without first cohomology one twist below `m`. -/
abbrev vanishingPart (c : Fin n → Fin n → H) : ObjectProperty (squareRootGerbe L).obj := fun x =>
  Function.Surjective ((restriction C (SquareRootPoint.point x)).family.cech c (m - 1))

include hc in
theorem vanishingPart_of_hom {x y : (squareRootGerbe L).obj} (f : x ⟶ y)
    (hx : vanishingPart C L m c x) : vanishingPart C L m c y :=
  ((restriction C (SquareRootPoint.point x)).hom (restriction C (SquareRootPoint.point y))
    (SquareRootPoint.Hom.point f)).surjective_cech hc hx

/-- The prestack of these square roots. -/
abbrev vanishingGerbe : ClassicalPrestack k :=
  (squareRootGerbe L).restrictPoints (vanishingPart C L m c) (vanishingPart_of_hom C hc L m)

variable {m} (ha : IsFrameLength C.toTwoChartCurve c m a)

/-- The sections of the twist `m`, as a vector bundle where there is no first cohomology. -/
def sectionBundle : StackBundle (vanishingGerbe C hc L m) a where
  module x := ModuleCat.of (BunPoint.algebra (SquareRootPoint.point x.obj))
    (LinearMap.ker ((restriction C (SquareRootPoint.point x.obj)).family.cechBase c m))
  finite x := (TwoChartTorsor.finite_projective_sections _ hc
    (TwoChartTorsor.surjective_cech_mono x.property (by omega))).1
  projective x := (TwoChartTorsor.finite_projective_sections _ hc
    (TwoChartTorsor.surjective_cech_mono x.property (by omega))).2
  rankAtStalk_eq x q := TwoChartTorsor.rankAtStalk_ker_cechBase hc ha x.property q
  map {x y} f := ((restriction C (SquareRootPoint.point x.obj)).hom
    (restriction C (SquareRootPoint.point y.obj))
      (SquareRootPoint.Hom.point f.hom)).mapSections c m
  span_range_map {x y} f := ((restriction C (SquareRootPoint.point x.obj)).hom
    (restriction C (SquareRootPoint.point y.obj))
      (SquareRootPoint.Hom.point f.hom)).span_range_mapSections hc
        (TwoChartTorsor.surjective_cech_mono x.property (by omega))
  map_id x v := Subtype.ext ((congrArg (fun φ : TwoChartTorsor.Hom _ _ _ => φ.mapPair v.1)
    (Restriction.hom_id _)).trans (Prod.ext rfl rfl))
  map_comp {x y z} f g v := Subtype.ext ((congrArg
    (fun φ : TwoChartTorsor.Hom _ _ _ => φ.mapPair v.1) (Restriction.hom_comp _
      (restriction C (SquareRootPoint.point y.obj)) _ _ _)).trans
        (TwoChartTorsor.Hom.mapPair_comp _ _ _))

/-- The restriction of sections to a closed subscheme of the chart at infinity. -/
def sectionEvaluation (I : Ideal C.toTwoChartCurve.A₁)
    [Module.Finite k (C.toTwoChartCurve.A₁ ⧸ I)] (x : (vanishingGerbe C hc L m).obj) :
    (sectionBundle C hc L ha).module x →ₗ[(vanishingGerbe C hc L m).p.obj x]
      (((evaluationBundle C hc I).onGerbe L).restrict (vanishingPart C L m c)
        (vanishingPart_of_hom C hc L m)).module x where
  toFun v := EvalModule.mk _ c I v.1.2
  map_add' _ _ := map_add _ _ _
  map_smul' r v := (EvalModule.mk _ c I).map_smul
    (algebraMap (BunPoint.algebra (SquareRootPoint.point x.obj)) _ r) v.1.2

end LanglandsStatement

end
