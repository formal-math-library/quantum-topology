import Canon.Lemmas.SatakeTheory.VacuumChart.GerbeChart
import Canon.Lemmas.SatakeTheory.VacuumChart.UnramifiedChart

/-!
# Unramified charts around square roots of a line

A line on the stack of bundles has a gerbe of square roots. A smooth chart of the stack around a
bundle is one of this gerbe around a root at the bundle, and it is unramified there if it is as a
chart of the stack: the functions of a map to a thickening depend on the coordinates only, and these
are functions on the chart of the stack. So every root at a bundle has an unramified smooth chart
around it, with as many coordinates as the bundle has deformations.

## Main definition

* `SatakeTheory.CoarseFunctor.deformationRank`: the number of deformations, for lemmas only.

## Main results

* `DerivedGeometry.ClassicalPrestack.isUnramifiedAt_of_coord`
* `SatakeTheory.CoarseFunctor.exists_sliceChart_root`: **unramified charts around roots**.
-/

noncomputable section

open TensorProduct CategoryTheory AlgebraicGeometry RightComodule HopfAlgebra
open ClassicalLanglands ClassicalLanglands.BunG LanglandsStatement
open DerivedGeometry DerivedGeometry.ClassicalPrestack
open ClassicalLanglands.Picard (TwoChartCover)
open LanglandsSpectral (chartFamilies ChartFamily)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

universe u

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [Field k] {X : ClassicalPrestack k} {w y y' : X.obj}

/-- A map of points over an isomorphism of algebras has a map back over an isomorphism. -/
theorem exists_hom_of_bijective (m : y ⟶ y') (hm : Function.Bijective (X.p.map m).hom) :
    ∃ m' : y' ⟶ y, Function.Bijective (X.p.map m').hom := by
  have := (ConcreteCategory.isIso_iff_bijective (X.p.map m)).2 hm
  obtain ⟨m', hm', -⟩ := X.exists_factor m (𝟙 y) (inv (X.p.map m)) (by simp)
  exact ⟨m', (ConcreteCategory.isIso_iff_bijective _).1 (hm' ▸ inferInstance)⟩

/-- Charts that are unramified at a point are so at isomorphic points. -/
theorem IsUnramifiedAt.comp {f : w ⟶ y} (h : IsUnramifiedAt f) (m : y ⟶ y')
    (hm : Function.Bijective (X.p.map m).hom) : IsUnramifiedAt (f ≫ m) := by
  have := X.isStronglyCocartesian m
  have : IsIso (X.p.map m) := (ConcreteCategory.isIso_iff_bijective _).2 hm
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso X.p (X.p.map m) m
  intro t i r hir hz g hg
  have hr {a} (ha : (X.p.map (r ≫ inv m)).hom a = 0) : (X.p.map r).hom a = 0 := by
    have h₁ := congrArg (fun f ↦ (X.p.map f).hom a) (show (r ≫ inv m) ≫ m = r by simp)
    rw [Functor.map_comp] at h₁
    exact h₁.symm.trans ((congrArg (X.p.map m).hom ha).trans (map_zero _))
  rw [Category.assoc]
  exact h (m ≫ i) (r ≫ inv m) (by simp [reassoc_of% hir]) (fun a b ha hb ↦ hz a b (hr ha) (hr hb)) g
    (by rw [reassoc_of% hg]; simp)

/-- A chart is unramified at a point if the coordinates are constant on the maps to thickenings. -/
theorem isUnramifiedAt_of_coord {n : ℕ} (c : CoordinateSystem k (X.p.obj w) (Fin n)) {f : w ⟶ y}
    (h : ∀ ⦃t : X.obj⦄ (i : y ⟶ t) (r : t ⟶ y), i ≫ r = 𝟙 y →
      (∀ a b, (X.p.map r).hom a = 0 → (X.p.map r).hom b = 0 → a * b = 0) →
        ∀ g : w ⟶ t, g ≫ r = f → ∀ j,
          (X.p.map g).hom (c.coord j) = (X.p.map (f ≫ i)).hom (c.coord j)) :
    IsUnramifiedAt f := by
  intro t i r hir hz g hg
  let q := (X.p.map (f ≫ i)).hom
  have hr (a) : (X.p.map r).hom ((X.p.map g).hom a - q a) = 0 := by
    have h₁ : g ≫ r = (f ≫ i) ≫ r := by rw [hg, Category.assoc, hir, Category.comp_id]
    have h₂ := congrArg (fun h ↦ (X.p.map h).hom a) h₁
    rw [Functor.map_comp, Functor.map_comp] at h₂
    exact (map_sub _ _ _).trans (sub_eq_zero.2 h₂)
  let E : tangentVectors q := ⟨(X.p.map g).hom.toLinearMap - q.toLinearMap, fun a b ↦ by
    have := hz _ _ (hr a) (hr b)
    simp only [LinearMap.sub_apply, AlgHom.toLinearMap_apply, map_mul]
    linear_combination this⟩
  have hE : E = 0 := (c.eq_sum_tangentVector q E).trans (Finset.sum_eq_zero fun j _ ↦
    (congrArg (· • _) (sub_eq_zero.2 (h i r hir hz g hg j))).trans (zero_smul _ _))
  ext a
  exact sub_eq_zero.1 (congrArg (fun D ↦ D.1 a) hE)

end DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}

/-- Unramified charts of the prestack of families are unramified charts of the gerbe of square roots
of a line. -/
theorem exists_unramifiedGerbeChart {Q : SquareRootPoint L} (B : Restriction D Q.point) {n : ℕ}
    (S : AffineSpaceChart (chartFamilies H D.toTwoChartCurve) B.obj n)
    (hS : IsUnramifiedAt (X := chartFamilies H D.toTwoChartCurve) S.slice) :
    ∃ S' : AffineSpaceChart (squareRootGerbe L) Q n, S'.weight = S.weight ∧
      IsUnramifiedAt (X := squareRootGerbe L) S'.slice := by
  obtain ⟨S', -, B', m, hw, hm, hc, -⟩ := exists_gerbeSliceChart D B S
    (ι := Empty) (s := Empty.elim) (fun i ↦ i.elim) (ν := Empty.elim) fun i ↦ i.elim
  refine ⟨S', hw, isUnramifiedAt_of_coord S'.coordinates fun t i r hir hr g hg j ↦ ?_⟩
  let R := restriction D t.point
  have hir' : B.arrow R i.point ≫ R.arrow B r.point = 𝟙 B.obj :=
    (B.arrow_comp R B i.point r.point).symm.trans ((congrArg (fun f ↦ B.arrow B f.point) hir).trans
      (congrArg (ChartFamily.Map.mk _) B.hom_id))
  have hg' : B'.arrow R g.point ≫ R.arrow B r.point = B'.arrow B S'.slice.point :=
    (B'.arrow_comp R B g.point r.point).symm.trans (congrArg (fun f ↦ B'.arrow B f.point) hg)
  have key := hS (t := R.obj) (B.arrow R i.point) (R.arrow B r.point) hir' hr
    (m ≫ B'.arrow R g.point) ((Category.assoc _ _ _).trans ((congrArg (m ≫ ·) hg').trans hm))
  have hj : S'.slice.point.map.hom (S'.coordinates.coord j) =
      ((chartFamilies H D.toTwoChartCurve).p.map S.slice).hom (S.coordinates.coord j) :=
    (congrArg S'.slice.point.map.hom (hc j).symm).trans
      (congrArg (fun f ↦ f.base.hom (S.coordinates.coord j)) hm)
  exact (congrArg g.point.map.hom (hc j).symm).trans
    ((congrArg (fun f ↦ f.hom (S.coordinates.coord j)) key).trans
      (congrArg i.point.map.hom hj.symm))

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {r : ℕ}
  {e : Module.Basis (Fin r) k (PointDerivation k H)} {d : Fin r → Fin r → H}
  (hd : ∀ j, adjointCoact k H (e j) = ∑ i, e i ⊗ₜ d i j)

/-- The number of deformations of a torsor. -/
abbrev deformationRank (d : Fin r → Fin r → H) (T : TwoChartTorsor H D.toTwoChartCurve k) : ℕ :=
  Module.finrank k (T.P.rows (fun i j ↦ antipode k (d j i)) ⧸ LinearMap.range (T.cech _ 0))

include hH hd

/-- Every square root of a line at a bundle has a smooth chart around it that is unramified, with as
many coordinates as the bundle has deformations. -/
theorem exists_sliceChart_root {Q : SquareRootPoint L} (B : Restriction D Q.point)
    {z : Q.point.algebra →ₐ[k] k} (hz : Function.Bijective z)
    {T : TwoChartTorsor H D.toTwoChartCurve k} (h : TwoChartTorsor.Hom z B.family T) :
    ∃ S : AffineSpaceChart (squareRootGerbe L) Q (deformationRank d T),
      (∀ i, S.weight i = 0) ∧ IsUnramifiedAt (X := squareRootGerbe L) S.slice := by
  obtain ⟨S, hS, hS'⟩ := exists_sliceChart_family hH hd T
  obtain ⟨m₀, hm₀⟩ := exists_hom_of_bijective (X := chartFamilies H D.toTwoChartCurve)
    (⟨CommAlgCat.ofHom z, h⟩ : B.obj ⟶ (⟨.of k k, T⟩ : ChartFamily H D.toTwoChartCurve)) hz
  obtain ⟨S', hw, h'⟩ := exists_unramifiedGerbeChart B (S.postcomp m₀ hm₀) (hS'.comp m₀ hm₀)
  exact ⟨S', fun i ↦ (congrFun hw i).trans (hS i), h'⟩

end SatakeTheory.CoarseFunctor
