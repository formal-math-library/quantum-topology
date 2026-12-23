import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.OpenCoordinate
import Canon.Lemmas.LanglandsTheory.CurveLine.Proofs.CoconnectiveFieldValues

/-!
# Arrows from the point of an affine scheme to smooth charts

The canonical crystal point of an affine scheme has a flat arrow to each smooth chart, so homology
that vanishes there vanishes at the charts.

## Main results

* `SatakeTheory.HeckeUnit.exists_flat_arrow_chart`
* `SatakeTheory.HeckeUnit.homologyVanishes_chart`
-/

universe u

open CategoryTheory Opposite Simplicial AlgebraicGeometry
open DerivedGeometry DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory.HeckeUnit

variable {k : Type u} [Field k] [CharZero k]

/-- A map of algebras with compatible points is an arrow of crystal points. -/
theorem exists_arrow_reductionPoint {G : CommAlgCat.{u} k ⥤ Type u} {O A : CommAlgCat.{u} k}
    {η₀ : G.obj O} (f : O ⟶ A) {x : G.obj ((CommAlgCat.nilradicalReduction k).obj A)}
    (h : G.map (f ≫ (CommAlgCat.toReduction k).app A) η₀ = x) :
    ∃ φ : reductionPoint η₀ ⟶ (⟨A, Functor.elementsMk G ((resolvedReduction k).obj A)
      (G.map ((resolvedReductionIso k).inv.app A) x), rfl⟩ :
        CrystalPoint (ClassicalPrestack.ofFunctor G)), φ.alg = f := by
  refine ⟨⟨f, CategoryOfElements.homMk _ _ ((resolvedReduction k).map f) ?_,
    ((Category.id_comp _).trans (Category.comp_id _)).symm⟩, rfl⟩
  change G.map ((resolvedReduction k).map f) (G.map _ η₀) = G.map _ x
  rw [← h, ← Functor.map_comp_apply, ← Functor.map_comp_apply]
  refine congrArg (fun g => G.map g η₀) ?_
  have h₁ := (resolvedReductionIso k).inv.naturality f
  have h₂ := (CommAlgCat.toReduction k).naturality f
  rw [Category.assoc, ← h₁, ← Category.assoc, ← h₂]
  rfl

variable {Y : Over (Spec (CommRingCat.of k))} {O : CommAlgCat.{u} k}
  (i : (algSpec (CommRingCat.of k)).obj (op O) ⟶ Y) [IsIso i]

/-- **The point of an affine scheme has a flat arrow to every smooth chart.** -/
theorem exists_flat_arrow_chart {c : ReductionPoint Y} (hs : Algebra.Smooth k c.1.obj)
    (hc : IsOpenImmersion c.2.left) :
    ∃ φ : reductionPoint (G := (Scheme.schemePoints (CommRingCat.of k)).obj Y) i ⟶
      (ofReductionPoint Y).obj c, φ.alg.hom.toRingHom.Flat := by
  have : IsReduced c.1.obj := Algebra.Smooth.isReduced_of_field k
  let π := (CommAlgCat.toReduction k).app c.1.obj
  have hπ : Function.Bijective π.hom :=
    ⟨(RingHom.injective_iff_ker_eq_bot (Ideal.Quotient.mk (nilradical c.1.obj))).2
      (Ideal.mk_ker.trans (nilradical_eq_zero c.1.obj)), Ideal.Quotient.mk_surjective⟩
  have : IsIso π := (ConcreteCategory.isIso_iff_bijective π).2 hπ
  obtain ⟨h, hh⟩ := (bijective_schemePoints_map i _).2 c.2
  obtain ⟨φ, hφ⟩ := exists_arrow_reductionPoint
    (G := (Scheme.schemePoints (CommRingCat.of k)).obj Y) (η₀ := i) (A := c.1.obj) (h ≫ inv π)
    (x := c.2)
    ((congrArg (fun g => ((Scheme.schemePoints (CommRingCat.of k)).obj Y).map g i)
      ((Category.assoc _ _ _).trans ((congrArg (h ≫ ·) (IsIso.inv_hom_id π)).trans
        (Category.comp_id h)))).trans hh)
  refine ⟨φ, ?_⟩
  rw [hφ]
  have hi : ((algSpec (CommRingCat.of k)).map h.op).left ≫ i.left = c.2.left :=
    congrArg CommaMorphism.left hh
  have : IsIso i.left := inferInstanceAs (IsIso ((Over.forget _).map i))
  have hopen : IsOpenImmersion ((algSpec (CommRingCat.of k)).map h.op).left := by
    rw [(IsIso.eq_comp_inv i.left).2 hi]
    infer_instance
  have hflat : h.hom.toRingHom.Flat :=
    (HasRingHomProperty.Spec_iff (P := @Flat) (φ := CommRingCat.ofHom h.hom.toRingHom)).1
      (inferInstance : Flat ((algSpec (CommRingCat.of k)).map h.op).left)
  exact RingHom.Flat.comp hflat (RingHom.Flat.of_bijective
    ((ConcreteCategory.isIso_iff_bijective (inv π)).1 inferInstance))

/-- Homology that vanishes at the point of an affine scheme vanishes at the smooth charts. -/
theorem homologyVanishes_chart {F : (Prestack.QCoh (schemePrestack Y).deRham : SSet.{u + 1}) _⦋0⦌}
    {n : ℤ} (h : ∀ a, ((valueTuple (schemePrestack Y).deRham F (dgPoint (reductionPoint
      (G := (Scheme.schemePoints (CommRingCat.of k)).obj Y) i))).obj
        a).toDGModule.HomologyVanishes n)
    {c : ReductionPoint Y} (hs : Algebra.Smooth k c.1.obj) (hc : IsOpenImmersion c.2.left) :
    ∀ a, ((valueTuple (schemePrestack Y).deRham F (dgPoint ((ofReductionPoint Y).obj c))).obj
      a).toDGModule.HomologyVanishes n := by
  obtain ⟨φ, hφ⟩ := exists_flat_arrow_chart i hs hc
  exact homologyVanishes_of_flatEdge F ((nerve.edgeMk φ).map (toDgPoints _))
    (R := resolvedObj k O) (S := resolvedObj k c.1.obj)
    (φ := resolutionMap ((degreeZeroAlgebras k).map φ.alg)) (isFlatMap_resolvedObj φ.alg hφ)
    (algebra_edgeMk φ) h

end SatakeTheory.HeckeUnit
