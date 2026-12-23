import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothDegrees
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.VersalCovectors
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.HalfTwistedTStructure
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.NilpotentCrystals

/-!
# Degrees of integrals of half-twisted crystals along the curve

Pullback of half-twisted crystals to the product with the curve keeps the degrees that are read on
charts, since the projection is smooth.  So its left adjoint, the integral along the curve, keeps
upper bounds.

## Main results

* `SatakeTheory.MainEquivalence.isFormallySmooth_fst`: the projection.
* `SatakeTheory.MainEquivalence.exists_tStructure_curve`: the t-structure of crystals on the product.
* `SatakeTheory.MainEquivalence.le_of_isUniversalArrowTo`: integrals are right exact.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits ClassicalLanglands LanglandsStatement DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
  SatakeTheory.HeckeSlices SatakeTheory.Transforms Triangulated
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} {L : StackLine (bunStack X (hopfGroup k H))}

/-- **The projection from the product with a smooth curve** is formally smooth. -/
theorem isFormallySmooth_fst [AlgebraicGeometry.Smooth X.hom] [IsSeparated X.hom] :
    IsFormallySmooth (fiberProductFst (squareRootGerbe L).toFinal
      (pointsStack X (Labels.{u} 0)).toFinal) := by
  intro w₀ e p hp
  obtain ⟨e₀, x₀, rfl⟩ := exists_eq_tuplePoint w₀
  change e ⟶ e₀ at p
  let φ := BunPoint.Hom.map ((squareRootGerbeProj L).map p)
  obtain ⟨l, hl, hl'⟩ := Smooth.exists_lift_of_surjective X.hom
    (CommRingCat.ofHom φ.hom.toRingHom) hp.1
    ⟨2, (pow_two _).trans (le_bot_iff.1 (Ideal.mul_le.2 fun x hx y hy => hp.2 x y hx hy))⟩
    x₀.left (specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e))).hom
    ((Over.w x₀).trans (Over.w (algHomEquivSpec φ.hom)).symm)
  exact ⟨HeckeSlices.tuplePoint e (Over.homMk l hl'), tupleHom p (Over.OverMorphism.ext hl),
    Iso.refl _, Category.id_comp _⟩

section Degrees

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **The t-structure of crystals on bundles with a root and a point of the curve**, read on
charts. -/
theorem exists_tStructure_curve (hH : HopfAlgebra.IsReductive k H)
    (L : StackLine (bunStack X (hopfGroup k H))) :
    ∃ t : TStructure (StableHomotopy (isStableCategory_qcoh
        ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham)), ∀ n F,
      (t.le n F ↔ ∀ (w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj)
        [Algebra.Smooth k (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj w)],
        ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).HasInfinitesimalLifting w →
          ∀ m > n, IsZero ((chartCohomology w m).obj F)) ∧
      (t.ge n F ↔ ∀ (w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj)
        [Algebra.Smooth k (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj w)],
        ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).HasInfinitesimalLifting w →
          ∀ m < n, IsZero ((chartCohomology w m).obj F)) := by
  have : Algebra.Smooth k H := HopfAlgebra.smooth_of_finiteType_of_charZero k H
  let Y := (squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))
  let Λ := {w : Y.obj // Algebra.Smooth k (Y.p.obj w) ∧ Y.HasInfinitesimalLifting w}
  have (l : Λ) : Algebra.Smooth k (Y.p.obj l.1) := l.2.1
  refine exists_tStructure_chartCohomology (Subtype.val : Λ → Y.obj) (fun x _ p => ?_)
    hasFibreProducts_tuples fun l => l.2.2
  obtain ⟨e, q, rfl⟩ := exists_eq_tuplePoint x
  obtain ⟨V, s, hV, hs, c, w, m, n, hc, -, hc', hm, hp, hw⟩ := exists_isVersal hH 0 e q p
  exact ⟨⟨HeckeSlices.tuplePoint c.point c.position, hc', hc.hasInfinitesimalLifting⟩,
    HeckeSlices.tuplePoint w _, tupleHom m rfl, ⟨tupleHom n hw.symm⟩, hm, hp⟩

/-- **Integrals are right exact**: a half-twisted crystal with a universal arrow from a crystal with
a point of the curve is in degrees at most `m` if the latter is so on charts. -/
theorem le_of_isUniversalArrowTo (hH : HopfAlgebra.IsReductive k H)
    {s : TStructure (HoHalfTwisted L)} (hs : IsChartTStructure s)
    {V : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0))} {T : HoHalfTwisted L}
    {ξ : V ⟶ (hoHalfTwistedFst L _).obj T}
    (hξ : (hoHalfTwistedFst L _).IsUniversalArrowTo ξ) {m : ℤ}
    (hV : ∀ (w : ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).obj)
      [Algebra.Smooth k (((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).p.obj w)],
      ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).HasInfinitesimalLifting w →
        ∀ i > m, IsZero ((chartCohomology w i).obj ((onGerbeProd L _).obj V))) : s.le m T := by
  obtain ⟨t, ht⟩ := exists_tStructure_curve hH L
  have : AlgebraicGeometry.Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  have := (isStableCategory_qcoh
    ((squareRootGerbe L).prod (pointsStack X (Labels.{u} 0))).deRham).quasicategory
  obtain ⟨_, _⟩ : (onGerbeProd L (pointsStack X (Labels.{u} 0))).Full ∧
      (onGerbeProd L (pointsStack X (Labels.{u} 0))).Faithful :=
    OneLabel.full_faithful_fullSubcomplex_ι _
  refine ((s.isLE_iff_orthogonal m (m + 1) rfl T).2 fun Z f hZ => (hξ Z).1 ?_).le
  have h₁ : t.IsLE ((onGerbeProd L _).obj V) m := ⟨(ht m _).1.2 hV⟩
  have h₂ : t.IsGE ((onGerbeProd L _).obj ((hoHalfTwistedFst L _).obj Z)) (m + 1) :=
    ⟨(ht _ _).2.2 fun w _ hw i hi => isZero_chartCohomology_map_of_isFormallySmooth
      isFormallySmooth_fst (fun b _ hb => (hs _ _).2.1 hZ.ge b hb i hi) w hw⟩
  exact (onGerbeProd L _).map_injective ((t.zero _ m (m + 1) (by lia)).trans
    (t.zero _ m (m + 1) (by lia)).symm)

end Degrees

end SatakeTheory.MainEquivalence

end
