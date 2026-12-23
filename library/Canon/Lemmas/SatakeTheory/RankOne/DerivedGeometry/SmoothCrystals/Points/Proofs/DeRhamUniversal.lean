import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.SmoothCrystals.Points.Restriction
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.Proofs.DeRhamFinitePoints

/-!
# De Rham prestacks of schemes receive their points of finite type universally

Universality of the points over given algebras passes along an equivalence of prestacks.  If `η`
exhibits the points of a scheme `X` on ordinary algebras as those of `Y`, the de Rham prestack of
`Y` is equivalent to that of the functor of points of `X`, so for `X` separated and locally of
finite type it receives universally its points over algebras of finite type.

## Main results

* `DerivedGeometry.Prestack.isUniversalMapTo_restrictedPoints_of_equivalence`;
* `DerivedGeometry.ReductionPoint.isUniversalMapTo_restrictedPoints_deRham`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  AlgebraicGeometry

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

namespace Prestack

open _root_.DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {D D' : Prestack k} {N : SSet.{u + 1}}

/-- **Universality of restricted points passes along equivalences of prestacks.** -/
theorem isUniversalMapTo_restrictedPoints_of_equivalence [Quasicategory N]
    {i : N ⟶ animatedAlgebras k} (ψ : D.points ⟶ D'.points) (hψ : InfinityCat.IsEquivalence ψ)
    (w : ψ ≫ D'.proj = D.proj)
    (hU : IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (restrictedPoints.point D i) (restrictedPoints.point_proj D i) :
        Over.mk (restrictedPoints.base D i ≫ i) ⟶ Over.mk D.proj)) :
    IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (restrictedPoints.point D' i) (restrictedPoints.point_proj D' i) :
        Over.mk (restrictedPoints.base D' i ≫ i) ⟶ Over.mk D'.proj) := by
  have := animatedAlgebras.quasicategory k
  have hD : leftFibrations D.proj := D.property
  have hD' : leftFibrations D'.proj := D'.property
  have := hD.innerFibration
  have := hD'.innerFibration
  have h₀ : IsPullback (restrictedPoints.point D i) (restrictedPoints.base D i) D.proj i :=
    isPullback_fibreProduct _ _
  have h₁ : IsPullback (restrictedPoints.point D' i) (restrictedPoints.base D' i) D'.proj i :=
    isPullback_fibreProduct _ _
  let ψ' := h₁.lift (restrictedPoints.point D i ≫ ψ) (restrictedPoints.base D i)
    (by rw [Category.assoc, w, restrictedPoints.point_proj])
  have hψ' : InfinityCat.IsEquivalence ψ' :=
    (hψ.isEquivalenceOver hD.isCoCartesianFibration hD'.isCoCartesianFibration w)
      |>.isEquivalence_baseChange h₀ h₁ (h₁.lift_fst _ _ _) (h₁.lift_snd _ _ _)
  refine ⟨hD', trivial, fun G hG _ => (isLocalAlong_iff_isEquivalence_precomp _ _).2 ?_⟩
  have h := (hψ.precomp w hG).comp
    ((isLocalAlong_iff_isEquivalence_precomp _ _).1 (hU.2.2 G hG trivial))
  rw [mapOver.precomp_precomp] at h
  have e : restrictedPoints.point D i ≫ ψ = ψ' ≫ restrictedPoints.point D' i :=
    (h₁.lift_fst _ _ _).symm
  have w' : ψ' ≫ restrictedPoints.base D' i ≫ i = restrictedPoints.base D i ≫ i := by
    rw [← Category.assoc, h₁.lift_snd]
  refine (hψ'.precomp w' hG).of_comp_right ?_
  rw [mapOver.precomp_precomp]
  have aux : ∀ (a b : (restrictedPoints D i : SSet.{u + 1}) ⟶ D'.points) (_ : a = b)
      (ha : a ≫ D'.proj = restrictedPoints.base D i ≫ i)
      (hb : b ≫ D'.proj = restrictedPoints.base D i ≫ i),
      InfinityCat.IsEquivalence (mapOver.precomp a ha G.hom) →
        InfinityCat.IsEquivalence (mapOver.precomp b hb G.hom) := by
    rintro a _ rfl _ _ hh
    exact hh
  exact aux _ _ e _ _ h

end Prestack

namespace ReductionPoint

open SatakeTheory.RankOne.DerivedGeometry.DeRhamLine (finiteTypeEmbedding)

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- **The de Rham prestack of a scheme sees its points of finite type.** -/
theorem isUniversalMapTo_restrictedPoints_deRham [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {Y : Prestack k}
    (η : (schemeOrdinaryPoints k).obj X ⟶ Y.obj)
    (hη : InfinityCat.IsEquivalence (schemeOnClassicalPoints η)) :
    IsUniversalMapTo (B := animatedAlgebras k) ⊤
      (Over.homMk (Prestack.restrictedPoints.point (Prestack.deRham Y) (finiteTypeEmbedding k))
          (Prestack.restrictedPoints.point_proj _ _) :
        Over.mk (Prestack.restrictedPoints.base (Prestack.deRham Y) (finiteTypeEmbedding k) ≫
            finiteTypeEmbedding k) ⟶ Over.mk (Prestack.deRham Y).proj) := by
  have := animatedAlgebras.quasicategory k
  let N := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)
  have hp : leftFibrations N.pointsProjection := N.leftFibrations_pointsProjection
  have hq := ClosedSupport.leftFibrations_classicalPointsAlgebra Y
  have := hp.innerFibration
  have := hq.innerFibration
  have he : IsEquivalenceOver N.pointsProjection (classicalPointsAlgebra Y.obj)
      (schemeOnClassicalPoints η) :=
    hη.isEquivalenceOver hp.isCoCartesianFibration hq.isCoCartesianFibration rfl
  have hY := ClosedSupport.isPullback_deRhamClassicalPoint Y
  have hX : IsPullback
      ((fibreProduct N.pointsProjection (animatedAlgebras.reducedPiZero k)).ι ≫ fst _ _)
      N.deRham.proj N.pointsProjection (animatedAlgebras.reducedPiZero k) :=
    isPullback_fibreProduct _ _
  let ψ := hY.lift (_ ≫ schemeOnClassicalPoints η) N.deRham.proj
    ((Category.assoc _ _ _).trans hX.w)
  have hψ : InfinityCat.IsEquivalence ψ :=
    he.isEquivalence_baseChange hX hY (hY.lift_fst _ _ _) (hY.lift_snd _ _ _)
  exact Prestack.isUniversalMapTo_restrictedPoints_of_equivalence ψ hψ (hY.lift_snd _ _ _)
    (LanglandsStatement.isUniversalMapTo_restrictedPoints_schemeDeRham hT X)

end ReductionPoint

end SatakeTheory.RankOne.DerivedGeometry

end
