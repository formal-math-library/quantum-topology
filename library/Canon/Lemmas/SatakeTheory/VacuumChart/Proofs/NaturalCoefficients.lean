import Canon.Lemmas.CategoryTheory.SameArrows
import Canon.Lemmas.SatakeTheory.VacuumChart.Proofs.CoefficientMaps

/-!
# Coefficients are arrows on an atlas, naturally

The coefficient of half-twisted crystals on the bundles with fixed torus bundle, twisted by an
exponential crystal, has the arrows out of the unit that their restrictions to an atlas have out of
the inverse exponential crystal, naturally in the crystal.

## Main results

* `SatakeTheory.CoarseFunctor.exists_haveSameArrows_untwist`: twisted cohomology as arrows.
* `SatakeTheory.CoarseFunctor.exists_haveSameArrows_coefficient`: coefficients on an atlas.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra DerivedGeometry
  DerivedGeometry.ClassicalPrestack LanglandsStatement Simplicial SSet BunUnipotent InfinityCat
open DerivedGeometry.Prestack (QCoh structureSheaf underlyingPullback isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Frame (pointRestriction)

namespace SatakeTheory.CoarseFunctor

/-- **Twisted cohomology is arrows from the untwisted sheaf**, naturally. -/
theorem exists_haveSameArrows_untwist {k : Type u} [Field k] [CharZero k] {N : ClassicalPrestack k}
    (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (N.p.Fiber R))
    (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve N.obj : SSet.{u + 1}) _⦋0⦌),
      N.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
        IsContractible (Eventual.conePoints N.pointsProjection
          (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y))
    {Y : SSet.{u + 1}} (hY : IsStableCategory Y) {Q : Y ⟶ QCoh N.deRham}
    {x x' : (QCoh N.deRham : SSet.{u + 1}) _⦋0⦌} {m : ℤ}
    (hx : IsTensorWith x' (SSet.const x : Δ[0] ⟶ QCoh N.deRham)
      (SSet.const (structureSheaf N.deRham)))
    {c : Y ⟶ QCoh (Prestack.point k)} (hc : IsTwistedCohomology Q x m c) :
    ∃ (w : (QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌)
      (y : (QCoh N.deRham : SSet.{u + 1}) _⦋0⦌),
      IsShift (QCoh (Prestack.point k) : SSet.{u + 1}) (-m) (structureSheaf (Prestack.point k)) w ∧
        IsTensorWith x' (SSet.const ((underlyingPullback (Prestack.toPoint N.deRham)).app _ w) :
          Δ[0] ⟶ QCoh N.deRham) (SSet.const y) ∧
        HaveSameArrows (StableHomotopy.map hY (isStableCategory_qcoh (Prestack.point k)) c)
          (unitObject (Prestack.point k)) (StableHomotopy.map hY (isStableCategory_qcoh _) Q)
            (hoObj y) := by
  obtain ⟨w, y, hw, hy, Ψ, G, adj, ⟨j⟩, hc⟩ := exists_untwist_adjunction hN hpath hx hc
  obtain ⟨t⟩ := StableHomotopy.nonempty_iso (hC := hY) (hD := isStableCategory_qcoh _) hc
  let K := StableHomotopy.map hY (isStableCategory_qcoh N.deRham) Q
  have h₀ : HaveSameArrows (StableHomotopy.map hY (isStableCategory_qcoh (Prestack.point k)) c)
      (unitObject (Prestack.point k)) (K ⋙ HoCat.functor G)
        (hoObj (structureSheaf (Prestack.point k))) :=
    .of_iso (t ≪≫ eqToIso (StableHomotopy.map_comp _ G.hom)) (Iso.refl _)
  exact ⟨w, y, hw, hy, h₀.trans ((HaveSameArrows.of_adjunction adj.homotopyCategoryAdjunction K
    _).symm.trans (.of_iso (Iso.refl K) j))⟩

variable {k H Λ : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (hG : IsReductive k H) {P : BorelTorus k H Λ} {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {F : SchemeTorsor P.torusGroup X} {Y : ClassicalPrestack k}
  {L : StackLine Y} (f : (bunUnipotentStack P X F).deRham ⟶ (squareRootGerbe L).deRham)
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  (ψ : (bunUnipotentStack P X F).deRham ⟶ (affineLine k).deRham) {m : ℤ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)}
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback f)
    ((underlyingPullback ψ).app _ e) m coeff)
  {N n : ℕ} {a₀ : BunUnipotentPoint P X F}
  (i : (bunUnipotentStack P X F).p.obj a₀ ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))
  (ha₀ : ∀ a : BunUnipotentPoint P X F, ∃ (b : BunUnipotentPoint P X F) (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b)
    (x : Fin N → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
      ∀ {y : BunUnipotentPoint P X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
        ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)

include hG he hcoeff i ha₀

/-- **Coefficients are arrows on an atlas**, naturally in the crystal. -/
theorem exists_haveSameArrows_coefficient :
    ∃ x : (QCoh (bunUnipotentStack P X F).deRham : SSet.{u + 1}) _⦋0⦌,
      IsTensorWith x (SSet.const ((underlyingPullback ψ).app _ e) :
        Δ[0] ⟶ QCoh (bunUnipotentStack P X F).deRham)
          (SSet.const (structureSheaf (bunUnipotentStack P X F).deRham)) ∧
      HaveSameArrows (StableHomotopy.map (isStableCategory_halfTwisted L)
          (isStableCategory_qcoh (Prestack.point k)) coeff) (unitObject (Prestack.point k))
        (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _)
            (halfTwisted L).ι ⋙
          StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
            (underlyingPullback f) ⋙
          StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
            (pointRestriction (bunUnipotentStack P X F) a₀))
        (((StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
          (pointRestriction (bunUnipotentStack P X F) a₀)).obj (hoObj x))⟦-m⟧) := by
  obtain ⟨hN, hpath⟩ := bunUnipotent_points_small_contractible hG P X F
  obtain ⟨x, hx⟩ := he.1.exists_isTensorWith_pullback ψ
  obtain ⟨w, y, hw, hy, h₁⟩ := exists_haveSameArrows_untwist hN hpath
    (isStableCategory_halfTwisted L) hx hcoeff
  have hS := fun W : Prestack k => isStableCategory_qcoh W
  have := fun W : Prestack k => (hS W).quasicategory
  refine ⟨x, hx, ?_⟩
  let r := pointRestriction (bunUnipotentStack P X F) a₀
  let R := StableHomotopy.map (hS _) (hS _) r
  let K := StableHomotopy.map (isStableCategory_halfTwisted L) (hS _)
    ((halfTwisted L).ι ≫ underlyingPullback f)
  let a : (R.obj (hoObj x))⟦-m⟧ ≅ R.obj (hoObj y) :=
    let _ := suspensionHasShift (hS (schemeDeRham (pointSpec (X := bunUnipotentStack P X F) a₀)))
    ((isShift_iff (suspensionShiftIso (hS _)) (hS _) (-m) _ _).1
      (he.1.untwisted_pullback _ ψ hx hw hy).1).some
  have h₂ : HaveSameArrows K (hoObj y) (K ⋙ R) (R.obj (hoObj y)) :=
    ⟨fun M => Equiv.ofBijective _ (MappingClass.bijective_map_of_isHomotopyEquivalence r
      (Prestack.isHomotopyEquivalence_mapSpaceMap_of_isDualisable _
        (isHomotopyEquivalence_pointRestriction i ha₀) (isDualisable_untwist hx hw hy)
          (K.obj M).as.as)), fun _ _ g φ => R.map_comp φ (K.map g)⟩
  have h₃ : K ⋙ R = StableHomotopy.map (isStableCategory_halfTwisted L) (hS _) (halfTwisted L).ι ⋙
      StableHomotopy.map (hS _) (hS _) (underlyingPullback f) ⋙ R :=
    (congrArg (· ⋙ R) (StableHomotopy.map_comp (halfTwisted L).ι (underlyingPullback f))).trans
      (Functor.assoc _ _ _)
  have h₄ := HaveSameArrows.of_iso (eqToIso h₃) a.symm
  exact h₁.trans (h₂.trans h₄)

end SatakeTheory.CoarseFunctor

end
