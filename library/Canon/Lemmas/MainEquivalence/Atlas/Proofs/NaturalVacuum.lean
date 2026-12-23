import Canon.Lemmas.MainEquivalence.Atlas.Proofs.NaturalCohomology
import Canon.Lemmas.MainEquivalence.Atlas.Proofs.VacuumAtlas
import Canon.Lemmas.MainEquivalence.Vacuum.Proofs.FiniteCoefficients

/-!
# The vacuum coefficient along a free atlas, naturally

Maps to the vacuum coefficient of a half-twisted crystal are the homology of a coefficient of its
complex at a smooth point whose restriction is a free atlas of the stack of bundles with a fixed
torus bundle. This is natural in the crystal.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.exists_coefficientHomology_equiv`: inverse images of crystals.
* `SatakeTheory.MainEquivalence.exists_vacuum_addEquiv`: half-twisted crystals.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat LanglandsStatement Opposite SSet
  Simplicial
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)

namespace SatakeTheory.CoarseFunctor.Joint

open DerivedGeometry.Prestack (QCoh underlyingPullback point)

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {Y Y' : ClassicalPrestack k} {χ : Y.toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  {a₀ : Y.obj} [Algebra.Smooth k (Y.p.obj a₀)]
  (ha : MainEquivalence.IsFreeAtlas Y.p a₀)
  (hN : ∀ R : CommAlgCat.{u} k, EssentiallySmall.{u} (Y.p.Fiber R))
  (hpath : ∀ (S : (DGAlgebra k) _⦋0⦌) (y : (nerve Y.obj : SSet.{u + 1}) _⦋0⦌),
    Y.pointsProjection.app _ y = nerveEquiv.symm (ReducedPoints.sliceTarget S) →
      IsContractible (Eventual.conePoints Y.pointsProjection
        (nerveCocone (ReducedPoints.indexForgetCocone (ReducedPoints.sliceTarget S))) y))
  {Z : SSet.{u + 1}} (hZ : IsStableCategory Z) {W : Z ⟶ QCoh Y'.deRham} {c : Z ⟶ QCoh (point k)}
  {n : ℤ} (G : Y.toBasedCategory ⥤ᵇ Y'.toBasedCategory)
  (hc : IsTwistedCohomology (W ≫ underlyingPullback (deRhamMap G))
    ((underlyingPullback (deRhamMap χ)).app _ e) n c)

include he ha hN hpath hc in
/-- **Twisted cohomology of inverse images** is the homology of a coefficient on an atlas,
naturally. -/
theorem exists_coefficientHomology_equiv {v : Y'.obj} [Algebra.Smooth k (Y'.p.obj v)]
    (g : v ⟶ G.obj a₀) {φ : Y'.p.obj v ⟶ Y.p.obj a₀} [hφ : Y'.p.IsHomLift φ g] :
    ∃ θ : ∀ N : StableHomotopy hZ, (unitObject (point k) ⟶
        (StableHomotopy.map hZ (isStableCategory_qcoh (point k)) c).obj N) ≃+
      (coefficientHomology φ.hom (lineValue χ a₀) n).obj ((chartComplex v).obj
          ((StableHomotopy.map hZ (isStableCategory_qcoh Y'.deRham) W).obj N)),
      ∀ {N N' : StableHomotopy hZ} (f : N ⟶ N') (x), θ N' (x ≫
        (StableHomotopy.map hZ (isStableCategory_qcoh (point k)) c).map f) =
          (coefficientHomology φ.hom (lineValue χ a₀) n).map ((chartComplex v).map
            ((StableHomotopy.map hZ (isStableCategory_qcoh Y'.deRham) W).map f)) (θ N x) := by
  refine exists_natural_addEquiv_of_iso (S := StableHomotopy.map hZ (isStableCategory_qcoh Y.deRham)
    (W ≫ underlyingPullback (deRhamMap G)) ⋙ coefficient a₀ (Algebra.ofId k _) (lineValue χ a₀) ⋙
      DerivedCategory.homologyFunctor _ n ⋙ forget₂ _ AddCommGrpCat.{u})
    (S' := StableHomotopy.map hZ (isStableCategory_qcoh Y'.deRham) W ⋙ chartComplex v ⋙
      coefficientHomology φ.hom (lineValue χ a₀) n)
    (exists_twistedCohomology_equiv he ha hN hpath hZ hc) ?_
  obtain ⟨j⟩ := nonempty_hoPull_chartComplex_iso G g (φ := φ)
  let W' := StableHomotopy.map hZ (isStableCategory_qcoh Y'.deRham) W
  let T := exponentialTwist (k := k) (lineValue χ a₀) ⋙ directImage (Algebra.ofId k _) ⋙
    DerivedCategory.homologyFunctor _ n ⋙ forget₂ _ AddCommGrpCat.{u}
  exact ⟨Functor.isoWhiskerRight (eqToIso (StableHomotopy.map_comp _ _)) (chartComplex a₀ ⋙ T) ≪≫
    Functor.isoWhiskerLeft W' (Functor.isoWhiskerRight j T)⟩

end SatakeTheory.CoarseFunctor.Joint

open ClassicalLanglands MainEquivalence SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k (A := H))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {P : HopfAlgebra.Pinning k H Λ} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {M : ModuleCat.{u} k} [Module.Invertible k M]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) M))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory}
  {e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} {δ : ℤ}
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  (he : IsExponentialCrystal e)
  (hcoeff : IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback
    (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
      ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e) (2 * δ) coeff)
  {a : BunUnipotentPoint P.toBorelTorus X F}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot i a))]
  (ha : IsFreeAtlas (bunUnipotentStack P.toBorelTorus X F).p a)

include hG he hcoeff ha in
/-- **The vacuum coefficient along an atlas**, naturally in the crystal. -/
theorem exists_vacuum_addEquiv {v : (squareRootGerbe L).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj v)] (g : v ⟶ unipotentRoot i a)
    {ψ : (squareRootGerbe L).p.obj (unipotentRoot i a)} (hψ : lineValue χ a = ψ) :
    ∃ φ : ∀ N : StableHomotopy (isStableCategory_halfTwisted L), (unitObject (Prestack.point k) ⟶
        (StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) coeff).obj
          N) ≃+ (coefficientHomology ((squareRootGerbe L).p.map g).hom ψ (2 * δ)).obj
            ((chartComplex v).obj ((ofHalfTwisted L).obj N)),
      ∀ {N N'} (f : N ⟶ N') (x), φ N' (x ≫ (StableHomotopy.map (isStableCategory_halfTwisted L)
        (isStableCategory_qcoh _) coeff).map f) =
          (coefficientHomology ((squareRootGerbe L).p.map g).hom ψ (2 * δ)).map
            ((chartComplex v).map ((ofHalfTwisted L).map f)) (φ N x) := by
  subst hψ
  have h := bunUnipotent_points_small_contractible hG P.toBorelTorus X F
  have : Algebra.Smooth k ((bunUnipotentStack P.toBorelTorus X F).p.obj a) :=
    ‹Algebra.Smooth k ((squareRootGerbe L).p.obj (unipotentRoot i a))›
  exact exists_coefficientHomology_equiv (Y := bunUnipotentStack P.toBorelTorus X F)
    (Y' := squareRootGerbe L) he ha h.1 h.2 (isStableCategory_halfTwisted L)
    (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i) hcoeff g
    (φ := (squareRootGerbe L).p.map g) (hφ := inferInstanceAs
      ((squareRootGerbe L).p.IsHomLift ((squareRootGerbe L).p.map g) g))

end SatakeTheory.MainEquivalence

end
