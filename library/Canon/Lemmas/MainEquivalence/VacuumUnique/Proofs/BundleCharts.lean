import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.AtlasMaps
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.Coefficient
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.UniversalRoots
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.VacuumCharts

/-!
# Vacuum coefficients on atlases

The vacuum coefficient of half-twisted crystals is maps from an invertible sheaf on any free atlas
of the stack of bundles with torus bundle `ρ(ω)`.  This sheaf has a universal arrow to inverse
images of crystals on the gerbe of roots.

## Main definitions

* `MainEquivalence.VacuumUnique.bundleRoot`: the root of the determinant line at a bundle.

## Main results

* `MainEquivalence.VacuumUnique.isMapsAlong_bundleRoot`: the coefficient.
* `MainEquivalence.VacuumUnique.exists_chartSheaf`: universal arrows.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet AlgebraicGeometry InfinityCat ClassicalLanglands
  HopfAlgebra DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh underlyingPullback structureSheaf toPoint point sheafPullback)
open DerivedGeometry.ReductionPoint (schemePointsPrestack)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Frame SatakeTheory.MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver BorelTorus.isMonHom_algHomEquivSpec

namespace MainEquivalence.VacuumUnique

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ} (hH : IsReductive k H)
  {L : StackLine (bunStack X (hopfGroup k H))} {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {V : ModuleCat.{u} k} [Module.Invertible k V]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))

/-- The root of the line at a bundle with fixed torus bundle. -/
abbrev bundleRoot (a : BunUnipotentPoint P.toBorelTorus X F) : SquareRootPoint L :=
  (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a

/-- A function on bundles with fixed torus bundle, at one of them. -/
abbrev bundleFunction (a : BunUnipotentPoint P.toBorelTorus X F)
    (χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (affineLine k).toBasedCategory) :
    (rootSpace (bundleRoot i a)).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory :=
  (pointFunctor (bunUnipotentStack P.toBorelTorus X F)
    (𝟙 (pointSpec (X := bunUnipotentStack P.toBorelTorus X F) a))).comp χ

variable {a : BunUnipotentPoint P.toBorelTorus X F}
  (ha : IsFreeAtlas (bunUnipotentStack P.toBorelTorus X F).p a)
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  {χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {d : ℤ} {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (point k)}
  (hc : IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback
    (deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
      ((underlyingPullback (deRhamMap χ)).app _ e) d coeff)
  {n : ℕ} (σ : MvPolynomial (Fin n) k ≃ₐ[k] a.borel.algebra)

include hH ha he hc σ

/-- **A vacuum coefficient is maps from a sheaf on an atlas.** -/
theorem isMapsAlong_bundleRoot {y : (QCoh (rootSpace (bundleRoot i a)).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsShiftedInverse ((underlyingPullback (deRhamMap (bundleFunction i a χ))).app _ e) d y) :
    IsMapsAlong (toPoint (rootSpace (bundleRoot i a)).deRham) y
      ((halfTwisted L).ι ≫ underlyingPullback (deRhamMap (rootMap (bundleRoot i a)))) coeff := by
  let N := bunUnipotentStack P.toBorelTorus X F
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (N.p.obj a) := Algebra.Smooth.of_equiv σ
  obtain ⟨x', hx⟩ := he.1.exists_isTensorWith_pullback (deRhamMap χ)
  refine isMapsAlong_of_isFreeAtlas (hasSmallFillers_bunUnipotentStack hH F) ha hx hc
    ((congrArg (fun t => IsShiftedInverse t d y) (pullback_twist χ
      (pointFunctor N (𝟙 (pointSpec (X := N) a))) e)).mpr hy) ?_
  let f : (algSpec (CommRingCat.of k)).obj (op ((squareRootGerbe L).p.obj (bundleRoot i a))) ⟶
    pointSpec (X := N) a := 𝟙 (pointSpec (X := squareRootGerbe L) (bundleRoot i a))
  have : IsIso f := IsIso.id (pointSpec (X := squareRootGerbe L) (bundleRoot i a))
  rw [Category.assoc]
  exact (areNaturallyEquivalent_pointFunctor_comp (a := a)
    (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)
    (𝟙 (pointSpec (X := N) a)) f
    ((Category.comp_id _).trans (CategoryTheory.Functor.map_id _ _))).comp_left _

omit ha hc in
/-- **A sheaf on an atlas** with a universal arrow to inverse images of crystals. -/
theorem exists_chartSheaf :
    ∃ (y y' : (QCoh (rootSpace (bundleRoot i a)).deRham : SSet.{u + 1}) _⦋0⦌)
    (B : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
    (η : hoObj y ⟶ (sheafPullback (deRhamMap (rootMap (bundleRoot i a)))).obj (hoObj B)),
    IsShiftedInverse ((underlyingPullback (deRhamMap (bundleFunction i a χ))).app _ e) d y ∧
    IsTensorWith y' (SSet.const y : Δ[0] ⟶ QCoh (rootSpace (bundleRoot i a)).deRham)
      (SSet.const (structureSheaf (rootSpace (bundleRoot i a)).deRham)) ∧
    (sheafPullback (deRhamMap (rootMap (bundleRoot i a)))).IsUniversalArrowTo η := by
  have : Algebra.Smooth k (MvPolynomial (Fin n) k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k ((squareRootGerbe L).p.obj (bundleRoot i a)) := Algebra.Smooth.of_equiv σ
  obtain ⟨x', hx⟩ := he.1.exists_isTensorWith_pullback (deRhamMap (bundleFunction i a χ))
  obtain ⟨w, hw⟩ := exists_isShift_of_isStableCategory (Prestack.isStableCategory_qcoh (point k))
    (-d) (structureSheaf (point k))
  obtain ⟨y, hy⟩ := exists_isTensorWith_const ((underlyingPullback (toPoint _)).app _ w) x'
  obtain ⟨B, η, hη⟩ := exists_isUniversalArrowTo_roots hH (rootMap (bundleRoot i a)) he _ hx hw hy
  have hs := isShiftedInverse_of_isTensorWith hx (isShift_pullback_structureSheaf _ hw) hy
  obtain ⟨y', hy'⟩ := hs.exists_inverse
  exact ⟨y, y', B, η, hs, hy', hη⟩

end MainEquivalence.VacuumUnique

end
