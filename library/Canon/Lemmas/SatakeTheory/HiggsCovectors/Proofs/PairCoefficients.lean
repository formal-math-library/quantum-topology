import Canon.Lemmas.CategoryTheory.Triangulated.ExactCoefficients
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularCharacter
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.NilpotentCrystals
import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.RationalCovectors
import Canon.Lemmas.SatakeTheory.TorusTorsors.CharacterPairs

/-!
# Coefficients of half-twisted crystals for characters with zeros

A torus bundle with maps from the lines of the simple roots to the canonical bundle gives a
character of the bundles with this torus bundle, once a trace on the first cohomology of the
canonical bundle is fixed, and so a coefficient of half-twisted crystals.

## Main definitions

* `LanglandsStatement.CharacterPair.IsCoefficient`: the coefficients of a pair.
* `LanglandsStatement.CharacterPair.HasCoefficient`: crystals with a coefficient in a degree.
* `LanglandsStatement.CharacterPair.IsMetBy`, `LanglandsStatement.CharacterPair.IsMet`: pairs that
  the characteristic variety of a crystal meets.
* `SatakeTheory.MainEquivalence.ShiftsCoefficients`: actions that twist coefficients.
* `SatakeTheory.MainEquivalence.IsFieldNilpotentCrystal`: nilpotent crystals over a field.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial ClassicalLanglands HopfAlgebra DerivedGeometry
  InfinityCat SSet DerivedGeometry.ClassicalPrestack SatakeTheory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence
open DerivedGeometry.Prestack (QCoh structureSheaf underlyingPullback isStableCategory_qcoh)

namespace LanglandsStatement.CharacterPair

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (w : CharacterPair P X) {L : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.Opens}
  (t : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k)

/-- The functor `coeff` is the coefficient of the pair `w`: the cohomology of the bundles with the
torus bundle of `w`, twisted by the character of `w`. It is shifted by the dimension, so that it is
in degree zero for the crystals in the heart that are transversal to the character. -/
def IsCoefficient (e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k)) : Prop :=
  ∃ (χ : (bunUnipotentStack P.toBorelTorus X w.torsor).toBasedCategory ⥤ᵇ
      (affineLine k).toBasedCategory) (d : ℤ) (V : ModuleCat.{u} k) (_ : Module.Invertible k V)
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X w.torsor) V).tensor
        (StackLine.constant (bunUnipotentStack P.toBorelTorus X w.torsor) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X w.torsor))),
    IsCharacterOn P w.map χ U₀ U₁ t ∧
      (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
        (F := w.torsor)).IsSmoothOfDimension d ∧
      IsTwistedCohomology ((halfTwisted L).ι ≫ underlyingPullback
          (deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X w.torsor) i)))
        ((underlyingPullback (deRhamMap χ)).app _ e) d coeff

/-- A half-twisted crystal has a coefficient of degree `n` for the pair `w`. -/
def HasCoefficient (e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) (M : HoHalfTwisted L)
    (n : ℤ) : Prop :=
  ∀ coeff : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (Prestack.point k), w.IsCoefficient t e coeff →
    ¬ Triangulated.NoMaps (C := StableHomotopy (isStableCategory_qcoh (Prestack.point k)))
      (hoObj (structureSheaf _))
      ((StableHomotopy.map (isStableCategory_halfTwisted L) _ coeff).obj M) n

variable [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {M : HoHalfTwisted L}

/-- The characteristic variety of a crystal on which a ring acts meets the pair `w`: some covector
over the constants is the differential of the character of `w` at some bundle. -/
def IsMetBy {K : Type u} [CommRing K] [IsNoetherianRing K] [Algebra k K]
    (α : K →ₐ[k] End ((onGerbe L).obj M)) : Prop :=
  ∃ (χ : (bunUnipotentStack P.toBorelTorus X w.torsor).toBasedCategory ⥤ᵇ
      (affineLine k).toBasedCategory) (V : ModuleCat.{u} k) (_ : Module.Invertible k V)
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X w.torsor) V).tensor
        (StackLine.constant (bunUnipotentStack P.toBorelTorus X w.torsor) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X w.torsor)))
    (x : (squareRootGerbe L).obj) (ξ : Covector x), IsCharacterOn P w.map χ U₀ U₁ t ∧
      IsConstantCovectorOf α ξ ∧ ξ.IsDifferentialAlong
        (rootSection (bunUnipotentToBunGroup P.toBorelTorus X w.torsor) i) χ

variable (M) in
/-- The characteristic variety of a nilpotent crystal meets the pair `w`. -/
def IsMet : Prop :=
  ∃ (K : Type u) (_ : CommRing K) (_ : IsNoetherianRing K) (_ : Algebra k K)
    (α : K →ₐ[k] End ((onGerbe L).obj M)),
    (∀ ⦃z : (squareRootGerbe L).obj⦄ (ξ : Covector z), IsCovectorOf α ξ → IsNilpotent ξ) ∧
      w.IsMetBy t α

end LanglandsStatement.CharacterPair

open LanglandsStatement LanglandsSpectral MonoidalCategory SatakeTheory.Tori
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : Pinning k H Λ)
  {BG : Prestack k} (η : classifyingPoints k Hd ⟶ BG.obj)
  {L : StackLine (bunStack X (hopfGroup k H))}
  (b : (QCoh (spreadPrestack X BG (Labels.{u} 0)) : SSet.{u + 1}) ⊗
    (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} 0)))
  {U₀ U₁ : X.left.Opens} (r : Γ(Scheme.canonicalBundle X.hom, U₀ ⊓ U₁) → k)
  (e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)

/-- The action of a representation at a point where a pair has no zeros is a twist of the
coefficients. -/
def ShiftsCoefficients (O : RepresentationSheaf X η) (l : Λ →+ ℤ) : Prop :=
  ∀ (p : testScheme (.of k k) ⟶ X) (w w' : CharacterPair P X),
    w.IsRegularAt (p.left (IsLocalRing.closedPoint k)) → w.IsTwist w' (-Finsupp.single p l) →
      ∀ M n, w.HasCoefficient r e ((representationActions η b (fun _ => p) O).obj M) n ↔
        w'.HasCoefficient r e M n

/-- A half-twisted crystal on which a field acts so that its covectors over this field are
nilpotent. -/
def IsFieldNilpotentCrystal [Algebra.FiniteType k H]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    (M : HoHalfTwisted L) : Prop :=
  ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (α : K →ₐ[k] End ((onGerbe L).obj M)),
    ∀ ⦃y : (squareRootGerbe L).obj⦄ (ξ : Covector y), IsCovectorOf α ξ → IsNilpotent ξ

end SatakeTheory.MainEquivalence

end
