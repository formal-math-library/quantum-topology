import Canon.ClassicalLanglands.BunDeformation
import Canon.LanglandsStatement.DetLine
import Canon.LanglandsStatement.ExponentialCrystal
import Canon.LanglandsStatement.ExtensionCharacter
import Canon.LanglandsStatement.HalfTwist
import Canon.LanglandsStatement.RhoTorsor
import Canon.LanglandsStatement.RootSection
import Canon.LanglandsStatement.TwistedCohomology

/-!
# Vacuum coefficients

A functor from half-twisted crystals on the stack of bundles to complexes is a vacuum coefficient
when it is de Rham cohomology on the stack of bundles with fixed torus bundle `ρ(ω)`, twisted by the
exponential crystal, for some choice of the data that this needs.  The parts of the proof on the
coarse functor speak of such functors alone.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.3.

## Main definitions

* `SatakeTheory.CoarseFunctor.IsVacuumCoefficient`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  ClassicalLanglands HopfAlgebra DerivedGeometry InfinityCat LanglandsStatement

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The functor `coeff` is a vacuum coefficient for the line `L`: it is twisted cohomology on the
stack of bundles with fixed torus bundle, for some torus bundle `ρ(ω)`, character, exponential
crystal, dimension and constant square root of `L`. -/
def IsVacuumCoefficient (P : Pinning k H Λ) (θ : X.left.Modules)
    {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
    (coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)) : Prop :=
  ∃ (F : SchemeTorsor P.toBorelTorus.torusGroup X)
    (χ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.affineLine k).toBasedCategory)
    (e : (Prestack.QCoh (ClassicalPrestack.affineLine k).deRham : SSet.{u + 1}) _⦋0⦌) (d : ℤ)
    (V : ModuleCat.{u} k) (_ : Module.Invertible k V)
    (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
        (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F))),
    IsRhoTorsor P.toBorelTorus θ F ∧ IsExtensionCharacter P F χ ∧ IsExponentialCrystal e ∧
      (BorelTorus.BunFixedTorus.toBase (P := P.toBorelTorus) (C := X)
        (F := F)).IsSmoothOfDimension d ∧
      IsTwistedCohomology ((halfTwisted L).ι ≫ Prestack.underlyingPullback
          (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i)))
        ((Prestack.underlyingPullback (ClassicalPrestack.deRhamMap χ)).app _ e) (2 * d) coeff

end SatakeTheory.CoarseFunctor

end
