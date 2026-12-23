import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeFunctor
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartSteps
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.SeparateClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.IdentifiedLabels
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.JetPoints

/-!
# The values of a colour where its labels collide

The labels of a Hecke colour may collide.  Where they agree along a map of labels, and are apart
otherwise, its sheaf is an external product of sheaves over one label, its values.

## Main definitions

* `SatakeTheory.MainEquivalence.HasValuesAlong`: the values along a map of labels.
* `SatakeTheory.MainEquivalence.HasWindowsOf`: crystals over one label that come from the Satake
  category.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke InfinityCat SSet Simplicial
open SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.LocalHecke
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (ofFunctorMap)
open DerivedGeometry.Prestack (SheafClasses pullbackClass)
open LanglandsTheory.UnitAssociative (steps)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- A half-twisted sheaf over a colour with several labels *has the values* `c` along a map `q` of
labels: where the labels agree along `q` and are apart otherwise, it is the external product of
sheaves over one label whose crystals have the classes `c`. -/
def HasValuesAlong [InnerFibration (automorphicFamily.proj k H X)] {n r : ℕ}
    (M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌) {q : Fin (n + 1) → Fin (r + 1)}
    (hq : Function.Surjective q)
    (c : Fin (r + 1) → SheafClasses (localFibre hL (identity (heckeColour.{u} 0))).deRham) :
    Prop :=
  ∃ (x y : TwistedHo k H X) (θ : HomotopyCategory.mk M ⟶ y) (θ' : x ⟶ y),
    (twistedIndex k H X).IsStronglyCocartesian (identifyLabels q hq ≫ separateLabels r) θ ∧
    (twistedIndex k H X).IsStronglyCocartesian (separateSteps r) θ' ∧
    ∀ j, ∃ (z : TwistedHo k H X) (χ : x ⟶ z)
      (hz : (twistedIndex k H X).obj z = FactorisationOperad.single (heckeColour.{u} 0)),
      (twistedIndex k H X).IsStronglyCocartesian (SatakeTheory.positionMap (steps (r + 1)) j) χ ∧
      pullbackClass (chainsIso hL (identity (heckeColour.{u} 0))).hom
        (crystalClass hL hz (alone (heckeColour.{u} 0))) = c j

variable [Algebra.FinitePresentation k H] (hH : IsReductive k H) (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)

/-- A crystal on the chains of one step *has the windows* of an object of the Satake category: over
each affine open of the curve with a coordinate it is, at the loops of each high level, the crystal
of the object on the lattice ambient. -/
def HasWindowsOf (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0))))
    (W : ρ.SatakeCategory P) : Prop :=
  ∀ {U : X.left.Opens} {s : Γ(X.left, U)} (hU : IsAffineOpen U) (hs : IsCoordinate X.hom s) {N : ℕ}
    (hN : LevelFunctors.start W ≤ N),
    Nonempty ((hoPullback (windowChains hU hs hH 𝒜 F P hL hρ N)).obj J ≅
      (hoPullback (openSchemeWindow hU hs hH 𝒜 F P hρ N).toScheme).obj
        ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient U ρ N ⟶ _)))).obj ((C.crystal N).obj ⟨_, LevelFunctors.mem hN⟩)))

end SatakeTheory.MainEquivalence

end
