import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenValues

/-!
# The windows of the crystals of the Satake category

An object of the Satake category gives a half-twisted crystal on the chains of two bundles on the
disc at a point of the curve.  Over an affine open of the curve with a coordinate this is, at the
loops of each high level, the crystal of the object on the lattice ambient.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.

## Main results

* `SatakeTheory.MainEquivalence.hasWindowsOf_rootedCrystals`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory SatakeTheory.OpenWindow SatakeTheory.OneLabel SatakeTheory.LocalHecke
open ClassicalLanglands (pushforwardDModule)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [Algebra.FinitePresentation k H] (hH : IsReductive k H) (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : BorelTorus k H Λ} {ρ : MatrixRealisation k H} (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)

/-- **The half-twisted crystal of an object of the Satake category** has its windows. -/
theorem hasWindowsOf_rootedCrystals (W : ρ.SatakeCategory P) :
    HasWindowsOf hL hH 𝒜 F hρ C ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj
      ((C.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj W))
        W :=
  fun hU hs _ hN => nonempty_openValue_iso (R := k) hU hs hH 𝒜 F hL P C hρ hN

end SatakeTheory.MainEquivalence

end
