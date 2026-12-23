import Canon.Lemmas.InfinityCat.Descent.TransportUniversal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.LoopSheaves
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.TwistedStrata

/-!
# Half-twisted sheaves over one step from crystals on loops

Crystals on pairs of loops give half-twisted sheaves on the local Hecke space over one step, as
objects of the homotopy category of all sheaves on the local Hecke spaces.

## Main definitions and results

* `SatakeTheory.stepSheaf`: the functor.
* `SatakeTheory.isHomLift_stepSheaf_map`: its maps lie over the identity.
* `SatakeTheory.halfTwisted_stepSheaf`: its values are half-twisted.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet InfinityCat
open SSet.Truncated (HomotopyCategory)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.OneLabel

namespace SatakeTheory

instance {p : ℕ} (r : Fin (steps.{u} p).index.card) : Subsingleton ((steps.{u} p).colour r).Label :=
  inferInstanceAs (Subsingleton (Fin 1))

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **The half-twisted sheaf over one step of a crystal on pairs of loops.** -/
def stepSheaf : Crystals (loopPrestack k H (Fin 2)) ⥤
    HomotopyCategory ((truncation 2).obj (localHeckeSheaves k H X)) :=
  loopSheaf hH 𝒜 F hL (Y := steps 1) (r := (0 : Fin 1))
    (fun s => Subsingleton.elim (α := Fin 1) s 0) rfl ⋙ fibreHo _ (steps 1)

/-- Its maps lie over the identity. -/
theorem isHomLift_stepSheaf_map {M N : Crystals (loopPrestack k H (Fin 2))} (f : M ⟶ N) :
    (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1))
        ((stepSheaf hH 𝒜 F hL).map f) :=
  (isFibreModel_fibreHo (steps 1)).isHomLift _

/-- **Its values are half-twisted.** -/
theorem halfTwisted_stepSheaf (N : Crystals (loopPrestack k H (Fin 2))) :
    halfTwisted k H X ((stepSheaf hH 𝒜 F hL).obj N) :=
  isHalfTwisted_loopSheaf hH 𝒜 F hL (fun s => Subsingleton.elim (α := Fin 1) s 0) rfl N

end SatakeTheory

end
