import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.GrassmannianLoops

/-!
# The restriction to the Grassmannian of the sheaf of a crystal on loops

The half-twisted sheaf over one step that a crystal on pairs of loops gives restricts to the
Grassmannian as the pullback of the half-twisted crystal on the chains with roots.

## Main result

* `SatakeTheory.grassmannianRestriction_stepSheaf`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry SSet InfinityCat Simplicial LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open SatakeTheory.OneLabel

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]

/-- **The restriction to the Grassmannian** of the sheaf of a crystal on pairs of loops. -/
theorem grassmannianRestriction_stepSheaf {N : Crystals (loopPrestack k H (Fin 2))}
    {M : (localHeckeSheaves k H X) _⦋0⦌}
    (e : (stepSheaf hH 𝒜 F hL).obj N = HomotopyCategory.mk M) (hM) :
    hoObj (grassmannianRestriction M hM) = (crystalPullback (grassmannianRooted hL 0)).obj
      ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj N) := by
  obtain ⟨s, hs, -, hv⟩ := exists_ofColourCrystal_eq hL (Y := steps.{u + 1} 1) (r := (0 : Fin 1))
    fun s => Subsingleton.elim (α := Fin 1) s 0
  let K := ((rootedCrystals hH 𝒜 F hasOneLabel_identity hL startEnd).obj N).as.as
  exact congrArg hoObj (grassmannianRestriction_toFamily hL (BasedFunctor.id _) (v := s.app _ K)
    (N := K) (congrArg (fun f => f.app _ K) hv) hM
      ((congrArg (fun a => a.as.as) e).symm.trans (congrArg (fun f => (f.app _ K).1) hs)))

end SatakeTheory

end
