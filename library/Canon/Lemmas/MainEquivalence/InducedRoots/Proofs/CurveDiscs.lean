import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitMaps
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.DiscVectors
import Canon.MainEquivalence.InducedRoots

/-!
# Discs of induced chains on the curve

A chain with roots on the curve over the action of one colour has a chain with a root on the disc of
its colour.  Along a homomorphism `M → G` chains for `M` induce chains for `G`.

## Main definitions

* `MainEquivalence.inducedFibre`: induced chains with roots over one operation.
* `MainEquivalence.curveToDisc`: the chain on the disc of a chain on the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory LanglandsTheory.Hecke SSet
open SatakeTheory SatakeTheory.Tori SatakeTheory.HeckeKernel

namespace MainEquivalence

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}

/-- **Induced chains with roots** over one operation. -/
def inducedFibre (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))
    (ρ : ModuleOperation.{u + 1}) :
    (rootedCurveFibre L' ρ).toBasedCategory ⥤ᵇ (rootedCurveFibre L ρ).toBasedCategory :=
  fibreFunctor (inducedRoots i) (𝟭 _) rfl (rootedCurveBase_exists_lift L')
    (rootedCurveBase_existsUnique_factor L') (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) ρ

variable {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} (e : Fin 1 → Fin s)

/-- **The chain on the disc** of a chain with roots on the curve. -/
abbrev curveToDisc : (actionFibre L e).toBasedCategory ⥤ᵇ (discFibre hL).toBasedCategory :=
  (chainColour hG e).comp (discChain hL hG s)

/-- The chains on discs have one label. -/
theorem hasOneLabel_discOperation : HasOneLabel discOperation.{u} :=
  hasOneLabel_colourIdentity (h := inferInstanceAs (Subsingleton (Fin 1))) rfl

/-- They have at most one run. -/
instance subsingleton_discRuns : Subsingleton (RootSet discOperation.{u}) :=
  LocalHecke.subsingleton_rootSet fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _

/-- They have a run. -/
instance nonempty_discRuns : Nonempty (RootSet discOperation.{u}) :=
  nonempty_rootSet_colourIdentity rfl

end MainEquivalence
