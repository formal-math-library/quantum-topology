import Canon.LanglandsStatement.GlobalAutomorphicFamily
import Canon.Lemmas.LanglandsSpectral.HK.Proofs.HeckeTwistRestricts
import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.StartEquivalence

/-!
# The signs of the roots at the start of a chain

A change of the signs of the roots of a chain on the curve is constant on the chain, is the change
of the sign of the root at every cut, and goes to the change of the sign of the root at the start.

## Main results

* `SatakeTheory.ModuleFibre.rootHom_of_isNegation`
* `SatakeTheory.ModuleFibre.startFunctor_map_of_isNegation`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory LanglandsTheory.Hecke

namespace SatakeTheory.ModuleFibre

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  {ρ : ModuleOperation.{u + 1}} {a : (rootedCurveFibre L ρ).obj} {f : a ⟶ a}
  (hf : RootedGlobalChain.IsNegation f.1)

include hf

/-- A change of the signs of the roots is constant on the chain. -/
theorem forgetCurveRoots_map_of_isNegation : (forgetCurveRoots L ρ).map f = 𝟙 _ :=
  Functor.Fiber.hom_ext hf.1

/-- A change of the signs of the roots is one at every cut. -/
theorem rootHom_of_isNegation (D : GlobalCut ρ) : rootHom f D = negHom _ := by
  refine SquareRootPoint.Hom.ext ?_ (AddMonoidHom.ext fun x => hf.2 _ rfl x)
  rw [rootHom_point, forgetCurveRoots_map_of_isNegation hf]
  exact (cutFunctor D).map_id _

/-- It goes to the change of the sign of the root at the start. -/
theorem startFunctor_map_of_isNegation :
    (startFunctor L ρ).map f = prodNeg L _ ((startFunctor L ρ).obj a) :=
  ClassicalPrestack.FiberProductPoint.Hom.ext (rootHom_of_isNegation hf _)
    ((congrArg (tupleFunctor X (hopfGroup k H) ρ).map (forgetCurveRoots_map_of_isNegation hf)).trans
      ((tupleFunctor X (hopfGroup k H) ρ).map_id _))

end SatakeTheory.ModuleFibre
end
