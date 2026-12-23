/-
The algebra of a loop of the torus over a point of the classical group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.LoopFunctionals

/-!
# The algebra of a loop over a point

The matrices of the loop `a` of the torus generate a subalgebra of the moduli algebra.  It is an
algebra over the functions on the group, which act through the Frobenius on the pull-backs.  Over a
point of the group it becomes an algebra `C` with matrices `X`, described here by its universal
property.

* `StatementNotions.TwistedTrace.IsFibre`: the property.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The algebra of the loop `a` over a point** `π` of `O(G ^ 2)`, with the matrices `X` of the
loop: a loop family that takes the values of the point on the pull-backs, and is universal among
the point-linear families of numbers. -/
structure IsFibre (D : RibbonDatum G ℂ q) (π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ)
    {C : Type*} [Ring C] [Algebra ℂ C]
    (X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C) : Prop where
  isLoopFamily : IsLoopFamily (rFamily D) X
  isPointLinear : IsPointLinear hq.1 ((Algebra.ofId ℂ C).comp π) 1 X
  iSup_range : ⨆ V, LinearMap.range (entriesOf (X V)) = ⊤
  exists_dual : ∀ Z : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] ℂ,
    IsPointLinear hq.1 π 1 Z →
      ∃ ψ : Module.Dual ℂ C, ∀ V ξ, ψ (entriesOf (X V) ξ) = entriesOf (Z V) ξ

end StatementNotions.TwistedTrace

end
