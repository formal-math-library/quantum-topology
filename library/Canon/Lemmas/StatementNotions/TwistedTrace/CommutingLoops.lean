/-
The points of the two loops of a representation of the torus commute.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.LoopFunctionals

/-!
# The points of the two loops of a representation of the torus

A representation of the fundamental group of the closed surface of genus one is a pair of commuting
points of the group, so their matrices on a representation of the group commute.

* `StatementNotions.TwistedTrace.commute_loopPoint`
-/

open TensorProduct QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety
open AffineGroup ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ}

/-- The points of the loops of a representation of the torus commute. -/
theorem commute_loopPoint
    (hπ : ∀ j ∈ relationIdeal (ClassicalFunctions G) 1, π j = 0) (F : ClassicalRep G ℂ)
    [Module.Finite ℂ F.V] : Commute (loopPoint hq.1 π 0 F) (loopPoint hq.1 π 1 F) := by
  have h (P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) 1)) :
      Algebra.TensorProduct.map (AlgHom.id ℂ _) π (pointMatrix F P) =
        pointMatrix F (Points.map π P) :=
    (AlgHom.congr_fun (Algebra.TensorProduct.map_id_comp π P.hom) (coeffMatrix F)).symm
  have h1 : commutatorProduct (fun i => Points.map π
      (universalPoint (ClassicalFunctions G) 1 i)) = 1 := by
    rw [← map_commutatorProduct]
    refine Points.ext fun f => ?_
    have := hπ _ (Ideal.subset_span ⟨f, rfl⟩)
    rw [map_sub, sub_eq_zero, AlgHom.commutes] at this
    exact this
  have h2 : Commute (Points.map π (universalPoint (ClassicalFunctions G) 1 (.inl 0)))
      (Points.map π (universalPoint (ClassicalFunctions G) 1 (.inr 0)))⁻¹ :=
    (commutatorElement_eq_one_iff_commute.1 (by simpa [commutatorProduct] using h1)).inv_right
  change Algebra.TensorProduct.map (AlgHom.id ℂ _) π (pointMatrix F _) *
    Algebra.TensorProduct.map (AlgHom.id ℂ _) π (pointMatrix F _) =
      Algebra.TensorProduct.map (AlgHom.id ℂ _) π (pointMatrix F _) *
        Algebra.TensorProduct.map (AlgHom.id ℂ _) π (pointMatrix F _)
  rw [h, h, ← pointMatrix_mul, ← pointMatrix_mul]
  exact congrArg (pointMatrix F) h2

end StatementNotions.TwistedTrace

end
