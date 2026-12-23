/-
The quotient of two copies of a loop over one point of the classical group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Evaluation
import Canon.Lemmas.StatementNotions.TwistedTrace.Fibre

/-!
# The quotient of two copies of a loop

Over one point of the classical group, the matrices of a loop agree on the pull-backs up to the
scalars of the point.  So the quotient of two copies of them does not see the pull-backs, and it
comes from one element of the small quantum group.

## Main results

* `StatementNotions.SmallHopf.IsPointLinear.exists_quotient`: the element.
* `StatementNotions.TwistedTrace.IsFibre.exists_quotient`: the element of two commuting copies.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.IsFrobeniusMap (pullFree)
open FurtherTheory.CharacterVariety ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]

/-- **The quotient of two families over the same point** comes from the small quantum group. -/
theorem SmallHopf.IsPointLinear.exists_quotient {g : ℕ} {B : Type*} [Ring B] [Algebra ℂ B]
    {π : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] B} {p : Fin (2 * g)}
    {Z Z' : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hZ : IsPointLinear hq.1 π p Z) (hZ' : IsPointLinear hq.1 π p Z') (hu : ∀ V, IsUnit (Z V)) :
    ∃ n : SmallHopf G q ⊗[ℂ] B, ∀ V,
      Z V * Algebra.TensorProduct.map (rep V) (AlgHom.id ℂ B) n = Z' V := by
  choose u hu using hu
  obtain rfl : (fun V => (u V).val) = Z := funext hu
  obtain ⟨n, hn⟩ := exists_forall_map_rep_eq (fun V => (u V)⁻¹.val * Z' V)
    (fun {V W} f => ((hZ.natural f).of_inverse (u V).mul_inv (u W).inv_mul).mul (hZ'.natural f))
    fun F _ V => by
      refine (Units.inv_mul_eq_iff_eq_mul _).2 ((hZ'.tensor F V).trans ?_)
      refine Eq.trans ?_ (congrArg (· * rightFactor (pullFree hq.1 F).obj.V _) (hZ.tensor F V)).symm
      rw [mul_assoc, ← map_mul, Units.mul_inv_cancel_left]
  exact ⟨n, fun V => by rw [hn, Units.mul_inv_cancel_left]⟩

namespace TwistedTrace

variable {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C}

namespace IsFibre

variable (hX : IsFibre D π X)

include hX

/-- A copy of the loop in a larger algebra takes the values of the same point. -/
theorem isPointLinear_map {B : Type*} [Ring B] [Algebra ℂ B] (F : C →ₐ[ℂ] B) :
    IsPointLinear hq.1 ((Algebra.ofId ℂ B).comp π) 1 fun V =>
      Algebra.TensorProduct.map (AlgHom.id ℂ _) F (X V) := by
  have h : F.comp ((Algebra.ofId ℂ C).comp π) = (Algebra.ofId ℂ B).comp π :=
    AlgHom.ext fun f => F.commutes (π f)
  exact h ▸ hX.isPointLinear.map F

/-- **The quotient of two commuting copies of the loop** comes from the small quantum group. -/
theorem exists_quotient : ∃ n : SmallHopf G q ⊗[ℂ] (C ⊗[ℂ] C), ∀ V,
    Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeLeft (X V) *
        Algebra.TensorProduct.map (rep V) (AlgHom.id ℂ (C ⊗[ℂ] C)) n =
      Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeRight (X V) := by
  have h₁ := hX.isPointLinear_map
    (Algebra.TensorProduct.includeLeft (S := ℂ) : C →ₐ[ℂ] C ⊗[ℂ] C)
  have h₂ := hX.isPointLinear_map (Algebra.TensorProduct.includeRight : C →ₐ[ℂ] C ⊗[ℂ] C)
  exact h₁.exists_quotient h₂ fun V =>
    (hX.isLoopFamily.isUnit (isRMatrixFamily_rFamily D) V).map _

end IsFibre

end TwistedTrace

end StatementNotions

end
