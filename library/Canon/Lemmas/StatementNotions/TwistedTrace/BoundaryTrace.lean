/-
The integral of the boundary over a point of the torus.
-/
import Canon.Lemmas.StatementNotions.TwistedTrace.Fibre
import Canon.Lemmas.StatementNotions.TwistedTrace.TorusScale

/-!
# The integral of the boundary over a point of the torus

The boundary over a point of the torus is the quotient of a loop and its image under a symmetry.
Its integral is the product of the legs of the Casimir element, with the symmetry on the first leg.

* `StatementNotions.TwistedTrace.IsFibre.entriesOf_boundary_eq`: the integral.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

section Algebra

variable {k E C : Type*} [Field k] [Ring E] [Algebra k E] [Ring C] [Algebra k C]

/-- The product of the copies, on a matrix of the first copy times one of the second copy. -/
theorem lTensor_mul'_includeLeft_mul (x y : E ⊗[k] C) :
    (LinearMap.mul' k C).lTensor E
        (Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft x *
          Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight y) =
      x * y := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul e c =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul f d => simp [Algebra.TensorProduct.tmul_mul_tmul]

end Algebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C}

/-- **The integral of the boundary** through the Casimir element. -/
theorem IsFibre.entriesOf_boundary_eq (hX : IsFibre D π X) {l : SmallHopf G q →ₗ[ℂ] ℂ}
    {V : FreeLusztigRep G ℂ q} {ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)}
    (hξ : ∀ a, ξ (rep V a) = l a) {n : SmallHopf G q ⊗[ℂ] (C ⊗[ℂ] C)} (hn : ∀ V,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeLeft (X V) *
          Algebra.TensorProduct.map (rep V) (AlgHom.id ℂ (C ⊗[ℂ] C)) n =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeRight (X V))
    {s : Multiplicative Λ →* ℂˣ} {Θ : C →ₐ[ℂ] C}
    (hΘ : ∀ V, Algebra.TensorProduct.map (AlgHom.id ℂ _) Θ (X V) =
      (torusScale s V ⊗ₜ[ℂ] 1) * X V * (torusScale s⁻¹ V ⊗ₜ[ℂ] 1)) :
    entriesOf ((torusScale s V ⊗ₜ[ℂ] 1) * Ring.inverse (X V) * (torusScale s⁻¹ V ⊗ₜ[ℂ] 1) * X V) ξ =
      LinearMap.mul' ℂ C (Θ.toLinearMap.rTensor C
        (TensorProduct.lid ℂ _ (l.rTensor (C ⊗[ℂ] C) n))) := by
  let Ψ : C ⊗[ℂ] C →ₐ[ℂ] C ⊗[ℂ] C := Algebra.TensorProduct.map Θ (AlgHom.id ℂ C)
  let σ : Module.End ℂ V.obj.V ⊗[ℂ] C := torusScale s V ⊗ₜ[ℂ] 1
  let σ' : Module.End ℂ V.obj.V ⊗[ℂ] C := torusScale s⁻¹ V ⊗ₜ[ℂ] 1
  have hσ : σ * σ' = 1 := by
    have e : s * s⁻¹ = 1 := mul_inv_cancel s
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← torusScale_mul, e, torusScale_one, mul_one,
      Algebra.TensorProduct.one_def]
  have hσ' : σ' * σ = 1 := by
    have e : s⁻¹ * s = 1 := inv_mul_cancel s
    rw [Algebra.TensorProduct.tmul_mul_tmul, ← torusScale_mul, e, torusScale_one, mul_one,
      Algebra.TensorProduct.one_def]
  have hX1 : Ring.inverse (X V) * X V = 1 :=
    Ring.inverse_mul_cancel _ (hX.isLoopFamily.isUnit (isRMatrixFamily_rFamily D) V)
  have h1 : ∀ x : Module.End ℂ V.obj.V ⊗[ℂ] C,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) Ψ
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeLeft x) =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeLeft
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) Θ x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e c => simp [Ψ]
    | add x y hx hy => simp only [map_add, hx, hy]
  have h2 : ∀ x : Module.End ℂ V.obj.V ⊗[ℂ] C,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) Ψ
          (Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeRight x) =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeRight x := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul e c => simp [Ψ]
    | add x y hx hy => simp only [map_add, hx, hy]
  -- the image of the quotient under the symmetry of the first copy
  have h3 : Algebra.TensorProduct.map (rep V) Ψ n =
      Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeLeft
          (σ * Ring.inverse (X V) * σ') *
        Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeRight (X V) := by
    have h := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) Ψ) (hn V)
    rw [map_mul, h1, h2, hΘ] at h
    rw [← h, ← mul_assoc, ← map_mul]
    have e : σ * Ring.inverse (X V) * σ' * (σ * X V * σ') = 1 := by
      calc σ * Ring.inverse (X V) * σ' * (σ * X V * σ')
          = σ * Ring.inverse (X V) * (σ' * σ) * X V * σ' := by simp only [mul_assoc]
        _ = σ * (Ring.inverse (X V) * X V) * σ' := by rw [hσ', mul_one]; simp only [mul_assoc]
        _ = 1 := by rw [hX1, mul_one, hσ]
    rw [e, map_one, one_mul]
    clear h hn
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul e c => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have h4 : ∀ n : SmallHopf G q ⊗[ℂ] (C ⊗[ℂ] C),
      entriesOf ((LinearMap.mul' ℂ C).lTensor _ (Algebra.TensorProduct.map (rep V) Ψ n)) ξ =
        LinearMap.mul' ℂ C (Θ.toLinearMap.rTensor C
          (TensorProduct.lid ℂ _ (l.rTensor (C ⊗[ℂ] C) n))) := fun n => by
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul e z =>
      rw [Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul, entriesOf_tmul, hξ,
        LinearMap.rTensor_tmul, TensorProduct.lid_tmul, map_smul, map_smul]
      rfl
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  rw [← h4, h3, lTensor_mul'_includeLeft_mul]

end StatementNotions.TwistedTrace

end
