/-
The invariant functional on the Casimir element.
-/
import Canon.Lemmas.StatementNotions.TwistedTrace.Fibre

/-!
# The invariant functional on the Casimir element

Two copies of the loop over a point differ by an element of the small quantum group.  The invariant
functional of the second copy takes it to the integral of the small quantum group.

* `StatementNotions.TwistedTrace.IsFibre.rid_lTensor_eq`: the value on the Casimir element.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ChainFactorization.ClassicalCharacterVariety FurtherTheory.CharacterVariety
open ShortProofs.CharacterVariety.Model StatementNotions.SmallHopf

noncomputable section

namespace StatementNotions.TwistedTrace

section Algebra

variable {k E C : Type*} [Field k] [Ring E] [Algebra k E] [Ring C] [Algebra k C]

/-- A functional of the second copy is linear over the first copy. -/
theorem lTensor_includeLeft_mul (w : Module.Dual k C) (x : E ⊗[k] C) (m : E ⊗[k] (C ⊗[k] C)) :
    ((TensorProduct.rid k C).toLinearMap ∘ₗ w.lTensor C).lTensor E
        (Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeLeft x * m) =
      x * ((TensorProduct.rid k C).toLinearMap ∘ₗ w.lTensor C).lTensor E m := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul e c =>
    induction m using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, mul_add, hx, hy]
    | tmul f z =>
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, mul_add, hx, hy]
      | tmul a b => simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- A functional of the second copy of a matrix. -/
theorem lTensor_includeRight (w : Module.Dual k C) (x : E ⊗[k] C) :
    ((TensorProduct.rid k C).toLinearMap ∘ₗ w.lTensor C).lTensor E
        (Algebra.TensorProduct.map (AlgHom.id k E) Algebra.TensorProduct.includeRight x) =
      (Algebra.linearMap k C).lTensor E (w.lTensor E x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul e c => simp [Algebra.algebraMap_eq_smul_one]

end Algebra

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} [hq : Fact (G.IsFrobeniusOrder q)]
  {π : FramedRing (ClassicalFunctions G) 1 →ₐ[ℂ] ℂ} {C : Type*} [Ring C] [Algebra ℂ C]
  {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] C}

/-- The invariant functional of the Casimir element. -/
theorem IsFibre.rid_lTensor_eq (hX : IsFibre D π X) {t : SmallHopf G q} {w : Module.Dual ℂ C}
    {ω : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V}
    (hω : ∀ V, X V * (rep V t ⊗ₜ[ℂ] 1) = ω V ⊗ₜ[ℂ] 1)
    (hw : ∀ V, w.lTensor _ (X V) = ω V ⊗ₜ[ℂ] 1) {n : SmallHopf G q ⊗[ℂ] (C ⊗[ℂ] C)}
    (hn : ∀ V,
      Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeLeft (X V) *
          Algebra.TensorProduct.map (rep V) (AlgHom.id ℂ (C ⊗[ℂ] C)) n =
        Algebra.TensorProduct.map (AlgHom.id ℂ _) Algebra.TensorProduct.includeRight (X V))
    (l : SmallHopf G q →ₗ[ℂ] ℂ) : TensorProduct.rid ℂ C (w.lTensor C
      (TensorProduct.lid ℂ _ (l.rTensor (C ⊗[ℂ] C) n))) = l t • 1 := by
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  let Φ : C ⊗[ℂ] C →ₗ[ℂ] C := (TensorProduct.rid ℂ C).toLinearMap ∘ₗ w.lTensor C
  have h1 : X P * Φ.lTensor _ (Algebra.TensorProduct.map (rep P) (AlgHom.id ℂ (C ⊗[ℂ] C)) n) =
      X P * (rep P t ⊗ₜ[ℂ] 1) := by
    rw [← lTensor_includeLeft_mul, hn, lTensor_includeRight, hw, hω, LinearMap.lTensor_tmul,
      Algebra.linearMap_apply, map_one]
  have h2 := (hX.isLoopFamily.isUnit (isRMatrixFamily_rFamily D) P).mul_left_cancel h1
  have h3 : (rep P).toLinearMap.rTensor C (Φ.lTensor _ n) =
      (rep P).toLinearMap.rTensor C (t ⊗ₜ[ℂ] 1) := by
    refine Eq.trans ?_ h2
    clear hn h1 h2
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have h4 : Φ.lTensor _ n = t ⊗ₜ[ℂ] 1 :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := C) (rep P).toLinearMap hP h3
  have h5 : TensorProduct.lid ℂ C (l.rTensor C (Φ.lTensor _ n)) =
      Φ (TensorProduct.lid ℂ _ (l.rTensor (C ⊗[ℂ] C) n)) := by
    clear hn h1 h2 h3 h4
    induction n using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  refine h5.symm.trans ?_
  rw [h4, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]

end StatementNotions.TwistedTrace

end
