/-
The counit of the L-operators.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators

/-!
# The counit of the L-operators

On the trivial module `R` and `R₂₁` are `1`.  So the counit takes the L-operators to `1`
(`map_counit_lPlus`, `map_counit_lMinus`), and an entry of `(ρ_W ⊗ id)(R₂₁ R)` to the entry of `1`
(`counit_entry_monodromy`).
-/

open TensorProduct Coalgebra

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- The counit on the second leg of a matrix over `U`. -/
noncomputable def counitLeg (E : Type*) [AddCommGroup E] [Module k E] :
    Module.End k E ⊗[k] U →ₐ[k] Module.End k E :=
  (Algebra.TensorProduct.rid k k (Module.End k E)).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id k _) (Bialgebra.counitAlgHom k U))

/-- The counit on a pure matrix. -/
@[simp] theorem counitLeg_tmul {E : Type*} [AddCommGroup E] [Module k E] (f : Module.End k E)
    (u : U) : counitLeg E (f ⊗ₜ[k] u) = counit (R := k) u • f := by
  simp [counitLeg]

/-- A matrix that acts as `1` next to the trivial module has the counit `1`. -/
theorem counitLeg_eq_one {E : Type*} [AddCommGroup E] [Module k E]
    {t : Module.End k E ⊗[k] U} (h : actOn k E U (FDRep.trivial k U).ρ t = 1) :
    counitLeg E t = 1 := by
  have e : ∀ s : Module.End k E ⊗[k] U,
      actOn k E U (FDRep.trivial k U).ρ s = (counitLeg E s).rTensor k := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul f u =>
      refine TensorProduct.ext' fun v c => ?_
      rw [actOn_tmul, counitLeg_tmul]
      exact (TensorProduct.smul_tmul (counit (R := k) u) (f v) (c : k)).symm
    | add p q hp hq => simp only [map_add, LinearMap.rTensor_add, hp, hq]
  refine LinearMap.ext fun v => (TensorProduct.rid k E).symm.injective ?_
  exact LinearMap.congr_fun ((e t).symm.trans h) (v ⊗ₜ[k] 1)

variable (𝓡 : RibbonCompletion k U) [𝓡.LOperators]

/-- `(id ⊗ ε)` sends `(ρ ⊗ id) R` to `1`. -/
theorem map_counit_lPlus (V : FDRep k U) (hV : 𝓡.category V) :
    counitLeg V.V (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) = 1 :=
  counitLeg_eq_one ((rMatrix_eq 𝓡 V _ hV 𝓡.trivial_mem).symm.trans
    (𝓡.rMatrix_trivial_right V 𝓡.trivial_mem hV))

/-- `(id ⊗ ε)` sends `(ρ ⊗ id) R₂₁` to `1`. -/
theorem map_counit_lMinus (V : FDRep k U) (hV : 𝓡.category V) :
    counitLeg V.V (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) = 1 :=
  counitLeg_eq_one ((rMatrixSwap_eq 𝓡 V _ hV 𝓡.trivial_mem).symm.trans
    ((congrArg _ (𝓡.rMatrix_trivial_left V 𝓡.trivial_mem hV)).trans (LinearEquiv.conj_id _)))

variable {𝓡} (W : FDRep k U) (hW : 𝓡.category W)

/-- The counit on the second leg of the monodromy is `1`. -/
theorem counitLeg_monodromy : counitLeg W.V (𝓡.monodromy W hW) = 1 := by
  rw [monodromy, map_mul, map_counit_lPlus, map_counit_lMinus, mul_one]

/-- The counit of an entry of the monodromy. -/
theorem counit_entry_monodromy (ω : Module.Dual k (Module.End k W.V)) :
    counit (R := k) (entry U ω (𝓡.monodromy W hW)) = ω 1 := by
  rw [← counitLeg_monodromy W hW]
  generalize 𝓡.monodromy W hW = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u => simp [entry, mul_comm]
  | add p q hp hq => simp only [map_add, hp, hq]

end Hopf.RibbonCompletion
