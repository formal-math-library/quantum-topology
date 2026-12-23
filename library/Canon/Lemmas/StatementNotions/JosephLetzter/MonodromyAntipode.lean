/-
The antipode on the entries of the matrices of L-operators, and the kernel of Rosso's map.
-/
import Canon.Lemmas.FurtherTheory.RibbonCompletion.Antipode
import Canon.Lemmas.StatementNotions.JosephLetzter.RossoImage

/-!
# The antipode and the kernel of Rosso's map

For a ribbon structure on a Hopf algebra `U` the antipode takes the entries of `R R₂₁` on the dual
of a module to those of `R₂₁ R` on the module (`StatementNotions.transposeAntipode_monodromy`). A
matrix coefficient in the kernel of Rosso's map vanishes on every element whose antipode lies in
the image of Rosso's map (`StatementNotions.apply_eq_zero_of_antipode_mem`).
-/

universe u v

open TensorProduct Hopf Hopf.RibbonCompletion QuantumDModule FurtherTheory.RibbonCompletion

noncomputable section

namespace StatementNotions

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

section Transpose

variable {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]

/-- The transpose reverses products. -/
theorem untranspose_mul (g h : Module.End k (Module.Dual k W)) :
    untranspose k W (g * h) = untranspose k W h * untranspose k W g :=
  LinearMap.ext fun v => (Module.evalEquiv k W).injective <| LinearMap.ext fun φ => by
    simp [apply_untranspose]

variable (k U W) in
/-- The transpose on the first leg and the antipode on the second, `End W* ⊗ U → End W ⊗ U`. -/
def transposeAntipode :
    Module.End k (Module.Dual k W) ⊗[k] U →ₗ[k] Module.End k W ⊗[k] U :=
  TensorProduct.map (untranspose k W) (HopfAlgebra.antipode k)

/-- The transpose with the antipode reverses products. -/
theorem transposeAntipode_mul (x y : Module.End k (Module.Dual k W) ⊗[k] U) :
    transposeAntipode k U W (x * y) = transposeAntipode k U W y * transposeAntipode k U W x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul f a =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul g b =>
      simp [transposeAntipode, untranspose_mul, HopfAlgebra.antipode_mul_antidistrib]
    | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]

end Transpose

variable {𝓡 : RibbonCompletion k U} [𝓡.LOperators] (V : Hopf.FDRep k U) (hV : 𝓡.category V)

/-- `(S ⊗ S) R = R`, with the first leg on a module of the class. -/
theorem transposeAntipode_lPlus :
    transposeAntipode k U V.V (𝓡.lPlus V.dual (𝓡.dual_mem V hV)).val = (𝓡.lPlus V hV).val := by
  rw [← lTensor_antipode_untranspose_lPlus_dual 𝓡 V hV, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor]
  rfl

/-- `(S ⊗ S) R = R`, with the second leg on a module of the class. -/
theorem transposeAntipode_lMinus :
    transposeAntipode k U V.V (𝓡.lMinus V.dual (𝓡.dual_mem V hV)).val = (𝓡.lMinus V hV).val := by
  have h := 𝓡.lMinus_natural (V.dual.tensor V) (FDRep.trivial k U)
    (𝓡.tensor_mem _ _ (𝓡.dual_mem V hV) hV) 𝓡.trivial_mem (contractLeft k V.V)
    (isRepHom_contractLeft V.ρ)
  rw [𝓡.lMinus_trivial 𝓡.trivial_mem, 𝓡.lMinus_tensor _ _ (𝓡.dual_mem V hV) hV] at h
  let Φ := untranspose k V.V ∘ₗ
    (TensorProduct.lift.equiv (RingHom.id k) (Module.Dual k V.V) V.V k).symm.toLinearMap
  have e : evContract k V.V = Φ ∘ₗ LinearMap.llcomp k _ _ k (contractLeft k V.V) :=
    LinearMap.ext fun _ => rfl
  have h2 := congrArg (TensorProduct.map Φ (HopfAlgebra.antipode k)) h
  have h3 (a : Module.End k (Module.Dual k V.V) ⊗[k] U) (b : Module.End k V.V ⊗[k] U) :
      TensorProduct.map (evContract k V.V) (HopfAlgebra.antipode k)
        (secondLeg k (Module.Dual k V.V) V.V U b * firstLeg k (Module.Dual k V.V) V.V U a) =
      transposeAntipode k U V.V a * (HopfAlgebra.antipode k).lTensor _ b := by
    induction a using TensorProduct.induction_on with
    | zero => simp
    | tmul f x =>
      induction b using TensorProduct.induction_on with
      | zero => simp
      | tmul g y =>
        have h4 := evContract_mul_map f g 1
        rw [one_mul, evContract_one, mul_one] at h4
        rw [firstLeg_tmul, secondLeg_tmul, transposeAntipode, Algebra.TensorProduct.tmul_mul_tmul,
          TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, HopfAlgebra.antipode_mul_antidistrib, ← h4]
        refine congrArg (evContract k V.V · ⊗ₜ[k] _) (TensorProduct.ext' fun p q => ?_)
        simp
      | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
    | add p q hp hq => simp only [map_add, add_mul, mul_add, hp, hq]
  have h5 : transposeAntipode k U V.V (𝓡.lMinus V.dual (𝓡.dual_mem V hV)).val *
      (HopfAlgebra.antipode k).lTensor _ (𝓡.lMinus V hV).val = 1 := by
    rw [← h3, e, ← LinearMap.map_comp_rTensor, LinearMap.comp_apply]
    refine h2.trans ?_
    rw [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, TensorProduct.map_tmul,
      HopfAlgebra.antipode_one, Algebra.TensorProduct.one_def]
    exact congrArg (· ⊗ₜ[k] (1 : U)) ((LinearMap.congr_fun e 1).symm.trans evContract_one)
  rwa [lTensor_antipode_lMinus_eq_inv 𝓡 V hV, Units.mul_inv_eq_one] at h5

/-- **The antipode exchanges `R R₂₁` on the dual and `R₂₁ R` on the module.** -/
theorem transposeAntipode_monodromy :
    transposeAntipode k U V.V ((𝓡.lPlus V.dual (𝓡.dual_mem V hV)).val *
      (𝓡.lMinus V.dual (𝓡.dual_mem V hV)).val) = 𝓡.monodromy V hV := by
  rw [transposeAntipode_mul, transposeAntipode_lPlus, transposeAntipode_lMinus]
  rfl

/-- The antipode of an entry of `R R₂₁` on the dual is an entry of `R₂₁ R` on the module. -/
theorem antipode_entry (ω : Module.Dual k (Module.End k V.V)) :
    HopfAlgebra.antipode k (entry U (ω ∘ₗ untranspose k V.V)
      ((𝓡.lPlus V.dual (𝓡.dual_mem V hV)).val * (𝓡.lMinus V.dual (𝓡.dual_mem V hV)).val)) =
      entry U ω (𝓡.monodromy V hV) := by
  rw [← transposeAntipode_monodromy]
  generalize (𝓡.lPlus V.dual _).val * (𝓡.lMinus V.dual _).val = Y
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => simp [entry, transposeAntipode]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- A matrix coefficient in the kernel of Rosso's map vanishes on the entries of `R R₂₁`. -/
theorem apply_entry_eq_zero {ω : Module.Dual k (Module.End k V.V)}
    (h : entry U ω (𝓡.monodromy V hV) = 0) (W : Hopf.FDRep k U) (hW : 𝓡.category W)
    (ψ : Module.Dual k (Module.End k W.V)) :
    ω (V.ρ (entry U ψ ((𝓡.lPlus W hW).val * (𝓡.lMinus W hW).val))) = 0 := by
  let θ : Module.Dual k (Module.End k (V.V ⊗[k] W.V)) := TensorProduct.dualDistrib k _ _
    (ω ⊗ₜ[k] ψ) ∘ₗ (homTensorHomEquiv k V.V W.V V.V W.V).symm.toLinearMap
  have hθ (f : Module.End k V.V) (g : Module.End k W.V) :
      θ (TensorProduct.map f g) = ω f * ψ g := by
    have h1 : (homTensorHomEquiv k V.V W.V V.V W.V).symm (TensorProduct.map f g) = f ⊗ₜ[k] g := by
      rw [LinearEquiv.symm_apply_eq, homTensorHomEquiv_apply, homTensorHomMap_apply]
    simp [θ, h1]
  have h1 (x : Module.End k V.V ⊗[k] U) :
      θ (Hopf.actOn k V.V U W.ρ x) = ψ (W.ρ (entry U ω x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f x => simp [Hopf.actOn_tmul, hθ, entry]
    | add p q hp hq => simp only [map_add, hp, hq]
  have h2 (x : Module.End k W.V ⊗[k] U) :
      θ ((TensorProduct.comm k W.V V.V).conj (Hopf.actOn k W.V U V.ρ x)) =
        ω (V.ρ (entry U ψ x)) := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul f x =>
      have h3 : (TensorProduct.comm k W.V V.V).conj (TensorProduct.map f (V.ρ x)) =
          TensorProduct.map (V.ρ x) f := TensorProduct.ext' fun v w => by
        simp [LinearEquiv.conj_apply]
      simp [Hopf.actOn_tmul, h3, hθ, entry, mul_comm]
    | add p q hp hq => simp only [map_add, hp, hq]
  have h3 : Hopf.actOn k V.V U W.ρ (𝓡.monodromy V hV) = (TensorProduct.comm k W.V V.V).conj
      (Hopf.actOn k W.V U V.ρ ((𝓡.lPlus W hW).val * (𝓡.lMinus W hW).val)) := by
    rw [monodromy, map_mul, ← rMatrixSwap_eq 𝓡 V W hV hW, 𝓡.lPlus_lMinus V W hV hW, map_mul]
    refine Eq.trans (congrArg (· * _) (congrArg (TensorProduct.comm k W.V V.V).conj
      (rMatrix_eq 𝓡 W V hW hV))) ?_
    exact (map_mul ((TensorProduct.comm k W.V V.V).conjAlgEquiv k) _ _).symm
  rw [← h2, ← h3, h1, h, map_zero, map_zero]

/-- **The kernel of Rosso's map.** A matrix coefficient in the kernel of Rosso's map vanishes on
the elements whose antipode lies in the image of Rosso's map. -/
theorem apply_eq_zero_of_antipode_mem (hS : Function.Injective (HopfAlgebra.antipode k (A := U)))
    {ω : Module.Dual k (Module.End k V.V)} (h : entry U ω (𝓡.monodromy V hV) = 0) {z : U}
    (hz : HopfAlgebra.antipode k z ∈ rossoImage 𝓡) : ω (V.ρ z) = 0 := by
  obtain ⟨W, hW, ψ, hψ⟩ := hz
  rw [← hS ((antipode_entry W hW ψ).trans hψ)]
  exact apply_entry_eq_zero V hV h W.dual (𝓡.dual_mem W hW) _

end StatementNotions
