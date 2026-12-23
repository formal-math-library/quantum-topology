/-
Entries of the monodromy at extreme vectors.
-/
import Canon.Lemmas.StatementNotions.JosephLetzter.RossoImage

/-!
# Entries of the monodromy at extreme vectors

Let `v` be a vector of a module `W` with `R (v ⊗ 1) = v ⊗ g`, and `φ` a linear form on `W` with
`R₂₁ (φ ⊗ 1) = φ ⊗ h` for the dual module. Then the entry of `(ρ_W ⊗ id)(R₂₁ R)` at `φ` and `v`
is `φ(v) h⁻¹ g` (`StatementNotions.entry_monodromy_of_extreme`).
-/

open TensorProduct Hopf Hopf.RibbonCompletion

namespace StatementNotions

universe u v

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  [𝓡.LOperators]

/-- The entry of a product at a linear form and a vector, by the value at the vector. -/
theorem entry_mul_applyₗ {W : Type*} [AddCommGroup W] [Module k W] (s t : Module.End k W ⊗[k] U)
    (φ : Module.Dual k W) (v : W) {w : W} {u : U}
    (h : (LinearMap.applyₗ (R := k) v).rTensor U t = w ⊗ₜ[k] u) :
    entry U (φ ∘ₗ LinearMap.applyₗ v) (s * t) = entry U (φ ∘ₗ LinearMap.applyₗ w) s * u := by
  let B : W ⊗[k] U →ₗ[k] U := TensorProduct.lift
    ((LinearMap.mul k U) ∘ₗ (entryMap s) ∘ₗ φ.compRight _ ∘ₗ LinearMap.applyₗ)
  have e : entry U (φ ∘ₗ LinearMap.applyₗ v) (s * t) =
      B ((LinearMap.applyₗ (R := k) v).rTensor U t) := by
    clear h
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [mul_add, map_add, hp, hq]
    | tmul g b =>
      change _ = entry U (φ ∘ₗ LinearMap.applyₗ (g v)) s * b
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [add_mul, map_add, hp, hq]
      | tmul f a => simp [entry]
  rw [e, h]
  rfl

/-- The first leg of a matrix on a pure tensor. -/
theorem applyₗ_rTensor_firstLeg {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] {s : Module.End k V ⊗[k] U} {v v' : V} {u : U}
    (h : (LinearMap.applyₗ (R := k) v).rTensor U s = v' ⊗ₜ[k] u) (w : W) :
    (LinearMap.applyₗ (R := k) (v ⊗ₜ[k] w)).rTensor U (firstLeg k V W U s) =
      (v' ⊗ₜ[k] w) ⊗ₜ[k] u := by
  have e : (LinearMap.applyₗ (R := k) (v ⊗ₜ[k] w)).rTensor U (firstLeg k V W U s) =
      ((TensorProduct.mk k V W).flip w).rTensor U ((LinearMap.applyₗ (R := k) v).rTensor U s) := by
    clear h
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul f a => rfl
  rw [e, h]
  rfl

/-- The entry of `R₂₁` at an extreme linear form, from the value of `R₂₁` for the dual module. -/
theorem entry_lMinus_mul_of_dual {W : Hopf.FDRep k U} (hW : 𝓡.category W) {φ : Module.Dual k W.V}
    {h : U} (hφ : (LinearMap.applyₗ (R := k) φ).rTensor U
      (𝓡.lMinus W.dual (𝓡.dual_mem W hW)).val = φ ⊗ₜ[k] h) (v : W.V) :
    entry U (φ ∘ₗ LinearMap.applyₗ v) (𝓡.lMinus W hW).val * h = φ v • (1 : U) := by
  have hn := congrArg (TensorProduct.lid k U ∘
      (LinearMap.applyₗ (R := k) (φ ⊗ₜ[k] v)).rTensor U) <|
    𝓡.lMinus_natural _ _ (𝓡.tensor_mem _ _ (𝓡.dual_mem W hW) hW) 𝓡.trivial_mem
    (contractLeft k W.V) (isRepHom_contractLeft W.ρ)
  rw [𝓡.lMinus_tensor _ _ (𝓡.dual_mem W hW) hW, lMinus_trivial] at hn
  have e (s : Module.End k W.V ⊗[k] U) :
      entry U (contractLeft k W.V ∘ₗ LinearMap.applyₗ (φ ⊗ₜ[k] v))
        (secondLeg k (Module.Dual k W.V) W.V U s) = entry U (φ ∘ₗ LinearMap.applyₗ v) s := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul f a => rfl
  rw [← e, ← entry_mul_applyₗ _ _ _ _ (applyₗ_rTensor_firstLeg hφ v)]
  refine Eq.trans ?_ (hn.trans ?_)
  · simp only [Function.comp_apply, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
    rfl
  · simp [Algebra.TensorProduct.one_def]

/-- **The entries of the monodromy at extreme vectors.** -/
theorem entry_monodromy_of_extreme {W : Hopf.FDRep k U} (hW : 𝓡.category W) {v : W.V} {g : U}
    (hv : (LinearMap.applyₗ (R := k) v).rTensor U (𝓡.lPlus W hW).val = v ⊗ₜ[k] g)
    {φ : Module.Dual k W.V} {h h' : U} (hφ : (LinearMap.applyₗ (R := k) φ).rTensor U
      (𝓡.lMinus W.dual (𝓡.dual_mem W hW)).val = φ ⊗ₜ[k] h) (hh : h * h' = 1) :
    entry U (φ ∘ₗ LinearMap.applyₗ v) (𝓡.monodromy W hW) = φ v • (h' * g) := by
  have := congrArg (· * h' * g) (entry_lMinus_mul_of_dual hW hφ v)
  rw [monodromy, entry_mul_applyₗ _ _ _ _ hv]
  simpa only [mul_assoc, hh, mul_one, smul_mul_assoc, one_mul] using this

end StatementNotions
