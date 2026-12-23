/-
The monodromy matrices `(ρ_W ⊗ id)(R₂₁ R)` form a fusion family over `U`.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.FusionFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators

/-!
# The monodromy as a fusion family

The matrices `(ρ_W ⊗ id)(R₂₁ R)` commute with the coproduct (`commute_monodromy_comul`) and form
a fusion family over `U` (`isFusionFamily_monodromy`); fusion families are preserved by
homomorphisms of the algebra of entries (`IsFusionFamily.map`).
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

section Map

variable {X Y : Type*} [Ring X] [Algebra k X] [Ring Y] [Algebra k Y]

/-- A fusion family carried along a homomorphism of algebras. -/
theorem IsFusionFamily.map {a : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}
    (ha : 𝓡.IsFusionFamily a) (φ : X →ₐ[k] Y) :
    𝓡.IsFusionFamily fun W hW => Algebra.TensorProduct.map (AlgHom.id k _) φ (a W hW) where
  trivial := by rw [ha.trivial, map_one]
  natural V W hV hW f hf := by
    have e : ∀ {E F : Type _} [AddCommGroup E] [Module k E] [AddCommGroup F] [Module k F]
        (g : E →ₗ[k] F) (t : E ⊗[k] X),
        g.rTensor Y (φ.toLinearMap.lTensor E t) = φ.toLinearMap.lTensor F (g.rTensor X t) :=
      fun g t => by
        rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
          LinearMap.lTensor_comp_rTensor]
    change (LinearMap.llcomp k V.V V.V W.V f).rTensor Y (φ.toLinearMap.lTensor _ (a V hV)) =
      (LinearMap.lcomp k W.V f).rTensor Y (φ.toLinearMap.lTensor _ (a W hW))
    rw [e, e, ha.natural V W hV hW f hf]
  fusion V W hV hW := by
    have e₁ : ∀ t, firstLeg k V.V W.V Y (Algebra.TensorProduct.map (AlgHom.id k _) φ t) =
        Algebra.TensorProduct.map (AlgHom.id k _) φ (firstLeg k V.V W.V X t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f x => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
    have e₂ : ∀ t, secondLeg k V.V W.V Y (Algebra.TensorProduct.map (AlgHom.id k _) φ t) =
        Algebra.TensorProduct.map (AlgHom.id k _) φ (secondLeg k V.V W.V X t) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul f x => rfl
      | add p q hp hq => simp only [map_add, hp, hq]
    have h := congrArg (Algebra.TensorProduct.map (AlgHom.id k _) φ) (ha.fusion V W hV hW)
    simp only [map_mul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one, ← e₁, ← e₂] at h
    exact h

end Map

variable [𝓡.LOperators] (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- `(ρ_V ⊗ id)(R₂₁ R)` commutes with `(ρ_V ⊗ id) Δ(x)`. -/
theorem commute_monodromy_comul (x : U) :
    Commute (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (Coalgebra.comul x))
      (𝓡.monodromy V hV) := by
  rw [commute_iff_eq, monodromy, ← mul_assoc, ← 𝓡.lMinus_comul V hV x, mul_assoc, mul_assoc,
    𝓡.lPlus_comul V hV x]

/-- `R` commutes past the L-operator of the second module: `R (1 ⊗ l⁻_W)` commutes with the
monodromy of the first one. -/
theorem commute_rMatrix_lMinus :
    Commute (((𝓡.rMatrix V W hV hW).val ⊗ₜ[k] (1 : U)) *
        secondLeg k V.V W.V U (𝓡.lMinus W hW : Module.End k W.V ⊗[k] U))
      (firstLeg k V.V W.V U (𝓡.monodromy V hV)) := by
  let Θ : Module.End k W.V ⊗[k] (U ⊗[k] U) →ₐ[k] Module.End k (V.V ⊗[k] W.V) ⊗[k] U :=
    Algebra.TensorProduct.lift (S := k)
      ((Algebra.TensorProduct.includeLeft :
          Module.End k (V.V ⊗[k] W.V) →ₐ[k] Module.End k (V.V ⊗[k] W.V) ⊗[k] U).comp
        (Module.End.lTensorAlgHom k W.V V.V))
      ((firstLeg k V.V W.V U).comp (Algebra.TensorProduct.map V.ρ (AlgHom.id k U)))
      fun g t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul u u' =>
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.includeLeft_apply, firstLeg_tmul, commute_iff_eq,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
          exact congrArg (· ⊗ₜ[k] u') (TensorProduct.ext' fun _ _ => rfl)
        | add p q hp hq => rw [map_add]; exact hp.add_right hq
  have hΘ : ∀ g t, Θ (g ⊗ₜ[k] t) = (LinearMap.lTensor V.V g ⊗ₜ[k] (1 : U)) *
      firstLeg k V.V W.V U (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) t) := fun g t => rfl
  have h₁ : ∀ t, Θ (Algebra.TensorProduct.map (AlgHom.id k _)
      (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) t) =
      (TensorProduct.comm k W.V V.V).conj (actOn k W.V U V.ρ t) ⊗ₜ[k] (1 : U) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul g u =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.includeLeft_apply, hΘ, map_one, firstLeg_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact congrArg (· ⊗ₜ[k] (1 : U)) (TensorProduct.ext' fun v w => by
        simp [actOn, LinearEquiv.conj_apply, Module.endTensorEndAlgHom_apply])
    | add p q hp hq => simp only [map_add, add_tmul, hp, hq]
  have h₂ : ∀ t, Θ (Algebra.TensorProduct.map (AlgHom.id k _)
      (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) t) =
      secondLeg k V.V W.V U t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul g u =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.includeRight_apply, hΘ, map_one, firstLeg_tmul, secondLeg_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      exact congrArg (· ⊗ₜ[k] u) (TensorProduct.ext' fun v w => by simp)
    | add p q hp hq => simp only [map_add, hp, hq]
  have h := congrArg Θ (𝓡.comul_lMinus W hW)
  rw [map_mul, h₁, h₂, ← 𝓡.lPlus_lMinus V W hV hW] at h
  rw [𝓡.rMatrix_eq V W hV hW, ← h]
  generalize (𝓡.lMinus W hW).val = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g u =>
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hΘ]
    refine Commute.mul_left ?_ ((commute_monodromy_comul V hV u).map _)
    generalize 𝓡.monodromy V hV = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul f x =>
      rw [firstLeg_tmul, commute_iff_eq, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun _ _ => rfl)
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | add p q hp hq => rw [map_add, map_add]; exact hp.add_left hq

variable (𝓡) in
/-- **The monodromy is a fusion family.** -/
theorem isFusionFamily_monodromy : 𝓡.IsFusionFamily 𝓡.monodromy where
  trivial := by
    rw [monodromy, lPlus_trivial, lMinus_trivial, mul_one]
  natural V W hV hW f hf := by
    have e₁ : ∀ (t s : Module.End k V.V ⊗[k] U),
        (LinearMap.llcomp k V.V V.V W.V f).rTensor U (t * s) =
          TensorProduct.map₂ (LinearMap.llcomp k V.V V.V W.V) (LinearMap.mul k U)
            ((LinearMap.llcomp k V.V V.V W.V f).rTensor U t) s := fun t s => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul g x =>
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul g' x' => simp [Algebra.TensorProduct.tmul_mul_tmul]; rfl
        | add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | add p q hp hq => simp only [add_mul, map_add, LinearMap.add_apply, hp, hq]
    have e₂ : ∀ (t : Module.End k W.V ⊗[k] U) (s : Module.End k V.V ⊗[k] U),
        TensorProduct.map₂ (LinearMap.llcomp k V.V V.V W.V) (LinearMap.mul k U)
            ((LinearMap.lcomp k W.V f).rTensor U t) s =
          TensorProduct.map₂ (LinearMap.llcomp k V.V W.V W.V) (LinearMap.mul k U)
            t ((LinearMap.llcomp k V.V V.V W.V f).rTensor U s) := fun t s => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul g x =>
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul g' x' => simp; rfl
        | add p q hp hq => simp only [map_add, hp, hq]
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    have e₃ : ∀ (t s : Module.End k W.V ⊗[k] U),
        (LinearMap.lcomp k W.V f).rTensor U (t * s) =
          TensorProduct.map₂ (LinearMap.llcomp k V.V W.V W.V) (LinearMap.mul k U)
            t ((LinearMap.lcomp k W.V f).rTensor U s) := fun t s => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul g x =>
        induction s using TensorProduct.induction_on with
        | zero => simp
        | tmul g' x' => simp [Algebra.TensorProduct.tmul_mul_tmul]; rfl
        | add p q hp hq => simp only [mul_add, map_add, hp, hq]
      | add p q hp hq => simp only [add_mul, map_add, LinearMap.add_apply, hp, hq]
    rw [monodromy, monodromy, e₁, e₃, 𝓡.lMinus_natural V W hV hW f hf, e₂,
      𝓡.lPlus_natural V W hV hW f hf]
  fusion V W hV hW := by
    rw [monodromy, monodromy, monodromy, 𝓡.lPlus_tensor V W hV hW, 𝓡.lMinus_tensor V W hV hW]
    have h := (commute_rMatrix_lMinus V W hV hW).eq
    rw [monodromy, map_mul] at h
    simp only [map_mul, mul_assoc] at h ⊢
    rw [← mul_assoc ((𝓡.rMatrix V W hV hW).val ⊗ₜ[k] (1 : U))]
    have h' := congrArg (· * secondLeg k V.V W.V U (𝓡.lPlus W hW : Module.End k W.V ⊗[k] U)) h
    simp only [mul_assoc] at h' ⊢
    exact h'.symm

end Hopf.RibbonCompletion
