import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.DoubleCocycle
import Canon.Lemmas.Hopf.FDRepDualCoend
import Canon.QuantumGroup.QuantumDModule.EllipticDouble.Coefficients

/-!
# The restricted dual of a Hopf algebra as a module algebra

For a Hopf algebra `U` the bialgebra `U^e`, the product of `U` with the opposite coproduct and `U`,
acts on the linear forms of `U` by `((x ⊗ y) ▷ φ) u = φ (S(x) u y)`.  With the convolution product
they are a module algebra of `U^e`, and so are the matrix coefficients of the modules of a ribbon
structure.

## Main definitions

* `Hopf.Enveloping.dualModuleAlgebra`: the module algebra of all linear forms.
* `Hopf.RibbonCompletion.restrictedDual`: the algebra of matrix coefficients.
* `Hopf.RibbonCompletion.restrictedDualModuleAlgebra`: its structure of a module algebra.
-/

open TensorProduct Coalgebra WithConv

noncomputable section

namespace Bialgebra.ModuleAlgebra

variable {k H A : Type*} [CommRing k] [Ring H] [Bialgebra k H] [Ring A] [Algebra k A]

variable (M : ModuleAlgebra k H A) (B : Subalgebra k A) (hB : ∀ h, ∀ a ∈ B, M.act h a ∈ B)

/-- The action on a subalgebra that it preserves. -/
def restrictAct : H →ₐ[k] Module.End k B where
  toFun h := (M.act h ∘ₗ B.val.toLinearMap).codRestrict B.toSubmodule fun a => hB h a a.2
  map_one' := LinearMap.ext fun a => Subtype.ext (LinearMap.congr_fun (map_one M.act) a.1)
  map_mul' x y := LinearMap.ext fun a => Subtype.ext (LinearMap.congr_fun (map_mul M.act x y) a.1)
  map_zero' := LinearMap.ext fun a => Subtype.ext (LinearMap.congr_fun (map_zero M.act) a.1)
  map_add' x y := LinearMap.ext fun a => Subtype.ext (LinearMap.congr_fun (map_add M.act x y) a.1)
  commutes' c := LinearMap.ext fun a =>
    Subtype.ext (LinearMap.congr_fun (AlgHom.commutes M.act c) a.1)

/-- The action on the subalgebra is that on the algebra. -/
theorem coe_restrictAct (h : H) (a : B) : (M.restrictAct B hB h a : A) = M.act h a := rfl

/-- A subalgebra of a module algebra that the action preserves. -/
def restrict : ModuleAlgebra k H B where
  act := M.restrictAct B hB
  act_mul h a b := Subtype.ext <| by
    rw [coe_restrictAct, Subalgebra.coe_mul, M.act_mul]
    generalize Coalgebra.comul (R := k) h = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, Subalgebra.coe_add]
    | tmul g h => simp [coe_restrictAct]
  act_one h := Subtype.ext (M.act_one h)

end Bialgebra.ModuleAlgebra

namespace Hopf

variable {k U : Type*}

namespace Enveloping

variable [CommRing k] [Ring U] [HopfAlgebra k U]

/-- Every element of `U^e` is a sum of products of elements of the factors. -/
theorem induction_on {P : Enveloping k U → Prop} (h : Enveloping k U) (zero : P 0)
    (mul : ∀ x y, P (fst k U x * snd k U y)) (add : ∀ g h, P g → P h → P (g + h)) : P h := by
  refine TensorProduct.induction_on h zero (fun x y => ?_) add
  have e := mul x y
  rwa [show fst k U x * snd k U y = (x ⊗ₜ[k] y : Cop k U ⊗[k] U) from
    (Algebra.TensorProduct.tmul_mul_tmul (A := Cop k U) (B := U) x 1 1 y).trans
      (by rw [one_mul, mul_one])] at e

variable (k U) in
/-- The action of `U^e` on linear forms by `((x ⊗ y) ▷ φ) u = φ (S(x) u y)`. -/
def actDual : Enveloping k U →ₐ[k] Module.End k (WithConv (Module.Dual k U)) :=
  ((WithConv.linearEquiv k (Module.Dual k U)).symm.conjAlgEquiv k).toAlgHom.comp
    ((biTranslationRep k U).comp (Algebra.TensorProduct.comm k U U).toAlgHom)

/-- `((x ⊗ 1) ▷ φ) u = φ (S(x) u)`. -/
theorem actDual_fst (x : U) (φ : WithConv (Module.Dual k U)) (u : U) :
    actDual k U (fst k U x) φ u = φ (HopfAlgebra.antipode k x * u) :=
  (biTranslationRep_tmul_apply 1 x φ.ofConv u).trans (by rw [mul_one])

/-- `((1 ⊗ y) ▷ φ) u = φ (u y)`. -/
theorem actDual_snd (y : U) (φ : WithConv (Module.Dual k U)) (u : U) :
    actDual k U (snd k U y) φ u = φ (u * y) :=
  (biTranslationRep_tmul_apply y 1 φ.ofConv u).trans (by rw [HopfAlgebra.antipode_one, one_mul])

variable (k U) in
/-- The action of `U^e ⊗ U^e` on pairs of linear forms. -/
def actDualPair : Enveloping k U ⊗[k] Enveloping k U →ₐ[k]
    Module.End k (WithConv (Module.Dual k U) ⊗[k] WithConv (Module.Dual k U)) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (actDual k U) (actDual k U))

/-- `(x ⊗ 1) ▷ (φ ψ) = ∑ ((x₂ ⊗ 1) ▷ φ) ((x₁ ⊗ 1) ▷ ψ)`. -/
theorem actDual_fst_mul (x : U) (z : WithConv (Module.Dual k U) ⊗[k] WithConv (Module.Dual k U)) :
    actDual k U (fst k U x) (LinearMap.mul' k _ z) =
      LinearMap.mul' k _ (actDualPair k U (Coalgebra.comul (R := k) (fst k U x)) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul φ ψ =>
    refine WithConv.ext (LinearMap.ext fun u => ?_)
    have h : ∀ t, (LinearMap.mul' k (WithConv (Module.Dual k U)) (actDualPair k U (placed
        (Algebra.TensorProduct.includeRight.comp (fst k U))
          (Algebra.TensorProduct.includeLeft.comp (fst k U)) t) (φ ⊗ₜ[k] ψ))).ofConv u =
        LinearMap.mul' k k (TensorProduct.map φ.ofConv ψ.ofConv
          (TensorProduct.map (HopfAlgebra.antipode k) (HopfAlgebra.antipode k)
            (TensorProduct.comm k U U t) * Coalgebra.comul (R := k) u)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht =>
        simp only [map_add, add_mul, LinearMap.add_apply, WithConv.ofConv_add, hs, ht]
      | tmul a b =>
        have e : actDualPair k U (placed (Algebra.TensorProduct.includeRight.comp (fst k U))
          (Algebra.TensorProduct.includeLeft.comp (fst k U)) (a ⊗ₜ[k] b)) (φ ⊗ₜ[k] ψ) =
            actDual k U (fst k U b) φ ⊗ₜ[k] actDual k U (fst k U a) ψ := by
          simp [actDualPair, Module.endTensorEndAlgHom_apply]
        rw [e, LinearMap.mul'_apply]
        refine (LinearMap.convMul_apply _ _ u).trans ?_
        generalize Coalgebra.comul (R := k) u = s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [map_add, mul_add, hs, ht]
        | tmul c d =>
          simp only [TensorProduct.comm_tmul, TensorProduct.map_tmul,
            Algebra.TensorProduct.tmul_mul_tmul]
          exact congrArg₂ (· * ·) (actDual_fst b φ c) (actDual_fst a ψ d)
    refine (actDual_fst x _ u).trans ?_
    rw [comul_fst, h, LinearMap.mul'_apply, ← comul_antipode, ← Bialgebra.comul_mul]
    rfl

/-- `(1 ⊗ y) ▷ (φ ψ) = ∑ ((1 ⊗ y₁) ▷ φ) ((1 ⊗ y₂) ▷ ψ)`. -/
theorem actDual_snd_mul (y : U) (z : WithConv (Module.Dual k U) ⊗[k] WithConv (Module.Dual k U)) :
    actDual k U (snd k U y) (LinearMap.mul' k _ z) =
      LinearMap.mul' k _ (actDualPair k U (Coalgebra.comul (R := k) (snd k U y)) z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add y z hy hz => simp only [map_add, hy, hz]
  | tmul φ ψ =>
    refine WithConv.ext (LinearMap.ext fun u => ?_)
    have h : ∀ t, (LinearMap.mul' k (WithConv (Module.Dual k U)) (actDualPair k U (placed
        (Algebra.TensorProduct.includeLeft.comp (snd k U))
          (Algebra.TensorProduct.includeRight.comp (snd k U)) t) (φ ⊗ₜ[k] ψ))).ofConv u =
        LinearMap.mul' k k (TensorProduct.map φ.ofConv ψ.ofConv
          (Coalgebra.comul (R := k) u * t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht =>
        simp only [map_add, mul_add, LinearMap.add_apply, WithConv.ofConv_add, hs, ht]
      | tmul a b =>
        have e : actDualPair k U (placed (Algebra.TensorProduct.includeLeft.comp (snd k U))
          (Algebra.TensorProduct.includeRight.comp (snd k U)) (a ⊗ₜ[k] b)) (φ ⊗ₜ[k] ψ) =
            actDual k U (snd k U a) φ ⊗ₜ[k] actDual k U (snd k U b) ψ := by
          simp [actDualPair, Module.endTensorEndAlgHom_apply]
        rw [e, LinearMap.mul'_apply]
        refine (LinearMap.convMul_apply _ _ u).trans ?_
        generalize Coalgebra.comul (R := k) u = s
        induction s using TensorProduct.induction_on with
        | zero => simp
        | add s t hs ht => simp only [map_add, add_mul, hs, ht]
        | tmul c d =>
          rw [Algebra.TensorProduct.tmul_mul_tmul]
          exact congrArg₂ (· * ·) (actDual_snd a φ c) (actDual_snd b ψ d)
    refine (actDual_snd y _ u).trans ?_
    rw [comul_snd, h, LinearMap.mul'_apply, ← Bialgebra.comul_mul]
    rfl

variable (k U) in
/-- The linear forms of `U` are a module algebra of `U^e`. -/
def dualModuleAlgebra :
    Bialgebra.ModuleAlgebra k (Enveloping k U) (WithConv (Module.Dual k U)) where
  act := actDual k U
  act_mul h φ ψ := by
    have h₁ : ∀ t : Enveloping k U ⊗[k] Enveloping k U,
        TensorProduct.map (TensorProduct.lift (actDual k U).toLinearMap)
          (TensorProduct.lift (actDual k U).toLinearMap)
          (TensorProduct.tensorTensorTensorComm k _ _ _ _ (t ⊗ₜ[k] (φ ⊗ₜ[k] ψ))) =
            actDualPair k U t (φ ⊗ₜ[k] ψ) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, LinearMap.add_apply]
      | tmul g h => rfl
    have h₄ : ∀ z, actDual k U h (LinearMap.mul' k _ z) =
        LinearMap.mul' k _ (actDualPair k U (Coalgebra.comul (R := k) h) z) := fun z => by
      induction h using induction_on with
      | zero => simp
      | mul x y => rw [map_mul, Module.End.mul_apply, actDual_snd_mul, actDual_fst_mul,
          Bialgebra.comul_mul, map_mul, Module.End.mul_apply]
      | add g h hg hh => simp only [map_add, LinearMap.add_apply, hg, hh]
    rw [h₁]
    exact h₄ (φ ⊗ₜ[k] ψ)
  act_one h := by
    induction h using induction_on with
    | zero => simp
    | mul x y =>
      refine WithConv.ext (LinearMap.ext fun u => ?_)
      rw [map_mul, Module.End.mul_apply]
      refine (actDual_fst x _ u).trans ((actDual_snd y 1 _).trans ?_)
      rw [Bialgebra.counit_mul, counit_fst, counit_snd]
      simp [mul_comm, mul_left_comm]
    | add g h hg hh => simp only [map_add, LinearMap.add_apply, hg, hh, add_smul]

end Enveloping

namespace RibbonCompletion

variable [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- The matrix coefficients are closed under the product of linear forms. -/
theorem ofConv_mul_mem {φ ψ : WithConv (Module.Dual k U)} (hφ : φ.ofConv ∈ 𝓡.coefficientSpace)
    (hψ : ψ.ofConv ∈ 𝓡.coefficientSpace) : (φ * ψ).ofConv ∈ 𝓡.coefficientSpace := by
  refine Submodule.iSup_induction _
    (motive := fun f => (toConv f * ψ).ofConv ∈ 𝓡.coefficientSpace) hφ ?_ (by simp)
    fun f g hf hg => by
      rw [WithConv.toConv_add, add_mul]
      exact add_mem hf hg
  rintro ⟨V, hV⟩ _ ⟨ω, rfl⟩
  refine Submodule.iSup_induction _ (motive := fun g =>
    (toConv (ω ∘ₗ V.ρ.toLinearMap) * toConv g).ofConv ∈ 𝓡.coefficientSpace) hψ ?_ (by simp)
    fun f g hf hg => by
      rw [WithConv.toConv_add, mul_add]
      exact add_mem hf hg
  rintro ⟨W, hW⟩ _ ⟨η, rfl⟩
  let F : Module.Dual k (Module.End k (V.V ⊗[k] W.V)) :=
    TensorProduct.dualDistrib k _ _ (ω ⊗ₜ[k] η) ∘ₗ
      (homTensorHomEquiv k V.V W.V V.V W.V).symm.toLinearMap
  have hF : ∀ f g, F (TensorProduct.map f g) = ω f * η g := fun f g => by
    have h : (homTensorHomEquiv k V.V W.V V.V W.V).symm (TensorProduct.map f g) = f ⊗ₜ[k] g := by
      rw [LinearEquiv.symm_apply_eq, homTensorHomEquiv_apply]
      rfl
    simp [F, h]
  have h : (toConv (ω ∘ₗ V.ρ.toLinearMap) * toConv (η ∘ₗ W.ρ.toLinearMap)).ofConv =
      𝓡.coefficient (V.tensor W) (𝓡.tensor_mem V W hV hW) F := LinearMap.ext fun u => by
    refine ((ℛ k u).convMul_apply _ _).trans ?_
    refine Eq.trans ?_ (congrArg F (tensorRep_eq_sum V.ρ W.ρ u)).symm
    simp only [map_sum, hF]
    rfl
  exact h ▸ Subtype.coe_prop _

/-- The restricted dual: the matrix coefficients with the product of linear forms. -/
def restrictedDual : Subalgebra k (WithConv (Module.Dual k U)) where
  carrier := {φ | φ.ofConv ∈ 𝓡.coefficientSpace}
  mul_mem' := 𝓡.ofConv_mul_mem
  add_mem' := 𝓡.coefficientSpace.add_mem
  algebraMap_mem' c := by
    have h : (algebraMap k (WithConv (Module.Dual k U)) c).ofConv =
        𝓡.coefficient (FDRep.trivial k U) 𝓡.trivial_mem (LinearMap.applyₗ c) :=
      LinearMap.ext fun u => mul_comm _ _
    rw [Set.mem_ofPred_eq, h]
    exact Subtype.coe_prop _

/-- The restricted dual is preserved by the action of `U^e`. -/
theorem actDual_mem (h : Enveloping k U) {φ : WithConv (Module.Dual k U)}
    (hφ : φ ∈ 𝓡.restrictedDual) : Enveloping.actDual k U h φ ∈ 𝓡.restrictedDual := by
  induction h using Enveloping.induction_on with
  | zero => simp
  | add g h hg hh =>
    rw [map_add]
    exact add_mem hg hh
  | mul x y =>
    refine Submodule.iSup_induction _ (motive := fun f => Enveloping.actDual k U
      (Enveloping.fst k U x * Enveloping.snd k U y) (toConv f) ∈ 𝓡.restrictedDual) hφ ?_ (by simp)
      fun f g hf hg => by
        rw [WithConv.toConv_add, map_add]
        exact add_mem hf hg
    rintro ⟨V, hV⟩ _ ⟨ω, rfl⟩
    have h : (Enveloping.actDual k U (Enveloping.fst k U x * Enveloping.snd k U y)
        (toConv (ω ∘ₗ V.ρ.toLinearMap))).ofConv = 𝓡.coefficient V hV
          (ω ∘ₗ LinearMap.mulLeft k (V.ρ (HopfAlgebra.antipode k x)) ∘ₗ
            LinearMap.mulRight k (V.ρ y)) := LinearMap.ext fun u => by
      rw [map_mul]
      refine (Enveloping.actDual_fst x _ u).trans ((Enveloping.actDual_snd y _ _).trans ?_)
      refine congrArg ω ((map_mul V.ρ _ _).trans ?_)
      rw [map_mul, mul_assoc]
      rfl
    change _ ∈ 𝓡.coefficientSpace
    exact h ▸ Subtype.coe_prop _

/-- The restricted dual is a module algebra of `U^e`, by `((x ⊗ y) ▷ φ) u = φ (S(x) u y)`. -/
def restrictedDualModuleAlgebra :
    Bialgebra.ModuleAlgebra k (Enveloping k U) 𝓡.restrictedDual :=
  (Enveloping.dualModuleAlgebra k U).restrict 𝓡.restrictedDual fun h _ => 𝓡.actDual_mem h

end RibbonCompletion

end Hopf
