/-
The exchange of the factors of a tensor product with the sign of the parities of the weights.
-/
import Canon.Lemmas.QuantumGroup.ClassicalWeights
import Mathlib.Algebra.DirectSum.Module

/-!
# The exchange of two factors with a sign

The parity of a weight is that of its pairing with a coweight that is two on every simple root.  The
exchange `v ⊗ w ↦ (-1) ^ (|v| |w|) w ⊗ v` of the factors of a tensor product is another symmetry of
the tensor category of the representations of a reductive group, with which the plain exchange can
be confused.

## Main definitions and results

* `QuantumGroup.ReductiveDatum.envelopingAlgebra.paritySign`: the operator that multiplies a weight
  vector by the sign of its parity.
* `QuantumGroup.signedExchange`: the exchange with the sign.
-/

noncomputable section

open TensorProduct

namespace QuantumGroup

section Exchange

variable {k U V W X : Type*} [Field k] [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]

/-- The exchange of the factors with a sign, for two vector spaces with involutions `σ` and `τ`: the
sign is `-1` on the product of the two spaces of odd vectors. -/
def signedExchange (σ : Module.End k V) (τ : Module.End k W) : V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  (TensorProduct.comm k V W).toLinearMap ∘ₗ ((2⁻¹ : k) • (LinearMap.id +
    TensorProduct.map σ LinearMap.id + TensorProduct.map LinearMap.id τ - TensorProduct.map σ τ))

variable {υ : Module.End k U} {σ : Module.End k V} {τ : Module.End k W}

theorem signedExchange_tmul (v : V) (w : W) : signedExchange σ τ (v ⊗ₜ w) =
    (2⁻¹ : k) • (w ⊗ₜ[k] v + w ⊗ₜ σ v + τ w ⊗ₜ v - τ w ⊗ₜ σ v) := by
  simp [signedExchange]

/-- The exchange with the sign is its own inverse. -/
theorem signedExchange_comp [CharZero k] (hσ : ∀ v, σ (σ v) = v) (hτ : ∀ w, τ (τ w) = w) :
    signedExchange τ σ ∘ₗ signedExchange σ τ = LinearMap.id :=
  TensorProduct.ext' fun v w => by
    simp only [LinearMap.comp_apply, signedExchange_tmul, map_smul, map_add, map_sub, hσ, hτ,
      LinearMap.id_apply]
    module

/-- The exchange with the sign is natural in the second factor. -/
theorem signedExchange_comp_map_right {τ' : Module.End k X} {f : W →ₗ[k] X}
    (hf : ∀ w, f (τ w) = τ' (f w)) : signedExchange σ τ' ∘ₗ TensorProduct.map LinearMap.id f =
      TensorProduct.map f LinearMap.id ∘ₗ signedExchange σ τ :=
  TensorProduct.ext' fun v w => by simp [signedExchange_tmul, hf]

/-- The exchange with the sign is natural in the first factor. -/
theorem signedExchange_comp_map_left {τ' : Module.End k X} {f : W →ₗ[k] X}
    (hf : ∀ w, f (τ w) = τ' (f w)) : signedExchange τ' σ ∘ₗ TensorProduct.map f LinearMap.id =
      TensorProduct.map LinearMap.id f ∘ₗ signedExchange τ σ :=
  TensorProduct.ext' fun v w => by simp [signedExchange_tmul, hf]

/-- The first hexagon. -/
theorem signedExchange_hexagon [CharZero k] (hσ : ∀ v, σ (σ v) = v) (v : V) (w : W) (u : U) :
    TensorProduct.assoc k W U V (signedExchange σ (TensorProduct.map τ υ) (v ⊗ₜ (w ⊗ₜ u))) =
      TensorProduct.map LinearMap.id (signedExchange σ υ) (TensorProduct.assoc k W V U
        (TensorProduct.map (signedExchange σ τ) LinearMap.id ((v ⊗ₜ w) ⊗ₜ u))) := by
  simp only [signedExchange_tmul, TensorProduct.map_tmul, TensorProduct.add_tmul,
    TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', map_smul, map_add, map_sub, hσ,
    TensorProduct.assoc_tmul, LinearMap.id_apply, TensorProduct.tmul_add, TensorProduct.tmul_sub,
    TensorProduct.tmul_smul]
  module

/-- The second hexagon. -/
theorem signedExchange_hexagon_symm [CharZero k] (hυ : ∀ u, υ (υ u) = u) (v : V) (w : W) (u : U) :
    (TensorProduct.assoc k U V W).symm (signedExchange (TensorProduct.map σ τ) υ ((v ⊗ₜ w) ⊗ₜ u)) =
      TensorProduct.map (signedExchange σ υ) LinearMap.id ((TensorProduct.assoc k V U W).symm
        (TensorProduct.map LinearMap.id (signedExchange τ υ) (v ⊗ₜ (w ⊗ₜ u)))) := by
  simp only [signedExchange_tmul, TensorProduct.map_tmul, TensorProduct.add_tmul,
    TensorProduct.sub_tmul, ← TensorProduct.smul_tmul', map_smul, map_add, map_sub, hυ,
    TensorProduct.assoc_symm_tmul, LinearMap.id_apply, TensorProduct.tmul_add,
    TensorProduct.tmul_sub, TensorProduct.tmul_smul]
  module

end Exchange

namespace ReductiveDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

/-- A coweight that is two on every simple root, if there is one. -/
def parityCoweight : Λ →+ ℤ :=
  open Classical in if h : ∃ μ : Λ →+ ℤ, ∀ i, μ (G.root i) = 2 then h.choose else 0

theorem even_parityCoweight_root (i : I) : Even (G.parityCoweight (G.root i)) := by
  unfold parityCoweight
  split_ifs with h
  · rw [h.choose_spec i]
    exact even_two
  · simp

namespace envelopingAlgebra

variable {G} {k : Type*} [Field k] [CharZero k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] (ρ : G.envelopingAlgebra k →ₐ[k] Module.End k V)
  (σ : G.envelopingAlgebra k →ₐ[k] Module.End k W)

/-- The sign of the parity of a weight. -/
def sign (G : ReductiveDatum I Λ) (k : Type*) [Field k] (x : Λ) : k :=
  ((G.parityCoweight x).negOnePow : ℤ)

omit [CharZero k] in
theorem sign_add (x y : Λ) : sign G k (x + y) = sign G k x * sign G k y := by
  simp [sign, Int.negOnePow_add]

omit [CharZero k] in
theorem sign_root (i : I) : sign G k (G.root i) = 1 := by
  simp [sign, Int.negOnePow_even _ (G.even_parityCoweight_root i)]

omit [CharZero k] in
theorem sign_mul_self (x : Λ) : sign G k x * sign G k x = 1 := by
  rw [← sign_add]
  simp [sign, Int.negOnePow_add]

variable {ρ} in
/-- Linear maps that agree on the weight vectors are equal. -/
theorem linearMap_ext (h : ⨆ x, weightSpace G k ρ x = ⊤) {f g : V →ₗ[k] W}
    (hfg : ∀ x, ∀ v ∈ weightSpace G k ρ x, f v = g v) : f = g := by
  have hle : ⨆ x, weightSpace G k ρ x ≤ LinearMap.eqLocus f g := iSup_le fun x v hv => hfg x v hv
  rw [h] at hle
  exact LinearMap.ext fun v => hle Submodule.mem_top

/-- There is an operator that multiplies the vectors of weight `x` by the sign of `x`. -/
theorem exists_paritySign (h : ⨆ x, weightSpace G k ρ x = ⊤) :
    ∃ P : Module.End k V, ∀ x, ∀ v ∈ weightSpace G k ρ x, P v = sign G k x • v := by
  classical
  have hi := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (iSupIndep_weightSpace ρ) h
  refine ⟨DirectSum.toModule k Λ V (fun x => sign G k x • (weightSpace G k ρ x).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace G k ρ)) hi).symm.toLinearMap,
    fun x v hv => ?_⟩
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace G k ρ)) hi).symm v =
      DirectSum.lof k Λ (fun x => weightSpace G k ρ x) x ⟨v, hv⟩ :=
    (LinearEquiv.symm_apply_eq _).2
      (DirectSum.coeLinearMap_lof (weightSpace G k ρ) x (⟨v, hv⟩ : weightSpace G k ρ x)).symm
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, e, DirectSum.toModule_lof]
  rfl

/-- The operator that multiplies the vectors of weight `x` by the sign of `x`. -/
def paritySign (h : ⨆ x, weightSpace G k ρ x = ⊤) : Module.End k V :=
  (exists_paritySign ρ h).choose

variable {ρ σ}

theorem paritySign_of_mem (h : ⨆ x, weightSpace G k ρ x = ⊤) {x : Λ} {v : V}
    (hv : v ∈ weightSpace G k ρ x) : paritySign ρ h v = sign G k x • v :=
  (exists_paritySign ρ h).choose_spec x v hv

theorem paritySign_paritySign (h : ⨆ x, weightSpace G k ρ x = ⊤) (v : V) :
    paritySign ρ h (paritySign ρ h v) = v := by
  have e : paritySign ρ h * paritySign ρ h = 1 := linearMap_ext h fun x v hv => by
    rw [Module.End.mul_apply, paritySign_of_mem h hv, map_smul, paritySign_of_mem h hv, smul_smul,
      sign_mul_self, one_smul, Module.End.one_apply]
  exact LinearMap.congr_fun e v

/-- Equivariant maps commute with the signs of the parities. -/
theorem map_paritySign (h : ⨆ x, weightSpace G k ρ x = ⊤) (h' : ⨆ x, weightSpace G k σ x = ⊤)
    {f : V →ₗ[k] W} (hf : Hopf.IsRepHom ρ σ f) (v : V) :
    f (paritySign ρ h v) = paritySign σ h' (f v) := by
  have e : f ∘ₗ paritySign ρ h = paritySign σ h' ∘ₗ f := linearMap_ext h fun x v hv => by
    have hfv : f v ∈ weightSpace G k σ x :=
      mem_weightSpace.2 fun μ => by rw [← hf.apply, mem_weightSpace.1 hv μ, map_smul]
    rw [LinearMap.comp_apply, LinearMap.comp_apply, paritySign_of_mem h hv, map_smul,
      paritySign_of_mem h' hfv]
  exact LinearMap.congr_fun e v

/-- The signs of the parities commute with the action. -/
theorem isRepHom_paritySign (h : ⨆ x, weightSpace G k ρ x = ⊤) :
    Hopf.IsRepHom ρ ρ (paritySign ρ h) := by
  have key : ∀ a : G.envelopingAlgebra k, (∀ x, ∀ v ∈ weightSpace G k ρ x, ∃ y,
      sign G k y = sign G k x ∧ ρ a v ∈ weightSpace G k ρ y) →
      ∀ v, paritySign ρ h (ρ a v) = ρ a (paritySign ρ h v) := fun a ha => by
    have e : paritySign ρ h ∘ₗ ρ a = ρ a ∘ₗ paritySign ρ h := linearMap_ext h fun x v hv => by
      obtain ⟨y, hy, hav⟩ := ha x v hv
      rw [LinearMap.comp_apply, LinearMap.comp_apply, paritySign_of_mem h hv, map_smul,
        paritySign_of_mem h hav, hy]
    exact LinearMap.congr_fun e
  have hneg : ∀ i x, sign G k (x - G.root i) = sign G k x := fun i x => by
    rw [← mul_one (sign G k (x - G.root i)), ← sign_root (G := G) (k := k) i, ← sign_add,
      sub_add_cancel]
  exact isRepHom_of_generators _
    (fun μ => key _ fun x v hv => ⟨x, rfl, by
      rw [mem_weightSpace.1 hv μ]
      exact Submodule.smul_mem _ _ hv⟩)
    (fun i => key _ fun x v hv => ⟨x + G.root i, by rw [sign_add, sign_root, mul_one],
      ι_e_mem_weightSpace ρ i hv⟩)
    (fun i => key _ fun x v hv => ⟨x - G.root i, hneg i x, ι_f_mem_weightSpace ρ i hv⟩)

/-- Weights add in a tensor product. -/
theorem tmul_mem_weightSpace {x y : Λ} {v : V} {w : W} (hv : v ∈ weightSpace G k ρ x)
    (hw : w ∈ weightSpace G k σ y) :
    v ⊗ₜ[k] w ∈ weightSpace G k (Hopf.tensorRep ρ σ) (x + y) := by
  refine mem_weightSpace.2 fun μ => ?_
  rw [Hopf.tensorRep_of_comul_eq (g := 1) ρ σ (comul_ι G k _), map_one, LinearMap.add_apply,
    TensorProduct.map_tmul, TensorProduct.map_tmul, Module.End.one_apply, LinearMap.id_apply,
    mem_weightSpace.1 hv μ, mem_weightSpace.1 hw μ, map_add, Int.cast_add, add_smul,
    TensorProduct.smul_tmul', TensorProduct.tmul_smul]

/-- The signs of the parities on a tensor product. -/
theorem paritySign_tensorRep (h : ⨆ x, weightSpace G k ρ x = ⊤) (h' : ⨆ x, weightSpace G k σ x = ⊤)
    (h'' : ⨆ x, weightSpace G k (Hopf.tensorRep ρ σ) x = ⊤) :
    paritySign (Hopf.tensorRep ρ σ) h'' = TensorProduct.map (paritySign ρ h) (paritySign σ h') :=
  TensorProduct.ext (linearMap_ext h fun x v hv => linearMap_ext h' fun y w hw => by
    change paritySign (Hopf.tensorRep ρ σ) h'' (v ⊗ₜ w) = paritySign ρ h v ⊗ₜ paritySign σ h' w
    rw [paritySign_of_mem h'' (tmul_mem_weightSpace hv hw), paritySign_of_mem h hv,
      paritySign_of_mem h' hw, sign_add, TensorProduct.smul_tmul_smul])

/-- The exchange with the sign of the parities commutes with the action if the plain exchange
does. -/
theorem isRepHom_signedExchange (h : ⨆ x, weightSpace G k ρ x = ⊤)
    (h' : ⨆ x, weightSpace G k σ x = ⊤)
    (hc : Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep σ ρ)
      (TensorProduct.comm k V W).toLinearMap) :
    Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep σ ρ)
      (signedExchange (paritySign ρ h) (paritySign σ h')) := by
  refine hc.comp fun a => ?_
  have h1 := (isRepHom_paritySign h).tensor (Hopf.IsRepHom.id σ) a
  have h2 := (Hopf.IsRepHom.id ρ).tensor (isRepHom_paritySign h') a
  have h3 := (isRepHom_paritySign h).tensor (isRepHom_paritySign h') a
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.sub_comp, LinearMap.comp_sub, h1, h2, h3, LinearMap.id_comp, LinearMap.comp_id]

end envelopingAlgebra

end ReductiveDatum

end QuantumGroup

end
