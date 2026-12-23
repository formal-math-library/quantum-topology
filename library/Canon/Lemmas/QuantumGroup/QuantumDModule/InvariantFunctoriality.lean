/-
Functoriality of the invariants of a quantum D-module in the module.
-/
import Canon.Lemmas.BraidGroup.PuncturedTorus.Generation
import Canon.Lemmas.QuantumGroup.QuantumDModule.InvariantAction

/-!
# Functoriality of the invariants of a quantum D-module

A linear map `f : M → M'` of quantum D-modules induces `id ⊗ f` on `Z ⊗ M`.  It carries
invariants to invariants (`lTensor_mem_momentInvariants`) and commutes with any two actions of
the elliptic braid group given on the generators by the braidings and by `∂_A`, `∂_B`
(`EllipticDouble.lTensor_braidGroup_action`): so the action is a functor from quantum D-modules
to representations of the braid group.
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  {M : Type*} [AddCommGroup M] [Module k M] {M' : Type*} [AddCommGroup M'] [Module k M']

section lastFactor

variable {X : Type*} [Ring X] [Algebra k X] (α : X →ₐ[k] Module.End k M)
  (β : X →ₐ[k] Module.End k M') {f : M →ₗ[k] M'}

/-- The action of a matrix over `X` is natural in the `X`-module. -/
theorem actOn_comp_lTensor {W : Type*} [AddCommGroup W] [Module k W]
    (hf : ∀ x, f ∘ₗ α x = β x ∘ₗ f) (e : Module.End k W ⊗[k] X) :
    f.lTensor W ∘ₗ actOn k W X α e = actOn k W X β e ∘ₗ f.lTensor W := by
  induction e with
  | zero => simp
  | add a b ha hb => simp [LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | tmul g x =>
    refine TensorProduct.ext' fun w m => ?_
    have := LinearMap.congr_fun (hf x) m
    simp_all [actOn_tmul]

/-- The operator on the last factor and the module is natural in the module. -/
theorem lTensor_lastFactorOperator (hf : ∀ x, f ∘ₗ α x = β x ∘ₗ f) (V : FDRep k U) (n : ℕ)
    (e : Module.End k V.V ⊗[k] X) (z : (tensorPower V (n + 1)).V ⊗[k] M) :
    f.lTensor (tensorPower V (n + 1)).V (lastFactorOperator α V n e z) =
      lastFactorOperator β V n e (f.lTensor (tensorPower V (n + 1)).V z) := by
  change f.lTensor ((tensorPower V n).V ⊗[k] V.V)
      ((TensorProduct.assoc k (tensorPower V n).V V.V M).symm
        ((actOn k V.V X α e).lTensor (tensorPower V n).V
          (TensorProduct.assoc k (tensorPower V n).V V.V M z))) =
    (TensorProduct.assoc k (tensorPower V n).V V.V M').symm
      ((actOn k V.V X β e).lTensor (tensorPower V n).V
        (TensorProduct.assoc k (tensorPower V n).V V.V M'
          (f.lTensor ((tensorPower V n).V ⊗[k] V.V) z)))
  simp only [LinearMap.lTensor_tensor, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  rw [← LinearMap.comp_apply (f := (f.lTensor V.V).lTensor _), ← LinearMap.lTensor_comp,
    actOn_comp_lTensor α β hf e, LinearMap.lTensor_comp, LinearMap.comp_apply]
  erw [LinearEquiv.apply_symm_apply]
  rfl

end lastFactor

section Naturality

variable {σ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M}
  {τ : (locallyFinitePart k U).1 →ₐ[k] Module.End k M'} {f : M →ₗ[k] M'}

/-- The action of `U'` is natural in the module over `U'`. -/
theorem momentAction_comp_lTensor (hf : ∀ x, f ∘ₗ σ x = τ x ∘ₗ f) (Z : FDRep k U)
    (x : (locallyFinitePart k U).1) :
    f.lTensor Z.V ∘ₗ momentAction σ Z x = momentAction τ Z x ∘ₗ f.lTensor Z.V := by
  change f.lTensor Z.V ∘ₗ Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map Z.ρ σ ((locallyFinitePart k U).2.1.coact x)) =
    Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
      (Algebra.TensorProduct.map Z.ρ τ ((locallyFinitePart k U).2.1.coact x)) ∘ₗ f.lTensor Z.V
  generalize (locallyFinitePart k U).2.1.coact x = t
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
  | tmul y x =>
    exact TensorProduct.ext' fun w m =>
      congrArg (Z.ρ y w ⊗ₜ[k] ·) (LinearMap.congr_fun (hf x) m)

/-- A map of modules over `U'` carries invariants to invariants. -/
theorem lTensor_mem_momentInvariants (hf : ∀ x, f ∘ₗ σ x = τ x ∘ₗ f) {Z : FDRep k U}
    {z : Z.V ⊗[k] M} (hz : z ∈ momentInvariants σ Z) :
    f.lTensor Z.V z ∈ momentInvariants τ Z := fun x => by
  rw [← LinearMap.comp_apply, ← momentAction_comp_lTensor hf, LinearMap.comp_apply, hz x, map_smul]

end Naturality

variable {𝓡} (α : 𝓡.EllipticDouble →ₐ[k] Module.End k M)
  (β : 𝓡.EllipticDouble →ₐ[k] Module.End k M') {f : M →ₗ[k] M'}
  {μ : (locallyFinitePart k U).1 →ₐ[k] 𝓡.EllipticDouble}

variable (𝓡) in
/-- The braiding of two tensor factors is natural in the module. -/
theorem lTensor_braidOperator (V : FDRep k U) (hV : 𝓡.category V) (n i : ℕ) (f : M →ₗ[k] M')
    (z : (tensorPower V n).V ⊗[k] M) :
    f.lTensor (tensorPower V n).V (𝓡.braidOperator M V hV n i z) =
      𝓡.braidOperator M' V hV n i (f.lTensor (tensorPower V n).V z) := by
  simp only [braidOperator, ← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
    LinearMap.rTensor_comp_lTensor]

namespace EllipticDouble

/-- **Functoriality of the action.** A map of quantum D-modules intertwines the actions of the
elliptic braid group on the invariants: the values on the generators determine the action. -/
theorem lTensor_braidGroup_action {hole : Prop} (hf : ∀ x, f ∘ₗ α x = β x ∘ₗ f) (V : FDRep k U)
    (hV : 𝓡.category V) (n : ℕ) :
    let P := tensorPower V (n + 1)
    let invM := momentInvariants (α.comp μ) P
    let invN := momentInvariants (β.comp μ) P
    ∀ (ρ : EllipticBraid.PuncturedTorusBraidGroup hole (n + 1) →* (invM ≃ₗ[k] invM))
      (ρ' : EllipticBraid.PuncturedTorusBraidGroup hole (n + 1) →* (invN ≃ₗ[k] invN)),
      (∀ z : invM,
        (∀ i : Fin (n + 1 - 1), (ρ (EllipticBraid.exchange hole i) z : P.V ⊗[k] M) =
            𝓡.braidOperator M V hV (n + 1) i z) ∧
          (ρ (EllipticBraid.horizontalLoop hole (Fin.last n)) z : P.V ⊗[k] M) =
            lastFactorOperator α V n (matA 𝓡 V hV) z ∧
          (ρ (EllipticBraid.verticalLoop hole (Fin.last n)) z : P.V ⊗[k] M) =
            lastFactorOperator α V n (matB 𝓡 V hV) z) →
      (∀ z : invN,
        (∀ i : Fin (n + 1 - 1), (ρ' (EllipticBraid.exchange hole i) z : P.V ⊗[k] M') =
            𝓡.braidOperator M' V hV (n + 1) i z) ∧
          (ρ' (EllipticBraid.horizontalLoop hole (Fin.last n)) z : P.V ⊗[k] M') =
            lastFactorOperator β V n (matA 𝓡 V hV) z ∧
          (ρ' (EllipticBraid.verticalLoop hole (Fin.last n)) z : P.V ⊗[k] M') =
            lastFactorOperator β V n (matB 𝓡 V hV) z) →
      ∀ g (z : invM) (z' : invN), (z' : P.V ⊗[k] M') = f.lTensor P.V z →
        (ρ' g z' : P.V ⊗[k] M') = f.lTensor P.V (ρ g z) := by
  intro P invM invN ρ ρ' hρ hρ' g
  induction (EllipticBraid.closure_standard_generators n).symm ▸ Subgroup.mem_top g using
      Subgroup.closure_induction with
  | mem g hg =>
    intro z z' hz
    rcases hg with ⟨i, rfl⟩ | rfl | rfl
    · rw [(hρ z).1, (hρ' z').1, hz]
      exact (lTensor_braidOperator 𝓡 V hV _ _ f _).symm
    · rw [(hρ z).2.1, (hρ' z').2.1, hz]
      exact (lTensor_lastFactorOperator α β hf V n _ _).symm
    · rw [(hρ z).2.2, (hρ' z').2.2, hz]
      exact (lTensor_lastFactorOperator α β hf V n _ _).symm
  | one => intro z z' hz; rw [map_one, map_one]; exact hz
  | mul g h _ _ hg hh =>
    intro z z' hz
    rw [map_mul, map_mul]
    exact hg _ _ (hh z z' hz)
  | inv g _ hg =>
    intro z z' hz
    obtain ⟨w, rfl⟩ := (ρ g).surjective z
    obtain ⟨w', rfl⟩ := (ρ' g).surjective z'
    have h := hg w ⟨_, lTensor_mem_momentInvariants (fun x => hf (μ x)) w.2⟩ rfl
    have hw : w' = ⟨_, lTensor_mem_momentInvariants (fun x => hf (μ x)) w.2⟩ :=
      (ρ' g).injective (Subtype.ext (hz.trans h.symm))
    rw [map_inv, map_inv]
    simp [hw]

end EllipticDouble

end Hopf.RibbonCompletion
