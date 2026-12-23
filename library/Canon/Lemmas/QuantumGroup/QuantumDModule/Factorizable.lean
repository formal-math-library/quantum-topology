/-
Factorizable ribbon Hopf algebras of finite dimension.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.CanonicalMatrix
import Canon.Lemmas.QuantumGroup.QuantumDModule.LOperators
import Canon.Lemmas.QuantumGroup.QuantumDModule.OfRibbonElement

/-!
# Factorizable ribbon Hopf algebras

With L-operators, Rosso's map of a factorizable ribbon Hopf algebra is an injective map that takes
the matrix coefficients to the entries of `(ρ_W ⊗ id)(R₂₁ R)`
(`Hopf.RibbonCompletion.IsFactorizable.exists_injective`).  In finite dimension every linear form is
a matrix coefficient (`Hopf.RibbonCompletion.IsFactorizable.coefficientSpace_eq_top`).

For a universal R-matrix in `U ⊗ U` with a ribbon element Rosso's map is the contraction of `R₂₁ R`
(`Hopf.RibbonCompletion.isRossoMap_iff_eq_lid_rTensor`), and `U` is factorizable exactly if the
R-matrix is (`Hopf.RibbonCompletion.isFactorizable_iff_isFactorizable_rMatrix`).
-/

open TensorProduct

universe u

namespace Hopf.RibbonCompletion

/-- With L-operators Rosso's map of a factorizable ribbon Hopf algebra is injective on the matrix
coefficients and has the entries of `(ρ_W ⊗ id)(R₂₁ R)` as values. -/
theorem IsFactorizable.exists_injective {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]
    {𝓡 : RibbonCompletion k U} [𝓡.LOperators] (h : 𝓡.IsFactorizable) :
    ∃ e : 𝓡.coefficientSpace →ₗ[k] U, Function.Injective e ∧
      ∀ W hW ω, e (𝓡.coefficient W hW ω) = entry U ω (𝓡.monodromy W hW) := by
  obtain ⟨-, e, he, h0⟩ := h
  refine ⟨e, LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun f hf => h0 f fun W _ => by
    rw [hf, map_zero]), fun W hW ω =>
      (lid_rTensor_canonicalElement 𝓡 e W hW ω).symm.trans (congrArg (entry U ω) ?_)⟩
  refine LOperators.hasEnoughModules.ext_of_actOn fun Z hZ => (he W Z hW hZ).trans ?_
  rw [monodromy, map_mul, ← rMatrix_eq, ← rMatrixSwap_eq]

variable {k U : Type u} [Field k] [Ring U] [HopfAlgebra k U] [Module.Finite k U]

/-- Every linear form on a factorizable ribbon Hopf algebra of finite dimension is a matrix
coefficient of the class. -/
theorem IsFactorizable.coefficientSpace_eq_top {𝓡 : RibbonCompletion k U} (h : 𝓡.IsFactorizable) :
    𝓡.coefficientSpace = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, h0⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  obtain ⟨x, rfl⟩ := (Module.evalEquiv k U).surjective φ
  refine hφ ?_
  have hx : x = 0 := by
    have := h.1 x (fun W hW => (Module.forall_dual_apply_eq_zero_iff k _).1 fun ω =>
      h0 (𝓡.coefficient W hW ω).2) ⟨U, Algebra.lmul k U⟩
    simpa using LinearMap.congr_fun this (1 : U)
  rw [hx, map_zero]

omit [Module.Finite k U] in
/-- Two linear forms are applied to the legs of a tensor in either order. -/
theorem apply_rid_lTensor (f g : Module.Dual k U) (s : U ⊗[k] U) :
    f (TensorProduct.rid k U (g.lTensor U s)) = g (TensorProduct.lid k U (f.rTensor U s)) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | tmul y z => simp [mul_comm]

section RibbonElement

variable {R : U ⊗[k] U} {v : U} (hv : IsRibbonElement k R v)

/-- **Rosso's map for a universal R-matrix** in `U ⊗ U` is `f ↦ (f ⊗ id)(R₂₁ R)`. -/
theorem isRossoMap_iff_eq_lid_rTensor {e : (ofRibbonElement hv).coefficientSpace →ₗ[k] U} :
    (ofRibbonElement hv).IsRossoMap e ↔ ∀ f, e f = TensorProduct.lid k U
      ((f : Module.Dual k U).rTensor U (TensorProduct.comm k U U R * R)) := by
  have hR (V W : FDRep k U) (hV hW) :
      actOn k V.V U W.ρ (OfRibbonElement.leg V (TensorProduct.comm k U U R * R)) =
        ((ofRibbonElement hv).rMatrixSwap V W hV hW : Module.End k (V.V ⊗[k] W.V)) *
          ((ofRibbonElement hv).rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) := by
    rw [OfRibbonElement.actOn_leg, map_mul, (rMatrix_ofRibbonElement_eq hv V W).1,
      (rMatrix_ofRibbonElement_eq hv V W).2]
  refine ⟨fun h f => ?_, fun h V W hV hW => ?_⟩
  · -- `f` is a matrix coefficient of the regular module
    let V : FDRep k U := ⟨U, Algebra.lmul k U⟩
    let ω : Module.Dual k (Module.End k U) := (f : Module.Dual k U) ∘ₗ LinearMap.applyₗ (1 : U)
    have hf : (f : Module.Dual k U) = ω ∘ₗ V.ρ.toLinearMap :=
      LinearMap.ext fun x => congrArg (f : Module.Dual k U) (mul_one x).symm
    rw [show f = (ofRibbonElement hv).coefficient V trivial ω from Subtype.ext hf,
      ← lid_rTensor_canonicalElement _ e V trivial ω,
      (ofRibbonElement.hasEnoughModules hv).ext_of_actOn fun W hW =>
        (h V W trivial hW).trans (hR V W trivial hW).symm]
    exact lid_rTensor_rTensor ω V.ρ.toLinearMap _
  · rw [← hR]
    exact congrArg _ (lid_rTensor_ext fun ω => (lid_rTensor_canonicalElement _ e V hV ω).trans
      ((h _).trans (lid_rTensor_rTensor ω V.ρ.toLinearMap _).symm))

/-- **The two notions of a factorizable Hopf algebra agree** for a universal R-matrix in `U ⊗ U`
with a ribbon element. -/
theorem isFactorizable_iff_isFactorizable_rMatrix :
    (ofRibbonElement hv).IsFactorizable ↔ Hopf.IsFactorizable k R := by
  let F : Module.Dual k U →ₗ[k] U := (TensorProduct.lid k U).toLinearMap ∘ₗ
    LinearMap.applyₗ (TensorProduct.comm k U U R * R) ∘ₗ LinearMap.rTensorHom (R := k) U
  let G : Module.Dual k U →ₗ[k] U := (TensorProduct.rid k U).toLinearMap ∘ₗ
    LinearMap.applyₗ (TensorProduct.comm k U U R * R) ∘ₗ LinearMap.lTensorHom (R := k) U
  have hFG : ∀ f g : Module.Dual k U, f (G g) = g (F f) := fun f g => apply_rid_lTensor f g _
  refine ⟨fun h => ⟨hv.toIsUniversalRMatrix, ?_⟩, fun h => ⟨fun x hx W => hx W trivial,
    F ∘ₗ Submodule.subtype _, (isRossoMap_iff_eq_lid_rTensor hv).2 fun _ => rfl, fun f hf => ?_⟩⟩
  · have hO := h.coefficientSpace_eq_top
    obtain ⟨-, e, he, h0⟩ := h
    have hr := Subspace.dual_finrank_eq (K := k) (V := U)
    have hF : Function.Injective F := (injective_iff_map_eq_zero F).2 fun f hf => by
      have h1 : e ⟨f, hO ▸ Submodule.mem_top⟩ = 0 :=
        ((isRossoMap_iff_eq_lid_rTensor hv).1 he _).trans hf
      exact congrArg Subtype.val (h0 _ fun W _ => by rw [h1, map_zero])
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr] at hF
    have hG : Function.Injective G := (injective_iff_map_eq_zero G).2 fun g hg =>
      LinearMap.ext fun x => by
        obtain ⟨f, rfl⟩ := hF x
        exact (hFG f g).symm.trans ((congrArg f hg).trans (map_zero f))
    exact ⟨hG, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hr).1 hG⟩
  · refine Subtype.ext (LinearMap.ext fun x => ?_)
    obtain ⟨g, rfl⟩ := h.bijective.2 x
    have h0 : F f = 0 := ofRibbonElement.hasEnoughModules hv _ hf
    show (f : Module.Dual k U) (G g) = 0
    rw [hFG, h0, map_zero]

/-- A factorizable universal R-matrix in `U ⊗ U` with a ribbon element makes `U` factorizable. -/
theorem isFactorizable_ofRibbonElement (hR : Hopf.IsFactorizable k R) :
    (ofRibbonElement hv).IsFactorizable :=
  (isFactorizable_iff_isFactorizable_rMatrix hv).2 hR

end RibbonElement

end Hopf.RibbonCompletion
