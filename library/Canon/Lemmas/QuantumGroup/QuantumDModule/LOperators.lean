/-
The L-operators of a universal R-matrix.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonRMatrix
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# L-operators

The L-operators `L⁺_V = (ρ_V ⊗ id) R` and `L⁻_V = (ρ_V ⊗ id) R₂₁` of a ribbon completion lie in
`End V ⊗ U`.  An identity in `E ⊗ U` or in `E ⊗ (U ⊗ U)`, for `E` finite-dimensional, holds once it
holds on the modules of the class (`HasEnoughModules.ext_of_lTensor`,
`HasEnoughModules.ext_of_lTensor_map`). So the axioms of a universal R-matrix on pairs of modules
give those with one or two legs in `U`.
-/

open TensorProduct

namespace Hopf.RibbonCompletion

section Separation

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {E : Type*} [AddCommGroup E] [Module k E]

/-- If the class has enough modules, an element of `E ⊗ U` is determined by its values at the
vectors of the modules. -/
theorem HasEnoughModules.ext_of_applyₗ (h : 𝓡.HasEnoughModules) {s t : E ⊗[k] U}
    (hst : ∀ W, 𝓡.category W → ∀ w : W.V,
      (LinearMap.applyₗ w ∘ₗ W.ρ.toLinearMap).lTensor E s =
        (LinearMap.applyₗ w ∘ₗ W.ρ.toLinearMap).lTensor E t) : s = t := by
  classical
  let b := Module.Basis.ofVectorSpace k E
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective (Finsupp.ext fun i => ?_)
  refine sub_eq_zero.1 (h _ fun W hW => LinearMap.ext fun w => ?_)
  have e : ∀ s : E ⊗[k] U, W.ρ (TensorProduct.equivFinsuppOfBasisLeft b s i) w =
      TensorProduct.equivFinsuppOfBasisLeft b
        ((LinearMap.applyₗ w ∘ₗ W.ρ.toLinearMap).lTensor E s) i := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul x u => simp [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, Finsupp.add_apply, hp, hq]
  rw [map_sub, LinearMap.sub_apply, e, e, hst W hW, sub_self, LinearMap.zero_apply]

/-- If the class has enough modules, an element of `E ⊗ U` is determined by its actions on them. -/
theorem HasEnoughModules.ext_of_lTensor (h : 𝓡.HasEnoughModules) {s t : E ⊗[k] U}
    (hst : ∀ W, 𝓡.category W → W.ρ.toLinearMap.lTensor E s = W.ρ.toLinearMap.lTensor E t) :
    s = t :=
  h.ext_of_applyₗ fun W hW w => by
    rw [LinearMap.lTensor_comp_apply, LinearMap.lTensor_comp_apply, hst W hW]

/-- If the class has enough modules, an element of `E ⊗ (U ⊗ U)` is determined by its actions on the
pairs of modules. -/
theorem HasEnoughModules.ext_of_lTensor_map (h : 𝓡.HasEnoughModules) {s t : E ⊗[k] (U ⊗[k] U)}
    (hst : ∀ V W, 𝓡.category V → 𝓡.category W →
      (TensorProduct.map V.ρ.toLinearMap W.ρ.toLinearMap).lTensor E s =
        (TensorProduct.map V.ρ.toLinearMap W.ρ.toLinearMap).lTensor E t) : s = t := by
  refine (TensorProduct.assoc k E U U).symm.injective (h.ext_of_lTensor fun W hW => ?_)
  let j : (E ⊗[k] U) ⊗[k] Module.End k W.V ≃ₗ[k] (E ⊗[k] Module.End k W.V) ⊗[k] U :=
    TensorProduct.rightComm k E U (Module.End k W.V)
  refine j.injective (h.ext_of_lTensor fun V hV => ?_)
  have e : ∀ s : E ⊗[k] (U ⊗[k] U), V.ρ.toLinearMap.lTensor (E ⊗[k] Module.End k W.V)
      (j (W.ρ.toLinearMap.lTensor (E ⊗[k] U) ((TensorProduct.assoc k E U U).symm s))) =
      TensorProduct.rightComm k E (Module.End k V.V) (Module.End k W.V)
        ((TensorProduct.assoc k E _ _).symm
          ((TensorProduct.map V.ρ.toLinearMap W.ρ.toLinearMap).lTensor E s)) := fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul x t =>
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
      | tmul a c => simp [j]
  rw [e, e, hst V W hV hW]

end Separation

section Action

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- The operator of an element of `End V ⊗ X` at a pure tensor. -/
theorem actOn_apply_tmul {V X M : Type*} [AddCommGroup V] [Module k V] [Ring X] [Algebra k X]
    [AddCommGroup M] [Module k M] (α : X →ₐ[k] Module.End k M) (T : Module.End k V ⊗[k] X) (v : V)
    (w : M) : actOn k V X α T (v ⊗ₜ[k] w) =
      (LinearMap.applyₗ w ∘ₗ α.toLinearMap).lTensor V ((LinearMap.applyₗ v).rTensor X T) := by
  induction T using TensorProduct.induction_on with
  | zero => simp
  | tmul f x => rfl
  | add p r hp hr => simp only [map_add, LinearMap.add_apply, hp, hr]

/-- A tensor in `Hom(V, V') ⊗ U` as a map `V ⊗ W → V' ⊗ W`, for a module `W`. -/
private noncomputable def homOn (V V' : Type*) [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] (W : FDRep k U) : (V →ₗ[k] V') ⊗[k] U →ₗ[k] V ⊗[k] W.V →ₗ[k] V' ⊗[k] W.V :=
  TensorProduct.homTensorHomMap (RingHom.id k) V W.V V' W.V ∘ₗ W.ρ.toLinearMap.lTensor _

private theorem homOn_tmul {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] (W : FDRep k U) (f : V →ₗ[k] V') (u : U) :
    homOn V V' W (f ⊗ₜ[k] u) = TensorProduct.map f (W.ρ u) := rfl

private theorem homOn_eq_actOn {V : Type*} [AddCommGroup V] [Module k V] (W : FDRep k U)
    (t : Module.End k V ⊗[k] U) : homOn V V W t = actOn k V U W.ρ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem homOn_llcomp {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] (W : FDRep k U) (f : V →ₗ[k] V') (t : Module.End k V ⊗[k] U) :
    homOn V V' W ((LinearMap.llcomp k V V V' f).rTensor U t) =
      LinearMap.rTensor W.V f ∘ₗ actOn k V U W.ρ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g u => exact TensorProduct.ext' fun v w => by simp [homOn_tmul, actOn_tmul]
  | add p q hp hq => simp only [map_add, LinearMap.comp_add, hp, hq]

private theorem homOn_lcomp {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V']
    [Module k V'] (W : FDRep k U) (f : V →ₗ[k] V') (t : Module.End k V' ⊗[k] U) :
    homOn V V' W ((LinearMap.lcomp k V' f).rTensor U t) =
      actOn k V' U W.ρ t ∘ₗ LinearMap.rTensor W.V f := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g u => exact TensorProduct.ext' fun v w => by simp [homOn_tmul, actOn_tmul]
  | add p q hp hq => simp only [map_add, LinearMap.add_comp, hp, hq]

/-- An element of `End V ⊗ U` that is natural in `V` gives operators on `V ⊗ W` that are natural in
both modules. -/
theorem map_comp_actOn {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']
    {W W' : FDRep k U} {f : V →ₗ[k] V'} {g : W.V →ₗ[k] W'.V} (hg : IsRepHom W.ρ W'.ρ g)
    {s : Module.End k V ⊗[k] U} {t : Module.End k V' ⊗[k] U}
    (h : (LinearMap.llcomp k V V V' f).rTensor U s = (LinearMap.lcomp k V' f).rTensor U t) :
    TensorProduct.map f g ∘ₗ actOn k V U W.ρ s =
      actOn k V' U W'.ρ t ∘ₗ TensorProduct.map f g := by
  have e : ∀ s : Module.End k V ⊗[k] U,
      LinearMap.lTensor V g ∘ₗ actOn k V U W.ρ s = actOn k V U W'.ρ s ∘ₗ LinearMap.lTensor V g := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul a u =>
      exact TensorProduct.ext' fun v w => by
        simpa [actOn_tmul] using congrArg (a v ⊗ₜ[k] ·) (LinearMap.congr_fun (hg u) w)
    | add p q hp hq => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hp, hq]
  rw [← LinearMap.rTensor_comp_lTensor, LinearMap.comp_assoc, e, ← LinearMap.comp_assoc,
    ← homOn_llcomp, h, homOn_lcomp, LinearMap.comp_assoc]

variable {𝓡 : RibbonCompletion k U}

private theorem HasEnoughModules.ext_of_homOn (h : 𝓡.HasEnoughModules) {V V' : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [AddCommGroup V'] [Module k V']
    [FiniteDimensional k V'] {s t : (V →ₗ[k] V') ⊗[k] U}
    (hst : ∀ W, 𝓡.category W → homOn V V' W s = homOn V V' W t) : s = t :=
  h.ext_of_lTensor fun W hW => (homTensorHomEquiv k V W.V V' W.V).injective <| by
    rw [homTensorHomEquiv_apply, homTensorHomEquiv_apply]
    exact hst W hW

/-- If the class has enough modules, an element of `End V ⊗ U`, `V` finite-dimensional, is
determined by the operators that it gives on `V ⊗ W` for the modules `W` of the class. -/
theorem HasEnoughModules.ext_of_actOn (h : 𝓡.HasEnoughModules) {V : Type*} [AddCommGroup V]
    [Module k V] [FiniteDimensional k V] {s t : Module.End k V ⊗[k] U}
    (hst : ∀ W, 𝓡.category W → actOn k V U W.ρ s = actOn k V U W.ρ t) : s = t :=
  h.ext_of_homOn fun W hW => by rw [homOn_eq_actOn, homOn_eq_actOn, hst W hW]

variable (k) in
/-- A tensor of three endomorphisms as an endomorphism of the tensor product. -/
private noncomputable def endThreefold (V W W' : Type*) [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W'] :
    Module.End k V ⊗[k] (Module.End k W ⊗[k] Module.End k W') →ₗ[k]
      Module.End k (V ⊗[k] (W ⊗[k] W')) :=
  TensorProduct.homTensorHomMap (RingHom.id k) V (W ⊗[k] W') V (W ⊗[k] W') ∘ₗ
    (TensorProduct.homTensorHomMap (RingHom.id k) W W' W W').lTensor _

variable (k) in
private theorem endThreefold_injective (V W W' : Type*) [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [AddCommGroup W'] [Module k W'] [FiniteDimensional k V]
    [FiniteDimensional k W] [FiniteDimensional k W'] :
    Function.Injective (endThreefold k V W W') := by
  have h₁ : Function.Injective (TensorProduct.homTensorHomMap (RingHom.id k) W W' W W') :=
    fun x y h => (homTensorHomEquiv k W W' W W').injective (by
      rwa [homTensorHomEquiv_apply, homTensorHomEquiv_apply])
  have h₂ : Function.Injective
      (TensorProduct.homTensorHomMap (RingHom.id k) V (W ⊗[k] W') V (W ⊗[k] W')) := fun x y h =>
    (homTensorHomEquiv k V (W ⊗[k] W') V (W ⊗[k] W')).injective
      (by rwa [homTensorHomEquiv_apply, homTensorHomEquiv_apply])
  exact h₂.comp (Module.Flat.lTensor_preserves_injective_linearMap _ h₁)

/-- The action of `U ⊗ U` on a tensor product of two modules, one factor on each. -/
private noncomputable def pairRep (W W' : FDRep k U) :
    U ⊗[k] U →ₐ[k] Module.End k (W.V ⊗[k] W'.V) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp (Algebra.TensorProduct.map W.ρ W'.ρ)

/-- If the class has enough modules, an element of `End V ⊗ (U ⊗ U)` is determined by the operators
that it gives on `V ⊗ (W ⊗ W')` for the modules `W`, `W'` of the class. -/
private theorem HasEnoughModules.ext_of_pairRep (h : 𝓡.HasEnoughModules) {V : Type*}
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] {s t : Module.End k V ⊗[k] (U ⊗[k] U)}
    (hst : ∀ W W', 𝓡.category W → 𝓡.category W' →
      actOn k V (U ⊗[k] U) (pairRep W W') s = actOn k V (U ⊗[k] U) (pairRep W W') t) : s = t := by
  refine h.ext_of_lTensor_map fun W W' hW hW' => ?_
  refine endThreefold_injective k V W.V W'.V ?_
  have he : endThreefold k V W.V W'.V ∘ₗ
      (TensorProduct.map W.ρ.toLinearMap W'.ρ.toLinearMap).lTensor (Module.End k V) =
        (actOn k V (U ⊗[k] U) (pairRep W W')).toLinearMap :=
    TensorProduct.ext_threefold' fun f a b => rfl
  exact (LinearMap.congr_fun he s).trans ((hst W W' hW hW').trans (LinearMap.congr_fun he t).symm)

private theorem actOn_comul (V W W' : FDRep k U) (t : Module.End k V.V ⊗[k] U) :
    actOn k V.V (U ⊗[k] U) (pairRep W W') (Algebra.TensorProduct.map
        (AlgHom.id k (Module.End k V.V)) (Bialgebra.comulAlgHom k U) t) =
      actOn k V.V U (W.tensor W').ρ t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem actOn_includeRight (V W W' : FDRep k U) (t : Module.End k V.V ⊗[k] U) :
    actOn k V.V (U ⊗[k] U) (pairRep W W')
        (Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
          (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) t) =
      (TensorProduct.leftComm k W.V V.V W'.V).conj ((actOn k V.V U W'.ρ t).lTensor W.V) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u =>
    rw [Algebra.TensorProduct.map_tmul, actOn_tmul, actOn_tmul]
    exact TensorProduct.ext_threefold' fun v w z => by
      simp [LinearEquiv.conj_apply, pairRep, Module.endTensorEndAlgHom_apply]
  | add p q hp hq => simp only [map_add, LinearMap.lTensor_add, hp, hq]

private theorem actOn_includeLeft (V W W' : FDRep k U) (t : Module.End k V.V ⊗[k] U) :
    actOn k V.V (U ⊗[k] U) (pairRep W W') (Algebra.TensorProduct.map
        (AlgHom.id k (Module.End k V.V)) (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) t) =
      (TensorProduct.assoc k V.V W.V W'.V).conj ((actOn k V.V U W.ρ t).rTensor W'.V) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u =>
    rw [Algebra.TensorProduct.map_tmul, actOn_tmul, actOn_tmul]
    exact TensorProduct.ext_threefold' fun v w z => by
      simp [LinearEquiv.conj_apply, pairRep, Module.endTensorEndAlgHom_apply]
  | add p q hp hq => simp only [map_add, LinearMap.rTensor_add, hp, hq]

/-- An element of `U ⊗ U` with its first leg on a module, acting on a second module. -/
private theorem actOn_map_id (V W : FDRep k U) (t : U ⊗[k] U) :
    actOn k V.V U W.ρ (Algebra.TensorProduct.map V.ρ (AlgHom.id k U) t) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map V.ρ W.ρ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- An element of `End V ⊗ U` on the first factor of `V ⊗ W`, acting on a third module. -/
private theorem actOn_firstLeg (V W Z : FDRep k U) (t : Module.End k V.V ⊗[k] U) :
    actOn k (V.V ⊗[k] W.V) U Z.ρ (firstLeg k V.V W.V U t) =
      (TensorProduct.rightComm k V.V Z.V W.V).conj ((actOn k V.V U Z.ρ t).rTensor W.V) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u =>
    rw [firstLeg_tmul, actOn_tmul, actOn_tmul]
    exact TensorProduct.ext_threefold fun v w z => by simp [LinearEquiv.conj_apply]
  | add p q hp hq => simp only [map_add, LinearMap.rTensor_add, hp, hq]

/-- An element of `End W ⊗ U` on the second factor of `V ⊗ W`, acting on a third module. -/
private theorem actOn_secondLeg (V W Z : FDRep k U) (t : Module.End k W.V ⊗[k] U) :
    actOn k (V.V ⊗[k] W.V) U Z.ρ (secondLeg k V.V W.V U t) =
      (TensorProduct.assoc k V.V W.V Z.V).symm.conj ((actOn k W.V U Z.ρ t).lTensor V.V) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f u =>
    rw [secondLeg_tmul, actOn_tmul, actOn_tmul]
    exact TensorProduct.ext_threefold fun v w z => by simp [LinearEquiv.conj_apply]
  | add p q hp hq => simp only [map_add, LinearMap.lTensor_add, hp, hq]

/-- `L Δ(x) = Δᵒᵖ(x) L`, with the first leg on a module, gives the same on two modules. -/
theorem actOn_mul_tensorRep {V : FDRep k U} {L : Module.End k V.V ⊗[k] U} {x : U}
    (h : L * Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (Coalgebra.comul x) =
      Algebra.TensorProduct.map V.ρ (AlgHom.id k U)
        (TensorProduct.comm k U U (Coalgebra.comul x)) * L) (W : FDRep k U) :
    actOn k V.V U W.ρ L * tensorRep V.ρ W.ρ x =
      actOn k V.V U W.ρ (Algebra.TensorProduct.map V.ρ (AlgHom.id k U)
          (TensorProduct.comm k U U (Coalgebra.comul x))) * actOn k V.V U W.ρ L := by
  have h' := congrArg (actOn k V.V U W.ρ) h
  rwa [map_mul, map_mul, actOn_map_id V W (Coalgebra.comul x)] at h'

/-- `(Δ ⊗ id) L = L₁₃ L₂₃` gives the same on three modules. -/
theorem actOn_eq_of_firstLeg_mul_secondLeg {V V' : FDRep k U}
    {L : Module.End k (V.V ⊗[k] V'.V) ⊗[k] U} {L₁ : Module.End k V.V ⊗[k] U}
    {L₂ : Module.End k V'.V ⊗[k] U}
    (h : L = firstLeg k V.V V'.V U L₁ * secondLeg k V.V V'.V U L₂) (W : FDRep k U) :
    actOn k (V.V ⊗[k] V'.V) U W.ρ L =
      (TensorProduct.rightComm k V.V W.V V'.V).conj ((actOn k V.V U W.ρ L₁).rTensor V'.V) *
        (TensorProduct.assoc k V.V V'.V W.V).symm.conj
          ((actOn k V'.V U W.ρ L₂).lTensor V.V) := by
  rw [h, map_mul, actOn_firstLeg, actOn_secondLeg]

/-- `(id ⊗ Δ) L = L₁₃ L₁₂` gives the same on three modules. -/
theorem actOn_tensor_of_comul {V : FDRep k U} {L : Module.End k V.V ⊗[k] U}
    (h : Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (Bialgebra.comulAlgHom k U) L =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
          (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U) L *
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U) L) (W W' : FDRep k U) :
    actOn k V.V U (W.tensor W').ρ L =
      (TensorProduct.leftComm k W.V V.V W'.V).conj ((actOn k V.V U W'.ρ L).lTensor W.V) *
        (TensorProduct.assoc k V.V W.V W'.V).conj ((actOn k V.V U W.ρ L).rTensor W'.V) := by
  rw [← actOn_comul, h, map_mul, actOn_includeLeft, actOn_includeRight]

end Action

section Characterisation

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}

/-- If the class has enough modules, invertible elements that act as `R` and as `R₂₁` are the
L-operators. -/
@[instance_reducible]
def _root_.Supplements.lOperatorsOfActing (h : 𝓡.HasEnoughModules)
    (L M : ∀ V, 𝓡.category V → (Module.End k V.V ⊗[k] U)ˣ)
    (hL : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
      actOn k V.V U W.ρ (L V hV : Module.End k V.V ⊗[k] U) = 𝓡.rMatrix V W hV hW)
    (hM : ∀ V W (hV : 𝓡.category V) (hW : 𝓡.category W),
      actOn k V.V U W.ρ (M V hV : Module.End k V.V ⊗[k] U) = 𝓡.rMatrixSwap V W hV hW) :
    𝓡.LOperators where
  lPlus := L
  lMinus := M
  eq_lPlus_iff V hV _ := ⟨fun ht W hW => ht ▸ hL V W hV hW, fun ht =>
    h.ext_of_actOn fun W hW => (ht W hW).trans (hL V W hV hW).symm⟩
  eq_lMinus_iff V hV _ := ⟨fun ht W hW => ht ▸ hM V W hV hW, fun ht =>
    h.ext_of_actOn fun W hW => (ht W hW).trans (hM V W hV hW).symm⟩

variable [h : 𝓡.LOperators]

/-- `(ρ_V ⊗ id) R` acts as `R`. -/
theorem LOperators.actOn_lPlus (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    actOn k V.V U W.ρ (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) = 𝓡.rMatrix V W hV hW :=
  (h.eq_lPlus_iff V hV _).1 rfl W hW

/-- `(ρ_V ⊗ id) R₂₁` acts as `R₂₁`. -/
theorem LOperators.actOn_lMinus (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    actOn k V.V U W.ρ (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) = 𝓡.rMatrixSwap V W hV hW :=
  (h.eq_lMinus_iff V hV _).1 rfl W hW

/-- If `R` has L-operators, the class has enough modules. -/
theorem LOperators.hasEnoughModules : 𝓡.HasEnoughModules := fun x hx => by
  let V := FDRep.trivial k U
  have hV : 𝓡.category V := 𝓡.trivial_mem
  have hL : (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) + (1 : Module.End k V.V) ⊗ₜ[k] x =
      𝓡.lPlus V hV :=
    (h.eq_lPlus_iff V hV _).2 fun W hW => by
      rw [map_add, LOperators.actOn_lPlus V W hV hW, actOn_tmul, hx W hW,
        TensorProduct.map_zero_right, add_zero]
  simpa using congrArg (TensorProduct.lid k U)
    (congrArg ((LinearMap.applyₗ (1 : k)).rTensor U) (add_eq_left.1 hL))

end Characterisation

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  [h : 𝓡.LOperators]

/-- The operator of `R` on `V ⊗ W` is that of the L-operator of `V`. -/
theorem rMatrix_eq (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) =
      actOn k V.V U W.ρ (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) :=
  (h.actOn_lPlus V W hV hW).symm

/-- The operator of `R₂₁` on `V ⊗ W` is that of `(ρ_V ⊗ id) R₂₁`. -/
theorem rMatrixSwap_eq (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    (𝓡.rMatrixSwap V W hV hW : Module.End k (V.V ⊗[k] W.V)) =
      actOn k V.V U W.ρ (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) :=
  (h.actOn_lMinus V W hV hW).symm

/-- The L-operator `(ρ_V ⊗ id) R` is natural in `V`. -/
theorem lPlus_natural (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    (f : V.V →ₗ[k] W.V) (hf : IsRepHom V.ρ W.ρ f) :
    (LinearMap.llcomp k V.V V.V W.V f).rTensor U (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) =
      (LinearMap.lcomp k W.V f).rTensor U (𝓡.lPlus W hW : Module.End k W.V ⊗[k] U) := by
  refine h.hasEnoughModules.ext_of_homOn fun Z hZ => ?_
  rw [homOn_llcomp, homOn_lcomp, ← rMatrix_eq 𝓡 V Z hV hZ, ← rMatrix_eq 𝓡 W Z hW hZ]
  exact 𝓡.rMatrix_natural_left V Z hV hZ hW hf

/-- The L-operator `(ρ_V ⊗ id) R₂₁` is natural in `V`. -/
theorem lMinus_natural (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)
    (f : V.V →ₗ[k] W.V) (hf : IsRepHom V.ρ W.ρ f) :
    (LinearMap.llcomp k V.V V.V W.V f).rTensor U (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) =
      (LinearMap.lcomp k W.V f).rTensor U (𝓡.lMinus W hW : Module.End k W.V ⊗[k] U) := by
  refine h.hasEnoughModules.ext_of_homOn fun Z hZ => ?_
  rw [homOn_llcomp, homOn_lcomp, ← rMatrixSwap_eq 𝓡 V Z hV hZ, ← rMatrixSwap_eq 𝓡 W Z hW hZ]
  exact 𝓡.rMatrixSwap_natural_left V Z hV hZ hW hf

/-- `R Δ(x) = Δᵒᵖ(x) R` with the first leg on a module. -/
theorem lPlus_comul (V : FDRep k U) (hV : 𝓡.category V) (x : U) :
    (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) *
        Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (Coalgebra.comul x) =
      Algebra.TensorProduct.map V.ρ (AlgHom.id k U)
          (TensorProduct.comm k U U (Coalgebra.comul x)) *
        (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) :=
  h.hasEnoughModules.ext_of_actOn fun W hW => by
    rw [map_mul, map_mul, actOn_map_id, actOn_map_id, ← rMatrix_eq 𝓡 V W hV hW]
    exact 𝓡.rMatrix_mul_tensorRep V W hV hW x

/-- `R Δ(x) = Δᵒᵖ(x) R` with the second leg on a module. -/
theorem lMinus_comul (V : FDRep k U) (hV : 𝓡.category V) (x : U) :
    (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) *
        Algebra.TensorProduct.map V.ρ (AlgHom.id k U)
          (TensorProduct.comm k U U (Coalgebra.comul x)) =
      Algebra.TensorProduct.map V.ρ (AlgHom.id k U) (Coalgebra.comul x) *
        (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) :=
  h.hasEnoughModules.ext_of_actOn fun W hW => by
    rw [map_mul, map_mul, actOn_map_id, actOn_map_id, ← rMatrixSwap_eq 𝓡 V W hV hW]
    exact 𝓡.rMatrixSwap_comul V W hV hW x

/-- `(Δ ⊗ id) R = R₁₃ R₂₃`. -/
theorem lPlus_tensor (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    (𝓡.lPlus (V.tensor W) (𝓡.tensor_mem V W hV hW) : Module.End k (V.V ⊗[k] W.V) ⊗[k] U) =
      firstLeg k V.V W.V U (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) *
        secondLeg k V.V W.V U (𝓡.lPlus W hW : Module.End k W.V ⊗[k] U) :=
  h.hasEnoughModules.ext_of_actOn fun Z hZ => by
    rw [map_mul, actOn_firstLeg, actOn_secondLeg, ← rMatrix_eq 𝓡 V Z hV hZ,
      ← rMatrix_eq 𝓡 W Z hW hZ, ← 𝓡.rMatrix_tensor_left V W Z hV hW hZ]
    exact (rMatrix_eq 𝓡 (V.tensor W) Z _ hZ).symm

/-- The exchange relation `R₁₂ L₁ L₂ = L₂ L₁ R₁₂` of the L-operators. -/
theorem _root_.Supplements.rMatrix_mul_lPlus_mul_lPlus (V W : FDRep k U) (hV : 𝓡.category V)
    (hW : 𝓡.category W) :
    (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] (1 : U) *
        (firstLeg k V.V W.V U (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) *
          secondLeg k V.V W.V U (𝓡.lPlus W hW : Module.End k W.V ⊗[k] U)) =
      secondLeg k V.V W.V U (𝓡.lPlus W hW : Module.End k W.V ⊗[k] U) *
          firstLeg k V.V W.V U (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 := by
  rw [← lPlus_tensor, ← Supplements.conjLeg_braidingEquiv_mul_rMatrix,
    conjLeg_of_natural _ (𝓡.lPlus_natural (V.tensor W) (W.tensor V) _ (𝓡.tensor_mem W V hW hV) _
      (𝓡.isRepHom_braidingEquiv V W hV hW)), lPlus_tensor, map_mul, conjLeg_comm_firstLeg,
    conjLeg_comm_secondLeg]

/-- `(id ⊗ Δ) R = R₁₃ R₁₂`, read in `R₂₁`. -/
theorem lMinus_tensor (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    (𝓡.lMinus (V.tensor W) (𝓡.tensor_mem V W hV hW) : Module.End k (V.V ⊗[k] W.V) ⊗[k] U) =
      secondLeg k V.V W.V U (𝓡.lMinus W hW : Module.End k W.V ⊗[k] U) *
        firstLeg k V.V W.V U (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) :=
  h.hasEnoughModules.ext_of_actOn fun Z hZ => by
    rw [map_mul, actOn_firstLeg, actOn_secondLeg, ← rMatrixSwap_eq 𝓡 V Z hV hZ,
      ← rMatrixSwap_eq 𝓡 W Z hW hZ, ← 𝓡.rMatrixSwap_tensor_left V W hV hW Z hZ]
    exact (rMatrixSwap_eq 𝓡 (V.tensor W) Z _ hZ).symm

/-- `(id ⊗ Δ) R = R₁₃ R₁₂`, with the first leg on a module. -/
theorem comul_lPlus (V : FDRep k U) (hV : 𝓡.category V) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (Bialgebra.comulAlgHom k U)
        (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
          (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
          (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) *
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
          (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) :=
  h.hasEnoughModules.ext_of_pairRep fun W W' hW hW' => by
    rw [map_mul, actOn_comul, actOn_includeLeft, actOn_includeRight, ← rMatrix_eq 𝓡 V W hV hW,
      ← rMatrix_eq 𝓡 V W' hV hW', ← 𝓡.rMatrix_tensor_right V W W' hV hW hW']
    exact (rMatrix_eq 𝓡 V (W.tensor W') hV _).symm

/-- `(Δ ⊗ id) R = R₁₃ R₂₃`, with the second leg on a module. -/
theorem comul_lMinus (V : FDRep k U) (hV : 𝓡.category V) :
    Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V)) (Bialgebra.comulAlgHom k U)
        (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) =
      Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
          (Algebra.TensorProduct.includeLeft : U →ₐ[k] U ⊗[k] U)
          (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) *
        Algebra.TensorProduct.map (AlgHom.id k (Module.End k V.V))
          (Algebra.TensorProduct.includeRight : U →ₐ[k] U ⊗[k] U)
          (𝓡.lMinus V hV : Module.End k V.V ⊗[k] U) :=
  h.hasEnoughModules.ext_of_pairRep fun W W' hW hW' => by
    rw [map_mul, actOn_comul, actOn_includeLeft, actOn_includeRight,
      ← rMatrixSwap_eq 𝓡 V W hV hW, ← rMatrixSwap_eq 𝓡 V W' hV hW',
      ← 𝓡.rMatrixSwap_tensor_right W W' hW hW' V hV]
    exact (rMatrixSwap_eq 𝓡 V (W.tensor W') hV _).symm

/-- The two L-operators give the same action of `R` on `V ⊗ W`. -/
theorem lPlus_lMinus (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    actOn k V.V U W.ρ (𝓡.lPlus V hV : Module.End k V.V ⊗[k] U) =
      (TensorProduct.comm k W.V V.V).conj
        (actOn k W.V U V.ρ (𝓡.lMinus W hW : Module.End k W.V ⊗[k] U)) := by
  rw [← rMatrix_eq 𝓡 V W hV hW, ← rMatrixSwap_eq 𝓡 W V hW hV]
  exact TensorProduct.ext' fun v w => by
    simp [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]

/-- `R` acts as `1` with its first leg on the trivial module. -/
theorem lPlus_trivial (hI : 𝓡.category (FDRep.trivial k U)) :
    (𝓡.lPlus (FDRep.trivial k U) hI : Module.End k k ⊗[k] U) = 1 :=
  h.hasEnoughModules.ext_of_actOn fun W hW =>
    (rMatrix_eq 𝓡 (FDRep.trivial k U) W hI hW).symm.trans
      ((rMatrix_trivial_left 𝓡 W hI hW).trans (map_one _).symm)

/-- `R₂₁` acts as `1` with its first leg on the trivial module. -/
theorem lMinus_trivial (hI : 𝓡.category (FDRep.trivial k U)) :
    (𝓡.lMinus (FDRep.trivial k U) hI : Module.End k k ⊗[k] U) = 1 :=
  h.hasEnoughModules.ext_of_actOn fun W hW =>
    (rMatrixSwap_eq 𝓡 (FDRep.trivial k U) W hI hW).symm.trans
      ((rMatrixSwap_trivial_left 𝓡 W hI hW).trans (map_one _).symm)

/-- The ribbon element commutes with `(ρ_W ⊗ id) R`. -/
theorem commute_ribbon_lPlus (W : FDRep k U) (hW : 𝓡.category W) :
    Commute ((𝓡.ribbon W hW : Module.End k W.V) ⊗ₜ[k] (1 : U))
      (𝓡.lPlus W hW : Module.End k W.V ⊗[k] U) := by
  have h := 𝓡.lPlus_natural W W hW hW _ (𝓡.ribbon_isRepHom W hW)
  rwa [llcomp_rTensor_eq_mul, lcomp_rTensor_eq_mul] at h

end Hopf.RibbonCompletion
