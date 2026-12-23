/-
The operators of a universal R-matrix in a completion on tensor products of two modules.
-/
import Canon.Lemmas.QuantumGroup.QuantumDModule.RibbonBasics
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# The R-matrix on two modules

For a ribbon completion the braiding `τ ∘ R` is an isomorphism of modules
(`isRepHom_braidingEquiv`), and `R` and `R₂₁` are natural in both modules (`rMatrix_natural_left`,
`rMatrix_natural_right`). The file also has the calculus of the two legs of
`End (V ⊗ W) ⊗ X` under the flip.
-/

open TensorProduct

namespace Hopf

section Legs

variable {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W] (X : Type*) [Ring X] [Algebra k X]

/-- An element of `End V ⊗ X` carried along an isomorphism `V ≃ W`. -/
noncomputable def conjLeg (e : V ≃ₗ[k] W) :
    Module.End k V ⊗[k] X →ₐ[k] Module.End k W ⊗[k] X :=
  Algebra.TensorProduct.map (e.conjAlgEquiv k).toAlgHom (AlgHom.id k X)

variable {X}

/-- `conjLeg` on an element without `X`-part. -/
@[simp] theorem conjLeg_tmul (e : V ≃ₗ[k] W) (f : Module.End k V) (x : X) :
    conjLeg X e (f ⊗ₜ[k] x) = e.conj f ⊗ₜ[k] x := rfl

/-- The first leg on a pure tensor. -/
theorem firstLeg_tmul (f : Module.End k V) (x : X) :
    firstLeg k V W X (f ⊗ₜ[k] x) = LinearMap.rTensor W f ⊗ₜ[k] x :=
  congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => by
    simp [Module.endTensorEndAlgHom_apply])

/-- The second leg on a pure tensor. -/
theorem secondLeg_tmul (g : Module.End k W) (x : X) :
    secondLeg k V W X (g ⊗ₜ[k] x) = LinearMap.lTensor V g ⊗ₜ[k] x :=
  congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => by
    simp [Module.endTensorEndAlgHom_apply])

/-- The first leg is the map given by `f ↦ f ⊗ id`. -/
theorem firstLeg_eq : firstLeg k V W X =
    Algebra.TensorProduct.map (Module.End.rTensorAlgHom k V W) (AlgHom.id k X) :=
  AlgHom.toLinearMap_injective <| TensorProduct.ext' fun f x => firstLeg_tmul f x

/-- The second leg is the map given by `g ↦ id ⊗ g`. -/
theorem secondLeg_eq : secondLeg k V W X =
    Algebra.TensorProduct.map (Module.End.lTensorAlgHom k W V) (AlgHom.id k X) :=
  AlgHom.toLinearMap_injective <| TensorProduct.ext' fun g x => secondLeg_tmul g x

/-- The flip carries the first leg to the second. -/
theorem conjLeg_comm_firstLeg (a : Module.End k W ⊗[k] X) :
    conjLeg X (TensorProduct.comm k W V) (firstLeg k W V X a) = secondLeg k V W X a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul g x =>
    rw [firstLeg_tmul, secondLeg_tmul, conjLeg_tmul]
    exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => by
      simp [LinearEquiv.conj_apply])
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The flip carries the second leg to the first. -/
theorem conjLeg_comm_secondLeg (a : Module.End k V ⊗[k] X) :
    conjLeg X (TensorProduct.comm k W V) (secondLeg k W V X a) = firstLeg k V W X a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul g x =>
    rw [firstLeg_tmul, secondLeg_tmul, conjLeg_tmul]
    exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun v w => by
      simp [LinearEquiv.conj_apply])
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The flip exchanges the two factors of a tensor of endomorphisms. -/
theorem comm_comp_endTensorEnd_comm (t : Module.End k W ⊗[k] Module.End k V) :
    (TensorProduct.comm k V W).toLinearMap ∘ₗ
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (TensorProduct.comm k _ _ t) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) t ∘ₗ
        (TensorProduct.comm k V W).toLinearMap := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul g f => exact TensorProduct.ext' fun v w => by simp [Module.endTensorEndAlgHom_apply]
  | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]

/-- A natural element between two isomorphic modules is carried to itself by the isomorphism. -/
theorem conjLeg_of_natural (e : V ≃ₗ[k] W) {a : Module.End k V ⊗[k] X}
    {b : Module.End k W ⊗[k] X}
    (h : (LinearMap.llcomp k V V W e.toLinearMap).rTensor X a =
      (LinearMap.lcomp k W e.toLinearMap).rTensor X b) :
    conjLeg X e a = b := by
  have h' := congrArg ((LinearMap.lcomp k W e.symm.toLinearMap).rTensor X) h
  simp only [← LinearMap.comp_apply, ← LinearMap.rTensor_comp] at h'
  have e₁ : LinearMap.lcomp k W e.symm.toLinearMap ∘ₗ LinearMap.llcomp k V V W e.toLinearMap =
      (e.conjAlgEquiv k).toAlgHom.toLinearMap := LinearMap.ext fun f => LinearMap.ext fun w => rfl
  have e₂ : LinearMap.lcomp k W e.symm.toLinearMap ∘ₗ LinearMap.lcomp k W e.toLinearMap =
      LinearMap.id := LinearMap.ext fun f => LinearMap.ext fun w => by simp
  rw [e₁, e₂, LinearMap.rTensor_id, LinearMap.id_apply] at h'
  exact h'

/-- A commuting square carried along isomorphisms. -/
theorem conj_comm_square {A B C D : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B]
    [Module k B] [AddCommGroup C] [Module k C] [AddCommGroup D] [Module k D] {f' : B →ₗ[k] D}
    {f : A →ₗ[k] C} {R : Module.End k B} {R' : Module.End k D} (h : f' ∘ₗ R = R' ∘ₗ f')
    {e : B ≃ₗ[k] A} {e' : D ≃ₗ[k] C} (h₁ : f ∘ₗ e.toLinearMap = e'.toLinearMap ∘ₗ f')
    (h₂ : f' ∘ₗ e.symm.toLinearMap = e'.symm.toLinearMap ∘ₗ f) :
    f ∘ₗ e.conj R = e'.conj R' ∘ₗ f := by
  rw [LinearEquiv.conj_apply, LinearEquiv.conj_apply]
  simp only [← LinearMap.comp_assoc]
  rw [h₁]
  simp only [LinearMap.comp_assoc]
  rw [← h₂]
  rw [← LinearMap.comp_assoc _ R f', h, LinearMap.comp_assoc]

/-- A map that carries an invertible operator to another carries the inverse to the inverse. -/
theorem comp_units_inv {A B : Type*} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    {r : (Module.End k A)ˣ} {r' : (Module.End k B)ˣ} {f : A →ₗ[k] B}
    (h : f ∘ₗ r.val = r'.val ∘ₗ f) : f ∘ₗ (r⁻¹).val = (r'⁻¹).val ∘ₗ f :=
  LinearMap.ext fun x => by
    have h₁ := LinearMap.congr_fun h ((r⁻¹).val x)
    have h₂ : ∀ x, r.val ((r⁻¹).val x) = x := LinearMap.congr_fun r.mul_inv
    have h₃ : ∀ x, (r'⁻¹).val (r'.val x) = x := LinearMap.congr_fun r'.inv_mul
    simp only [LinearMap.comp_apply, h₂] at h₁ ⊢
    rw [h₁, h₃]

end Legs

namespace RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)
  (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W)

/-- The braiding `τ ∘ R` as an isomorphism. -/
noncomputable def braidingEquiv : (V.V ⊗[k] W.V) ≃ₗ[k] W.V ⊗[k] V.V :=
  LinearMap.GeneralLinearGroup.generalLinearEquiv k _ (𝓡.rMatrix V W hV hW) ≪≫ₗ
    TensorProduct.comm k V.V W.V

/-- The braiding isomorphism is the braiding. -/
theorem braidingEquiv_toLinearMap :
    (𝓡.braidingEquiv V W hV hW).toLinearMap = 𝓡.braiding V W hV hW := rfl

/-- Carried along the braiding, and back along the flip, an element of `End (V ⊗ W) ⊗ X` is
conjugated with `R`. -/
theorem _root_.Supplements.conjLeg_braidingEquiv_mul_rMatrix {X : Type*} [Ring X] [Algebra k X]
    (t : Module.End k (V.V ⊗[k] W.V) ⊗[k] X) :
    conjLeg X (TensorProduct.comm k W.V V.V) (conjLeg X (𝓡.braidingEquiv V W hV hW) t) *
        (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 = (𝓡.rMatrix V W hV hW).val ⊗ₜ[k] 1 * t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul f x =>
    rw [conjLeg_tmul, conjLeg_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact congrArg (· ⊗ₜ[k] x) (LinearMap.ext fun z =>
      ((TensorProduct.comm k V.V W.V).symm_apply_apply _).trans
        (congrArg (fun y => (𝓡.rMatrix V W hV hW).val (f y))
          ((𝓡.braidingEquiv V W hV hW).symm_apply_apply z)))
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]

/-- The braiding is a homomorphism of modules. -/
theorem isRepHom_braidingEquiv :
    IsRepHom (V.tensor W).ρ (W.tensor V).ρ (𝓡.braidingEquiv V W hV hW).toLinearMap := by
  intro x
  rw [braidingEquiv_toLinearMap, braiding]
  have e : Algebra.TensorProduct.map V.ρ W.ρ (TensorProduct.comm k U U (Coalgebra.comul x)) =
      TensorProduct.comm k _ _ (Algebra.TensorProduct.map W.ρ V.ρ (Coalgebra.comul x)) := by
    induction Coalgebra.comul (R := k) x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [LinearMap.comp_assoc]
  change _ ∘ₗ ((𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) * tensorRep V.ρ W.ρ x) = _
  rw [rMatrix_mul_tensorRep, e, Module.End.mul_eq_comp, ← LinearMap.comp_assoc,
    comm_comp_endTensorEnd_comm, LinearMap.comp_assoc]
  rfl

/-- `R` is natural in the module of its first leg. -/
theorem rMatrix_natural_left {V' : FDRep k U} (hV' : 𝓡.category V') {f : V.V →ₗ[k] V'.V}
    (hf : IsRepHom V.ρ V'.ρ f) :
    LinearMap.rTensor W.V f ∘ₗ (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) =
      (𝓡.rMatrix V' W hV' hW : Module.End k (V'.V ⊗[k] W.V)) ∘ₗ LinearMap.rTensor W.V f :=
  𝓡.rMatrix_natural V W V' W hV hW hV' hW f LinearMap.id hf (IsRepHom.id W.ρ)

/-- `R` is natural in the module of its second leg. -/
theorem rMatrix_natural_right {W' : FDRep k U} (hW' : 𝓡.category W') {g : W.V →ₗ[k] W'.V}
    (hg : IsRepHom W.ρ W'.ρ g) :
    LinearMap.lTensor V.V g ∘ₗ (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) =
      (𝓡.rMatrix V W' hV hW' : Module.End k (V.V ⊗[k] W'.V)) ∘ₗ LinearMap.lTensor V.V g :=
  𝓡.rMatrix_natural V W V W' hV hW hV hW' LinearMap.id g (IsRepHom.id V.ρ) hg

/-- `R⁻¹` is natural in the module of its first leg. -/
theorem rMatrix_inv_natural_left {V' : FDRep k U} (hV' : 𝓡.category V') {f : V.V →ₗ[k] V'.V}
    (hf : IsRepHom V.ρ V'.ρ f) :
    LinearMap.rTensor W.V f ∘ₗ ((𝓡.rMatrix V W hV hW)⁻¹).val =
      ((𝓡.rMatrix V' W hV' hW)⁻¹).val ∘ₗ LinearMap.rTensor W.V f :=
  comp_units_inv (𝓡.rMatrix_natural_left V W hV hW hV' hf)

/-- `R₂₁` is natural in the first of the two modules. -/
theorem rMatrixSwap_natural_left {V' : FDRep k U} (hV' : 𝓡.category V') {f : V.V →ₗ[k] V'.V}
    (hf : IsRepHom V.ρ V'.ρ f) :
    LinearMap.rTensor W.V f ∘ₗ (𝓡.rMatrixSwap V W hV hW : Module.End k (V.V ⊗[k] W.V)) =
      (𝓡.rMatrixSwap V' W hV' hW : Module.End k (V'.V ⊗[k] W.V)) ∘ₗ LinearMap.rTensor W.V f :=
  conj_comm_square (𝓡.rMatrix_natural_right W V hW hV hV' hf) (TensorProduct.ext' fun _ _ => rfl)
    (TensorProduct.ext' fun _ _ => rfl)

/-- `R₂₁` is natural in the second of the two modules. -/
theorem rMatrixSwap_natural_right {W' : FDRep k U} (hW' : 𝓡.category W')
    {g : W.V →ₗ[k] W'.V} (hg : IsRepHom W.ρ W'.ρ g) :
    LinearMap.lTensor V.V g ∘ₗ (𝓡.rMatrixSwap V W hV hW : Module.End k (V.V ⊗[k] W.V)) =
      (𝓡.rMatrixSwap V W' hV hW' : Module.End k (V.V ⊗[k] W'.V)) ∘ₗ LinearMap.lTensor V.V g :=
  conj_comm_square (𝓡.rMatrix_natural_left W V hW hV hW' hg)
    (TensorProduct.ext' fun _ _ => rfl) (TensorProduct.ext' fun _ _ => rfl)

/-- The flip exchanges the actions of `t` and of its flip on a tensor product of two modules. -/
private theorem conj_comm_endTensorEnd (t : U ⊗[k] U) :
    (TensorProduct.comm k W.V V.V).conj (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map W.ρ V.ρ t)) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map V.ρ W.ρ (TensorProduct.comm k U U t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    exact TensorProduct.ext' fun v w => by
      simp [LinearEquiv.conj_apply, Module.endTensorEndAlgHom_apply]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- `R₂₁ Δᵒᵖ(x) = Δ(x) R₂₁` on a tensor product of two modules. -/
theorem rMatrixSwap_comul (x : U) :
    (𝓡.rMatrixSwap V W hV hW).val * Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (Algebra.TensorProduct.map V.ρ W.ρ (TensorProduct.comm k U U (Coalgebra.comul x))) =
      tensorRep V.ρ W.ρ x * (𝓡.rMatrixSwap V W hV hW).val := by
  have h := congrArg ((TensorProduct.comm k W.V V.V).conjAlgEquiv k)
    (𝓡.rMatrix_mul_tensorRep W V hW hV x)
  rw [map_mul, map_mul] at h
  refine (congrArg (_ * ·) (conj_comm_endTensorEnd V W (Coalgebra.comul x)).symm).trans
    (h.trans ?_)
  refine congrArg (· * _) ((conj_comm_endTensorEnd V W _).trans ?_)
  exact congrArg (fun t => Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
    (Algebra.TensorProduct.map V.ρ W.ρ t))
    (LinearEquiv.symm_apply_apply (TensorProduct.comm k U U) _)

/-- `(id ⊗ Δ) R = R₁₃ R₁₂`, read in `R₂₁`. -/
theorem rMatrixSwap_tensor_left (Z : FDRep k U) (hZ : 𝓡.category Z) :
    (𝓡.rMatrixSwap (V.tensor W) Z (𝓡.tensor_mem V W hV hW) hZ :
        Module.End k ((V.V ⊗[k] W.V) ⊗[k] Z.V)) =
      (TensorProduct.assoc k V.V W.V Z.V).symm.conj
          ((𝓡.rMatrixSwap W Z hW hZ : Module.End k (W.V ⊗[k] Z.V)).lTensor V.V) *
        (TensorProduct.rightComm k V.V Z.V W.V).conj
          ((𝓡.rMatrixSwap V Z hV hZ : Module.End k (V.V ⊗[k] Z.V)).rTensor W.V) := by
  have h := congrArg ((TensorProduct.comm k Z.V (V.V ⊗[k] W.V)).conjAlgEquiv k)
    (𝓡.rMatrix_tensor_right Z V W hZ hV hW)
  rw [map_mul] at h
  refine h.trans (congrArg₂ (· * ·) ?_ ?_)
  · refine TensorProduct.ext_threefold fun v w z => ?_
    simp only [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]
    simp
    generalize (𝓡.rMatrix Z W hZ hW).val (z ⊗ₜ[k] w) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]
  · refine TensorProduct.ext_threefold fun v w z => ?_
    simp only [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]
    simp
    generalize (𝓡.rMatrix Z V hZ hV).val (z ⊗ₜ[k] v) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp
    | add p q hp hq => simp only [add_tmul, map_add, hp, hq]

/-- `(Δ ⊗ id) R = R₁₃ R₂₃`, read in `R₂₁`. -/
theorem rMatrixSwap_tensor_right (Z : FDRep k U) (hZ : 𝓡.category Z) :
    (𝓡.rMatrixSwap Z (V.tensor W) hZ (𝓡.tensor_mem V W hV hW) :
        Module.End k (Z.V ⊗[k] (V.V ⊗[k] W.V))) =
      (TensorProduct.assoc k Z.V V.V W.V).conj
          ((𝓡.rMatrixSwap Z V hZ hV : Module.End k (Z.V ⊗[k] V.V)).rTensor W.V) *
        (TensorProduct.leftComm k V.V Z.V W.V).conj
          ((𝓡.rMatrixSwap Z W hZ hW : Module.End k (Z.V ⊗[k] W.V)).lTensor V.V) := by
  have h := congrArg ((TensorProduct.comm k (V.V ⊗[k] W.V) Z.V).conjAlgEquiv k)
    (𝓡.rMatrix_tensor_left V W Z hV hW hZ)
  rw [map_mul] at h
  refine h.trans (congrArg₂ (· * ·) ?_ ?_)
  · refine TensorProduct.ext_threefold' fun z v w => ?_
    simp only [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]
    simp
    generalize (𝓡.rMatrix V Z hV hZ).val (v ⊗ₜ[k] z) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp
    | add p q hp hq => simp only [add_tmul, map_add, hp, hq]
  · refine TensorProduct.ext_threefold' fun z v w => ?_
    simp only [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]
    simp
    generalize (𝓡.rMatrix W Z hW hZ).val (w ⊗ₜ[k] z) = t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul z w => simp
    | add p q hp hq => simp only [tmul_add, map_add, hp, hq]

end RibbonCompletion

end Hopf
