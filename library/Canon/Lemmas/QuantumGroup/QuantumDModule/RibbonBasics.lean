/-
Elementary consequences of the axioms of a ribbon structure in a completion.
-/
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion

/-!
# Elementary properties of a ribbon structure in a completion

* `Hopf.actOn_tmul`, `Hopf.actOn_tmul_one`, `Hopf.actOn_map`, `Hopf.llcomp_rTensor_eq_mul`,
  `Hopf.lcomp_rTensor_eq_mul`: bookkeeping for matrices over an algebra.
* `Hopf.RibbonCompletion.rMatrix_mul_tensorRep`: `R Δ(x) = Δᵒᵖ(x) R` on two modules.
* `Hopf.RibbonCompletion.rMatrix_trivial_left`, `rMatrix_trivial_right`,
  `rMatrixSwap_trivial_left`: `R` and `R₂₁` are `1` next to the trivial module.
* `Hopf.RibbonCompletion.ribbon_trivial`: the ribbon element is `1` on the trivial module.
* `Hopf.RibbonCompletion.monodromy_isRepHom`: `R₂₁ R` is a homomorphism of representations.
-/

universe u v

open TensorProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Hopf

section Legs

variable {k : Type u} [CommRing k] {W : Type*} [AddCommGroup W] [Module k W] {X : Type*} [Ring X]
  [Algebra k X] {M : Type*} [AddCommGroup M] [Module k M] (α : X →ₐ[k] Module.End k M)

/-- `actOn` on a pure tensor. -/
theorem actOn_tmul (f : Module.End k W) (x : X) :
    actOn k W X α (f ⊗ₜ[k] x) = TensorProduct.map f (α x) := rfl

/-- `actOn` on a matrix of scalars. -/
theorem actOn_tmul_one (f : Module.End k W) : actOn k W X α (f ⊗ₜ[k] 1) = f.rTensor M := by
  rw [actOn_tmul, map_one]; rfl

/-- `actOn` of an element whose first leg acts through a module. -/
theorem actOn_map {A : Type*} [Ring A] [Algebra k A] (ρ : A →ₐ[k] Module.End k W) (t : A ⊗[k] X) :
    actOn k W X α (Algebra.TensorProduct.map ρ (AlgHom.id k X) t) =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (Algebra.TensorProduct.map ρ α t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a x => rfl
  | add p q hp hq => simp only [map_add, hp, hq]

/-- Composing with `f` on the left is multiplication by `f ⊗ 1`. -/
theorem llcomp_rTensor_eq_mul (f : Module.End k W) (Y : Module.End k W ⊗[k] X) :
    (LinearMap.llcomp k W W W f).rTensor X Y = (f ⊗ₜ[k] 1) * Y := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul g x => simp [Algebra.TensorProduct.tmul_mul_tmul, Module.End.mul_eq_comp]; rfl
  | add p q hp hq => simp only [map_add, mul_add, hp, hq]

/-- Composing with `f` on the right is multiplication by `f ⊗ 1`. -/
theorem lcomp_rTensor_eq_mul (f : Module.End k W) (Y : Module.End k W ⊗[k] X) :
    (LinearMap.lcomp k W f).rTensor X Y = Y * (f ⊗ₜ[k] 1) := by
  induction Y using TensorProduct.induction_on with
  | zero => simp
  | tmul g x => simp [Algebra.TensorProduct.tmul_mul_tmul, Module.End.mul_eq_comp]; rfl
  | add p q hp hq => simp only [map_add, add_mul, hp, hq]

/-- A matrix of size one is a scalar times an element of the algebra. -/
theorem exists_eq_one_tmul (Y : Module.End k k ⊗[k] X) : ∃ x : X, Y = 1 ⊗ₜ[k] x := by
  induction Y using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul f x =>
    refine ⟨f 1 • x, ?_⟩
    have hf : f = f 1 • (1 : Module.End k k) := LinearMap.ext_ring (by simp)
    rw [← TensorProduct.smul_tmul, ← hf]
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, (TensorProduct.tmul_add _ _ _).symm⟩

end Legs

namespace RibbonCompletion

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U] (𝓡 : RibbonCompletion k U)

/-- `R Δ(x) = Δᵒᵖ(x) R` on a tensor product of two modules. -/
theorem rMatrix_mul_tensorRep (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) (x : U) :
    (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) * tensorRep V.ρ W.ρ x =
      Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
          (Algebra.TensorProduct.map V.ρ W.ρ (TensorProduct.comm k U U (Coalgebra.comul x))) *
        (𝓡.rMatrix V W hV hW : Module.End k (V.V ⊗[k] W.V)) :=
  (𝓡.rMatrix_comul V W hV hW x).trans (congrArg (· * _) (actOn_map W.ρ V.ρ _))

/-- The unit isomorphism `k ⊗ k ≅ k` is a homomorphism of representations. -/
theorem isRepHom_lid_trivial :
    IsRepHom ((FDRep.trivial k U).tensor (FDRep.trivial k U)).ρ (FDRep.trivial k U).ρ
      (TensorProduct.lid k k).toLinearMap :=
  isRepHom_lid _

/-- An invertible idempotent operator is `1`. -/
private theorem unit_eq_one {X : Type*} [AddCommGroup X] [Module k X] (r : (Module.End k X)ˣ)
    (h : ∀ x, r.val (r.val x) = r.val x) : r.val = 1 := by
  have : r.val * r.val = r.val := LinearMap.ext h
  calc r.val = r.inv * (r.val * r.val) := by rw [← mul_assoc, r.inv_val, one_mul]
    _ = 1 := by rw [this, r.inv_val]

/-- `R` is `1` on `k ⊗ V`. -/
theorem rMatrix_trivial_left (V : FDRep k U) (h : 𝓡.category (FDRep.trivial k U))
    (hV : 𝓡.category V) :
    (𝓡.rMatrix (FDRep.trivial k U) V h hV : Module.End k (k ⊗[k] V.V)) = 1 := by
  refine unit_eq_one _ fun t => ?_
  set r := 𝓡.rMatrix (FDRep.trivial k U) V h hV
  have e : ∀ t : k ⊗[k] V.V, ∃ v, t = 1 ⊗ₜ[k] v := fun t =>
    ⟨TensorProduct.lid k V.V t, (TensorProduct.lid k V.V).injective (by simp)⟩
  obtain ⟨v, rfl⟩ := e t
  obtain ⟨w, hw⟩ := e (r.val (1 ⊗ₜ[k] v))
  obtain ⟨z, hz⟩ := e (r.val (1 ⊗ₜ[k] w))
  have hn := LinearMap.congr_fun (𝓡.rMatrix_natural _ V _ V (𝓡.tensor_mem _ _ h h) hV h hV _
    LinearMap.id (isRepHom_lid_trivial (k := k) (U := U)) (IsRepHom.id V.ρ))
    (((1 : k) ⊗ₜ[k] (1 : k)) ⊗ₜ[k] v)
  rw [𝓡.rMatrix_tensor_left _ _ V h h hV] at hn
  change TensorProduct.map _ _ ((TensorProduct.rightComm k k V.V k).conj (r.val.rTensor k)
    ((TensorProduct.assoc k k k V.V).symm.conj (r.val.lTensor k) ((1 ⊗ₜ[k] 1) ⊗ₜ[k] v))) =
      r.val (TensorProduct.map _ _ ((1 ⊗ₜ[k] 1) ⊗ₜ[k] v)) at hn
  simp [LinearEquiv.conj_apply, hw, hz] at hn
  rw [hw, hz, hn]

/-- `R` is `1` on `V ⊗ k`. -/
theorem rMatrix_trivial_right (V : FDRep k U) (h : 𝓡.category (FDRep.trivial k U))
    (hV : 𝓡.category V) :
    (𝓡.rMatrix V (FDRep.trivial k U) hV h : Module.End k (V.V ⊗[k] k)) = 1 := by
  refine unit_eq_one _ fun t => ?_
  set r := 𝓡.rMatrix V (FDRep.trivial k U) hV h
  have e : ∀ t : V.V ⊗[k] k, ∃ v, t = v ⊗ₜ[k] 1 := fun t =>
    ⟨TensorProduct.rid k V.V t, (TensorProduct.rid k V.V).injective (by simp)⟩
  obtain ⟨v, rfl⟩ := e t
  obtain ⟨w, hw⟩ := e (r.val (v ⊗ₜ[k] 1))
  obtain ⟨z, hz⟩ := e (r.val (w ⊗ₜ[k] 1))
  have hn := LinearMap.congr_fun (𝓡.rMatrix_natural V _ V _ hV (𝓡.tensor_mem _ _ h h) hV h
    LinearMap.id _ (IsRepHom.id V.ρ) (isRepHom_lid_trivial (k := k) (U := U)))
    (v ⊗ₜ[k] ((1 : k) ⊗ₜ[k] (1 : k)))
  rw [𝓡.rMatrix_tensor_right V _ _ hV h h] at hn
  change TensorProduct.map _ _ ((TensorProduct.leftComm k k V.V k).conj (r.val.lTensor k)
    ((TensorProduct.assoc k V.V k k).conj (r.val.rTensor k) (v ⊗ₜ[k] (1 ⊗ₜ[k] 1)))) =
      r.val (TensorProduct.map _ _ (v ⊗ₜ[k] (1 ⊗ₜ[k] 1))) at hn
  simp [LinearEquiv.conj_apply, hw, hz] at hn
  rw [hw, hz, hn]

/-- `R₂₁` is `1` on `k ⊗ V`. -/
theorem rMatrixSwap_trivial_left (V : FDRep k U) (h : 𝓡.category (FDRep.trivial k U))
    (hV : 𝓡.category V) :
    (𝓡.rMatrixSwap (FDRep.trivial k U) V h hV : Module.End k (k ⊗[k] V.V)) = 1 := by
  change (TensorProduct.comm k V.V k).conj (𝓡.rMatrix V (FDRep.trivial k U) hV h).val = 1
  rw [rMatrix_trivial_right]
  exact LinearEquiv.conj_id _

/-- The ribbon element acts as `1` on the trivial module. -/
theorem ribbon_trivial (h : 𝓡.category (FDRep.trivial k U)) :
    (𝓡.ribbon (FDRep.trivial k U) h : Module.End k k) = 1 := by
  set T := FDRep.trivial k U
  set c : Module.End k k := (𝓡.ribbon T h : Module.End k k)
  have h1 := 𝓡.ribbon_natural _ T (𝓡.tensor_mem T T h h) h _ isRepHom_lid_trivial
  have h2 := 𝓡.ribbon_tensor T T h h
  rw [rMatrix_trivial_left, mul_one,
    show (TensorProduct.comm k T.V T.V).conj (1 : Module.End k (k ⊗[k] k)) = 1 from
      LinearEquiv.conj_id _, mul_one] at h2
  rw [h2] at h1
  have h3 := LinearMap.congr_fun h1 (1 ⊗ₜ[k] 1)
  simp at h3
  have hs : ∀ r : k, c r = c 1 * r := fun r => by
    conv_lhs => rw [← mul_one r, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
  have h4 : c 1 ≠ 0 := fun h0 => by
    have := LinearMap.congr_fun (Units.inv_mul (𝓡.ribbon T h)) (1 : k)
    rw [Module.End.mul_apply, show (𝓡.ribbon T h : Module.End k k) 1 = 0 from h0, map_zero] at this
    exact zero_ne_one this
  refine LinearMap.ext_ring ?_
  show c 1 = (1 : k)
  refine mul_right_cancel₀ h4 ?_
  rw [one_mul, ← hs]
  exact h3

/-- `R₂₁ R` is a homomorphism of representations. -/
theorem monodromy_isRepHom (V W : FDRep k U) (hV : 𝓡.category V) (hW : 𝓡.category W) :
    IsRepHom (V.tensor W).ρ (V.tensor W).ρ
      ((𝓡.rMatrixSwap V W hV hW * 𝓡.rMatrix V W hV hW : (Module.End k (V.V ⊗[k] W.V))ˣ) :
        Module.End k (V.V ⊗[k] W.V)) := by
  intro x
  have hν := 𝓡.ribbon_isRepHom _ (𝓡.tensor_mem V W hV hW) x
  have hm : IsRepHom (V.tensor W).ρ (V.tensor W).ρ
      (TensorProduct.map (𝓡.ribbon V hV : Module.End k V.V) (𝓡.ribbon W hW : Module.End k W.V)) :=
    IsRepHom.tensor (𝓡.ribbon_isRepHom V hV) (𝓡.ribbon_isRepHom W hW)
  have h : ((𝓡.rMatrixSwap V W hV hW * 𝓡.rMatrix V W hV hW : (Module.End k (V.V ⊗[k] W.V))ˣ) :
      Module.End k (V.V ⊗[k] W.V)) =
      ((𝓡.ribbon _ (𝓡.tensor_mem V W hV hW))⁻¹ : (Module.End k (V.tensor W).V)ˣ).val *
        TensorProduct.map (𝓡.ribbon V hV : Module.End k V.V)
          (𝓡.ribbon W hW : Module.End k W.V) :=
    (Units.eq_inv_mul_iff_mul_eq _).2 (𝓡.ribbon_tensor V W hV hW)
  rw [h]
  have hinv : Commute ((𝓡.ribbon _ (𝓡.tensor_mem V W hV hW))⁻¹).val ((V.tensor W).ρ x) :=
    Commute.units_inv_left hν
  change _ * (V.tensor W).ρ x = (V.tensor W).ρ x * _
  rw [mul_assoc, show TensorProduct.map (𝓡.ribbon V hV : Module.End k V.V)
      (𝓡.ribbon W hW : Module.End k W.V) * (V.tensor W).ρ x = (V.tensor W).ρ x * _ from hm x,
    ← mul_assoc, hinv.eq, mul_assoc]

end RibbonCompletion

end Hopf

end
