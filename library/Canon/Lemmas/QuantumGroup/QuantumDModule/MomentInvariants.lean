/-
The moment matrices commute with the two families on another factor.
-/
import Canon.QuantumGroup.QuantumDModule.Operators
import Canon.Lemmas.QuantumGroup.QuantumDModule.CommutatorGroup
import Canon.Lemmas.QuantumGroup.QuantumDModule.CrossedFamily
import Canon.Lemmas.QuantumGroup.QuantumDModule.FusionFamily

/-!
# The moment matrices on two factors

For two fusion families with the cross relation the matrix `R₂₁ μ₁ R₁₂` of the moment map
commutes with both matrices on the other factor (`commute_momentLeg_fst`,
`commute_momentLeg_snd`).
-/

open TensorProduct

namespace Hopf.RibbonCompletion

variable {k U : Type*} [Field k] [Ring U] [HopfAlgebra k U] {𝓡 : RibbonCompletion k U}
  {X : Type*} [Ring X] [Algebra k X]

variable {a b : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X}

section Commute

variable (W V : FDRep k U) (hW : 𝓡.category W) (hV : 𝓡.category V)

/-- The cross relation with the factors exchanged: `R₁₂ b₂ R₂₁ a₁ = a₁ R₁₂ b₂ R₁₂⁻¹`. -/
theorem IsCrossed.exchange (hx : 𝓡.IsCrossed a b) :
    (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] (1 : X) * secondLeg k W.V V.V X (b V hV) *
        (𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] 1 * firstLeg k W.V V.V X (a W hW) =
      firstLeg k W.V V.V X (a W hW) * (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1 *
        secondLeg k W.V V.V X (b V hV) * ((𝓡.rMatrix W V hW hV)⁻¹).val ⊗ₜ[k] 1 := by
  have e₁ : (TensorProduct.comm k V.V W.V).conj (𝓡.rMatrixSwap V W hV hW).val =
      (𝓡.rMatrix W V hW hV).val := TensorProduct.ext' fun x y => by
    simp [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]
  have e₂ : (TensorProduct.comm k V.V W.V).conj ((𝓡.rMatrixSwap V W hV hW)⁻¹).val =
      ((𝓡.rMatrix W V hW hV)⁻¹).val := TensorProduct.ext' fun x y => by
    simp [rMatrixSwap, LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.conj_apply]
  have e₃ : (TensorProduct.comm k V.V W.V).conj (𝓡.rMatrix V W hV hW).val =
      (𝓡.rMatrixSwap W V hW hV).val := rfl
  have h := congrArg (conjLeg X (TensorProduct.comm k V.V W.V)) (hx V W hV hW)
  simp only [map_mul, conjLeg_comm_firstLeg, conjLeg_comm_secondLeg, conjLeg_tmul, e₁, e₂, e₃]
    at h
  exact h

/-- `R₂₁` commutes with a homomorphism on the first factor. -/
theorem commute_rMatrixSwap_rTensor {f : Module.End k W.V} (hf : IsRepHom W.ρ W.ρ f) :
    Commute ((𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] (1 : X)) (firstLeg k W.V V.V X (f ⊗ₜ[k] 1)) := by
  rw [firstLeg_tmul]
  refine Eq.trans ?_ ((Algebra.TensorProduct.tmul_mul_tmul _ _ _ _).symm)
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  exact congrArg (· ⊗ₜ[k] ((1 : X) * 1)) (𝓡.rMatrixSwap_natural_left W V hW hV hW hf).symm

/-- The commutator lemmas on values of units. -/
private theorem commute_moment_val {A : Type*} [Monoid A] (s r a₁ b₁ a₂ b₂ : Aˣ) (ca cb : A)
    (hA : s.val * a₁.val * r.val * a₂.val = a₂.val * s.val * a₁.val * r.val)
    (hB : s.val * b₁.val * r.val * b₂.val = b₂.val * s.val * b₁.val * r.val)
    (hBA : s.val * b₁.val * r.val * a₂.val = a₂.val * s.val * b₁.val * (s⁻¹).val)
    (hBA' : r.val * b₂.val * s.val * a₁.val = a₁.val * r.val * b₂.val * (r⁻¹).val)
    (hca : a₁.val * r.val * a₂.val = r.val * ca) (hca' : Commute (s.val * r.val) ca)
    (hcb : b₁.val * r.val * b₂.val = r.val * cb) (hcb' : Commute (s.val * r.val) cb) :
    Commute (s.val * (b₁.val * (a₁⁻¹).val * (b₁⁻¹).val * a₁.val) * r.val) a₂.val ∧
      Commute (s.val * (b₁.val * (a₁⁻¹).val * (b₁⁻¹).val * a₁.val) * r.val) b₂.val := by
  have hQA : Commute (s * r) (s * a₁ * r * a₂) := by
    refine Commute.units_of_val ?_
    have e : (s * a₁ * r * a₂).val = s.val * r.val * ca := by
      simp only [Units.val_mul, mul_assoc] at hca ⊢
      rw [hca]
    rw [e, Units.val_mul]
    exact (Commute.refl _).mul_right hca'
  have hQB : Commute (s * r) (s * b₁ * r * b₂) := by
    refine Commute.units_of_val ?_
    have e : (s * b₁ * r * b₂).val = s.val * r.val * cb := by
      simp only [Units.val_mul, mul_assoc] at hcb ⊢
      rw [hcb]
    rw [e, Units.val_mul]
    exact (Commute.refl _).mul_right hcb'
  exact ⟨(QuantumDModule.commute_moment_fst (Units.ext hA) (Units.ext hBA) hQA).units_val,
    (QuantumDModule.commute_moment_snd (Units.ext hB) (Units.ext hBA') hQB).units_val⟩

variable (ha : 𝓡.IsFusionFamily a) (hb : 𝓡.IsFusionFamily b) (hx : 𝓡.IsCrossed a b)

include ha hb hx

/-- The moved moment matrix commutes with both families on the other factor. -/
private theorem commute_momentLeg :
    Commute ((𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] (1 : X) *
        firstLeg k W.V V.V X (𝓡.momentMatrix W hW (a W hW) (b W hW)) *
        (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1) (secondLeg k W.V V.V X (a V hV)) ∧
      Commute ((𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] (1 : X) *
        firstLeg k W.V V.V X (𝓡.momentMatrix W hW (a W hW) (b W hW)) *
        (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1) (secondLeg k W.V V.V X (b V hV)) := by
  set N := ((𝓡.ribbon W hW : Module.End k W.V) * (𝓡.ribbon W hW : Module.End k W.V)) with hN
  have hf : IsRepHom W.ρ W.ρ N := (𝓡.ribbon_isRepHom W hW).comp (𝓡.ribbon_isRepHom W hW)
  have hsN := (commute_rMatrixSwap_rTensor (X := X) W V hW hV hf).eq
  obtain ⟨u₁, hu₁⟩ := ha.isUnit W hW
  obtain ⟨v₁, hv₁⟩ := hb.isUnit W hW
  obtain ⟨u₂, hu₂⟩ := ha.isUnit V hV
  obtain ⟨v₂, hv₂⟩ := hb.isUnit V hV
  let F : Module.End k W.V ⊗[k] X →* Module.End k (W.V ⊗[k] V.V) ⊗[k] X :=
    firstLeg k W.V V.V X
  let S : Module.End k V.V ⊗[k] X →* Module.End k (W.V ⊗[k] V.V) ⊗[k] X :=
    secondLeg k W.V V.V X
  let I : Module.End k (W.V ⊗[k] V.V) →* Module.End k (W.V ⊗[k] V.V) ⊗[k] X :=
    (Algebra.TensorProduct.includeLeft :
      Module.End k (W.V ⊗[k] V.V) →ₐ[k] Module.End k (W.V ⊗[k] V.V) ⊗[k] X)
  have hF : ∀ x, F x = firstLeg k W.V V.V X x := fun _ => rfl
  have hS : ∀ x, S x = secondLeg k W.V V.V X x := fun _ => rfl
  have hI : ∀ x, I x = x ⊗ₜ[k] (1 : X) := fun _ => rfl
  have key := commute_moment_val (Units.map I (𝓡.rMatrixSwap W V hW hV))
    (Units.map I (𝓡.rMatrix W V hW hV)) (Units.map F u₁) (Units.map F v₁) (Units.map S u₂)
    (Units.map S v₂) (a (W.tensor V) (𝓡.tensor_mem W V hW hV))
    (b (W.tensor V) (𝓡.tensor_mem W V hW hV))
  simp only [← map_inv, Units.coe_map, hF, hS, hI, hu₁, hv₁, hu₂, hv₂] at key
  have hc : ∀ c : ∀ W, 𝓡.category W → Module.End k W.V ⊗[k] X, 𝓡.IsFusionFamily c →
      Commute ((𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] (1 : X) * (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1)
        (c (W.tensor V) (𝓡.tensor_mem W V hW hV)) := fun c hc => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    exact hc.commute_monodromy W V hW hV
  obtain ⟨k₁, k₂⟩ := key (ha.reflection W V hW hV) (hb.reflection W V hW hV) (hx W V hW hV)
    (hx.exchange W V hW hV) (ha.fusion W V hW hV) (hc a ha) (hb.fusion W V hW hV) (hc b hb)
  have hμ : (𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] (1 : X) *
        firstLeg k W.V V.V X (𝓡.momentMatrix W hW (a W hW) (b W hW)) *
        (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1 =
      firstLeg k W.V V.V X (N ⊗ₜ[k] 1) * ((𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] (1 : X) *
        (firstLeg k W.V V.V X (b W hW) * firstLeg k W.V V.V X (u₁⁻¹).val *
          firstLeg k W.V V.V X (v₁⁻¹).val * firstLeg k W.V V.V X (a W hW)) *
        (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1) := by
    rw [momentMatrix, ← hN, map_mul, ← mul_assoc, hsN, ← hu₁, ← hv₁, Ring.inverse_unit,
      Ring.inverse_unit, map_mul, map_mul, map_mul]
    simp only [mul_assoc]
  have hN₂ : ∀ t, Commute (firstLeg k W.V V.V X (N ⊗ₜ[k] 1)) (secondLeg k W.V V.V X t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul g x =>
      rw [firstLeg_tmul, secondLeg_tmul, commute_iff_eq, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      exact congrArg (· ⊗ₜ[k] x) (TensorProduct.ext' fun _ _ => rfl)
    | add p q hp hq => rw [map_add]; exact hp.add_right hq
  rw [hμ]
  exact ⟨(hN₂ _).mul_left k₁, (hN₂ _).mul_left k₂⟩

/-- `R₂₁ μ₁ R₁₂` commutes with `a₂`. -/
theorem commute_momentLeg_fst :
    Commute ((𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] (1 : X) *
        firstLeg k W.V V.V X (𝓡.momentMatrix W hW (a W hW) (b W hW)) *
        (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1) (secondLeg k W.V V.V X (a V hV)) :=
  (commute_momentLeg W V hW hV ha hb hx).1

/-- `R₂₁ μ₁ R₁₂` commutes with `b₂`. -/
theorem commute_momentLeg_snd :
    Commute ((𝓡.rMatrixSwap W V hW hV).val ⊗ₜ[k] (1 : X) *
        firstLeg k W.V V.V X (𝓡.momentMatrix W hW (a W hW) (b W hW)) *
        (𝓡.rMatrix W V hW hV).val ⊗ₜ[k] 1) (secondLeg k W.V V.V X (b V hV)) :=
  (commute_momentLeg W V hW hV ha hb hx).2

end Commute

end Hopf.RibbonCompletion
