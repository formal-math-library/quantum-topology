import Canon.Other.Proofs.HopfAlgebra.Integral
import Canon.Other.Proofs.Lemmas.HopfAlgebra.AdInvariant
import Canon.Other.Proofs.Lemmas.HopfAlgebra.Quasitriangular
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Integrals of finite-dimensional Hopf algebras

A non-zero left integral `χ` of a finite-dimensional Hopf algebra is a Frobenius form and the only
one up to a scalar. The integral element `Λ` with `χ (y Λ) = ε y` gives the modular character
`α h = χ (Λ h)`, the Nakayama automorphism of `χ` is `x ↦ ∑ S²(x') α(S x'')`, and `χ` is
ad-invariant exactly when the Hopf algebra is unimodular.

## Main results

* `Canon.IsLeftIntegral.eq_zero_of_forall_apply_mul`: non-degeneracy.
* `Canon.IsLeftIntegral.exists_eq_smul`: uniqueness.
* `Canon.IsLeftIntegral.mul_comm_modularCharacter`: the Nakayama automorphism.
* `Canon.IsLeftIntegral.isAdInvariant_iff_unimodular`: ad-invariance and unimodularity.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra WithConv

namespace Canon

section CommRing

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- The right hit `x ↦ ∑ φ(x'') x'` by a functional `φ`. -/
def rightHit (φ : H →ₗ[k] k) : H →ₗ[k] H :=
  (TensorProduct.rid k H).toLinearMap ∘ₗ φ.lTensor H ∘ₗ comul

/-- The left hit `x ↦ ∑ φ(x') x''` by a functional `φ`. -/
def leftHit (φ : H →ₗ[k] k) : H →ₗ[k] H :=
  (TensorProduct.lid k H).toLinearMap ∘ₗ φ.rTensor H ∘ₗ comul

/-- The right hit in terms of a decomposition of `Δ x`. -/
lemma rightHit_eq_sum (φ : H →ₗ[k] k) (x : H) :
    rightHit φ x = ∑ i ∈ (ℛ k x).index, φ ((ℛ k x).right i) • (ℛ k x).left i := by
  rw [rightHit, LinearMap.comp_apply, LinearMap.comp_apply, ← (ℛ k x).eq]
  simp [map_sum]

/-- The right hit by the counit is the identity. -/
@[simp] lemma rightHit_counit (x : H) : rightHit (counit (R := k) (A := H)) x = x := by
  simp [rightHit]

/-- The counit of a right hit is the functional itself. -/
lemma counit_rightHit (φ : H →ₗ[k] k) (x : H) : counit (R := k) (rightHit φ x) = φ x := by
  rw [rightHit_eq_sum, map_sum]
  conv_rhs => rw [← sum_counit_smul (ℛ k x)]
  simp [map_sum, mul_comm]

/-- A left integral is a functional whose right hit is scalar. -/
lemma isLeftIntegral_iff_rightHit {χ : H →ₗ[k] k} :
    IsLeftIntegral χ ↔ ∀ x, rightHit χ x = χ x • 1 :=
  Iff.rfl

/-- Iterated right hits are right hits by the convolution product. -/
lemma rightHit_rightHit (φ ψ : H →ₗ[k] k) (x : H) :
    rightHit φ (rightHit ψ x) = rightHit (toConv φ * toConv ψ).ofConv x := by
  have h := congrArg
    ((TensorProduct.rid k H).toLinearMap ∘ₗ
      ((LinearMap.mul' k k ∘ₗ TensorProduct.map φ ψ).lTensor H))
    (Coalgebra.coassoc_apply (R := k) x)
  simp only [LinearMap.comp_apply] at h
  refine (Eq.trans ?_ h).trans ?_
  · rw [← (ℛ k x).eq, rightHit_eq_sum ψ]
    simp only [map_sum, map_smul, LinearMap.rTensor_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rightHit_eq_sum φ, ← (ℛ k ((ℛ k x).left i)).eq]
    simp [map_sum, TensorProduct.sum_tmul, Finset.smul_sum, smul_smul, mul_comm]
  · rw [← (ℛ k x).eq, rightHit_eq_sum]
    simp [map_sum, LinearMap.convMul_def]

/-- For a left integral, `∑ χ(y x'') x' = S (∑ χ(y'' x) y')`. -/
theorem IsLeftIntegral.rightHit_mulLeft {χ : H →ₗ[k] k} (hχ : IsLeftIntegral χ) (x y : H) :
    rightHit (χ ∘ₗ LinearMap.mulLeft k y) x =
      antipode k (rightHit (χ ∘ₗ LinearMap.mulRight k x) y) := by
  let P : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ χ.lTensor H
  have hP : ∀ (a : H) (z : H ⊗[k] H), P ((a ⊗ₜ 1) * z) = a * P z := fun a z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [P]
    | add b c hb hc => simp only [mul_add, map_add, hb, hc]
  let W : H →ₗ[k] H := P ∘ₗ LinearMap.mulRight k (comul (R := k) x) ∘ₗ
    (TensorProduct.mk k H H 1)
  let V : H →ₗ[k] H := LinearMap.toSpanSingleton k H 1 ∘ₗ χ ∘ₗ LinearMap.mulRight k x
  have hW : W y = rightHit (χ ∘ₗ LinearMap.mulLeft k y) x := by
    rw [rightHit_eq_sum]
    simp only [W, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.mulRight_apply]
    rw [← (ℛ k x).eq]
    simp [P, Finset.mul_sum, map_sum]
  have hWV : toConv LinearMap.id * toConv W = toConv V := by
    ext z
    rw [(ℛ k z).convMul_apply]
    simp only [LinearMap.id_apply, W, V, LinearMap.comp_apply, TensorProduct.mk_apply,
      LinearMap.mulRight_apply, LinearMap.toSpanSingleton_apply, ← hP, ← mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← map_sum, ← Finset.sum_mul]
    rw [(ℛ k z).eq, ← Bialgebra.comul_mul]
    exact hχ _
  have hfin : toConv W = toConv (antipode k) * toConv V := by
    rw [← hWV, ← mul_assoc, LinearMap.antipode_mul_id, one_mul]
  rw [← hW, rightHit_eq_sum, map_sum]
  refine (LinearMap.congr_fun (congrArg ofConv hfin) y).trans ?_
  rw [(ℛ k y).convMul_apply]
  simp [V]

/-- For a left integral, `S (∑ χ(x'' y) x') = ∑ χ(x y'') y'`. -/
theorem IsLeftIntegral.antipode_rightHit_mulRight {χ : H →ₗ[k] k} (hχ : IsLeftIntegral χ)
    (x y : H) :
    antipode k (rightHit (χ ∘ₗ LinearMap.mulRight k y) x) =
      rightHit (χ ∘ₗ LinearMap.mulLeft k x) y := by
  let P : H ⊗[k] H →ₗ[k] H := (TensorProduct.rid k H).toLinearMap ∘ₗ χ.lTensor H
  have hP : ∀ (a : H) (z : H ⊗[k] H), P (z * (a ⊗ₜ 1)) = P z * a := fun a z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul b c => simp [P]
    | add b c hb hc => simp only [add_mul, map_add, hb, hc]
  let W : H →ₗ[k] H := antipode k ∘ₗ P ∘ₗ LinearMap.mulLeft k (comul (R := k) x) ∘ₗ
    (TensorProduct.mk k H H 1)
  let V : H →ₗ[k] H := LinearMap.toSpanSingleton k H 1 ∘ₗ χ ∘ₗ LinearMap.mulLeft k x
  have hW : W y = antipode k (rightHit (χ ∘ₗ LinearMap.mulRight k y) x) := by
    rw [rightHit_eq_sum]
    simp only [W, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.mulLeft_apply]
    rw [← (ℛ k x).eq]
    simp [P, Finset.sum_mul, map_sum]
  have hWV : toConv (antipode k) * toConv W = toConv V := by
    ext z
    rw [(ℛ k z).convMul_apply]
    simp only [W, V, LinearMap.comp_apply, TensorProduct.mk_apply, LinearMap.mulLeft_apply,
      LinearMap.toSpanSingleton_apply, ← antipode_mul_antidistrib, ← hP, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, ← map_sum, ← Finset.mul_sum]
    rw [(ℛ k z).eq, ← Bialgebra.comul_mul]
    rw [show P (comul (x * z)) = χ (x * z) • 1 from hχ _, map_smul, antipode_one]
  have hfin : toConv W = toConv LinearMap.id * toConv V := by
    rw [← hWV, ← mul_assoc, LinearMap.id_mul_antipode, one_mul]
  rw [← hW]
  refine (LinearMap.congr_fun (congrArg ofConv hfin) y).trans ?_
  rw [(ℛ k y).convMul_apply, rightHit_eq_sum]
  simp [V]

/-- An algebra character composed twice with the antipode is itself. -/
lemma algHom_antipode_antipode (α : H →ₐ[k] k) (x : H) :
    α (antipode k (antipode k x)) = α x := by
  let β : H →ₗ[k] k := α.toLinearMap ∘ₗ antipode k
  have h₁ : toConv α.toLinearMap * toConv β = 1 := by
    ext z
    rw [(ℛ k z).convMul_apply]
    simpa [β, map_sum] using congr(α $(sum_mul_antipode_eq_algebraMap_counit (ℛ k z)))
  have h₂ : toConv β * toConv (β ∘ₗ antipode k) = 1 := by
    ext z
    rw [(ℛ k z).convMul_apply]
    have h := congr(α (antipode k $(sum_mul_antipode_eq_algebraMap_counit (ℛ k z))))
    simpa [β, map_sum, antipode_mul_antidistrib, mul_comm, Algebra.algebraMap_eq_smul_one,
      antipode_one] using h
  exact (LinearMap.congr_fun (congrArg ofConv (left_inv_eq_right_inv h₁ h₂)) x).symm

end CommRing

section Field

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
  {χ : H →ₗ[k] k}

/-- A non-zero left integral has no right annihilator. -/
theorem IsLeftIntegral.eq_zero_of_forall_apply_mul (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) {x : H}
    (hx : ∀ y, χ (y * x) = 0) : x = 0 := by
  let b := Module.finBasis k H
  let c : Fin (Module.finrank k H) → H → H := fun j z =>
    TensorProduct.lid k H ((b.coord j).rTensor H (comul z))
  have hdec : ∀ t : H ⊗[k] H,
      t = ∑ j, b j ⊗ₜ[k] TensorProduct.lid k H ((b.coord j).rTensor H t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul p q =>
      conv_lhs => rw [← b.sum_repr p, TensorProduct.sum_tmul]
      simp [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add p q hp hq =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ← hp, ← hq]
  have hc : ∀ z : H, (∀ y, χ (y * z) = 0) → ∀ j y, χ (y * c j z) = 0 := fun z hz j y => by
    have h0 : rightHit (χ ∘ₗ LinearMap.mulLeft k y) z = 0 := by
      rw [hχ.rightHit_mulLeft, rightHit_eq_sum]
      simp [hz]
    rw [rightHit_eq_sum] at h0
    simp only [c]
    rw [← (ℛ k z).eq]
    simpa [map_sum, Finset.mul_sum, smul_eq_mul, mul_comm] using congr(b.coord j $h0)
  have hε : ∀ z : H, (∀ y, χ (y * z) = 0) → counit (R := k) z = 0 := fun z hz => by
    obtain ⟨w, hw⟩ : ∃ w, χ w ≠ 0 := by
      by_contra! h
      exact hne (LinearMap.ext fun w => by simpa using h w)
    have h := mul_antipode_rTensor_comul_apply (R := k) z
    rw [hdec (comul z)] at h
    have h' := congr(χ (w * $h))
    simp only [map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply, Finset.mul_sum,
      ← mul_assoc] at h'
    rw [Finset.sum_eq_zero fun j _ => hc z hz j _] at h'
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul] at h'
    exact (mul_eq_zero.1 h'.symm).resolve_right hw
  have h := rightHit_counit (k := k) x
  rw [rightHit, LinearMap.comp_apply, LinearMap.comp_apply, hdec (comul x)] at h
  rw [← h, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [LinearMap.lTensor_tmul, hε _ (hc x hx j)]
  simp

/-- A non-zero left integral identifies `H` with its dual by `x ↦ χ (· x)`. -/
def IsLeftIntegral.pairingEquiv (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) :
    H ≃ₗ[k] Module.Dual k H :=
  LinearEquiv.ofBijective (LinearMap.compr₂ (LinearMap.mul k H).flip χ) (by
    have hi : Function.Injective (LinearMap.compr₂ (LinearMap.mul k H).flip χ) :=
      (injective_iff_map_eq_zero _).2 fun x hx =>
        hχ.eq_zero_of_forall_apply_mul hne fun y => LinearMap.congr_fun hx y
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hi⟩)

/-- The element paired with `φ` represents it. -/
lemma IsLeftIntegral.apply_mul_pairingEquiv_symm (hχ : IsLeftIntegral χ) (hne : χ ≠ 0)
    (φ : Module.Dual k H) (y : H) : χ (y * (hχ.pairingEquiv hne).symm φ) = φ y :=
  LinearMap.congr_fun ((hχ.pairingEquiv hne).apply_symm_apply φ) y

/-- A non-zero left integral has no left annihilator. -/
theorem IsLeftIntegral.eq_zero_of_forall_mul_apply (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) {x : H}
    (hx : ∀ y, χ (x * y) = 0) : x = 0 :=
  (Module.forall_dual_apply_eq_zero_iff k x).1 fun φ => by
    rw [← hχ.apply_mul_pairingEquiv_symm hne φ]
    exact hx _

/-- Two elements with the same pairings against a non-zero left integral are equal. -/
theorem IsLeftIntegral.ext_apply_mul (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) {a b : H}
    (h : ∀ y, χ (y * a) = χ (y * b)) : a = b :=
  sub_eq_zero.1 (hχ.eq_zero_of_forall_apply_mul hne fun y => by simp [mul_sub, h y])

/-- A left integral is a multiple of any non-zero one. -/
theorem IsLeftIntegral.exists_eq_smul (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) {μ : H →ₗ[k] k}
    (hμ : IsLeftIntegral μ) : ∃ a : k, μ = a • χ := by
  set b := (hχ.pairingEquiv hne).symm μ
  have hμb : χ ∘ₗ LinearMap.mulRight k b = μ :=
    LinearMap.ext fun y => hχ.apply_mul_pairingEquiv_symm hne μ y
  have hb : ∀ x, rightHit (χ ∘ₗ LinearMap.mulLeft k x) b = χ (x * b) • 1 := fun x => by
    rw [← hχ.antipode_rightHit_mulRight, hμb, isLeftIntegral_iff_rightHit.1 hμ, map_smul,
      antipode_one, hχ.apply_mul_pairingEquiv_symm hne μ x]
  have hb' : ∀ ψ : Module.Dual k H, rightHit ψ b = ψ b • 1 := fun ψ => by
    have hsurj : ∃ x, χ ∘ₗ LinearMap.mulLeft k x = ψ := by
      let F : H →ₗ[k] Module.Dual k H := LinearMap.compr₂ (LinearMap.mul k H) χ
      have hi : Function.Injective F := (injective_iff_map_eq_zero _).2 fun x hx =>
        hχ.eq_zero_of_forall_mul_apply hne fun y => LinearMap.congr_fun hx y
      obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := F) Subspace.dual_finrank_eq.symm).1 hi ψ
      exact ⟨x, LinearMap.ext fun y => LinearMap.congr_fun hx y⟩
    obtain ⟨x, rfl⟩ := hsurj
    exact hb x
  refine ⟨counit (R := k) b, LinearMap.ext fun y => ?_⟩
  rw [← hμb, LinearMap.comp_apply, LinearMap.mulRight_apply]
  conv_lhs => rw [← rightHit_counit (k := k) b, hb']
  simp

/-- The integral element `Λ` of `χ`, with `χ (y Λ) = ε y`. -/
def IsLeftIntegral.integralElement (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) : H :=
  (hχ.pairingEquiv hne).symm counit

/-- The defining equation of the integral element. -/
lemma IsLeftIntegral.apply_mul_integralElement (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) (y : H) :
    χ (y * hχ.integralElement hne) = counit (R := k) y :=
  hχ.apply_mul_pairingEquiv_symm hne _ y

/-- The integral element is a left integral in `H`. -/
theorem IsLeftIntegral.mul_integralElement (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) (h : H) :
    h * hχ.integralElement hne = counit (R := k) h • hχ.integralElement hne :=
  hχ.ext_apply_mul hne fun y => by
    rw [← mul_assoc, mul_smul_comm, map_smul, hχ.apply_mul_integralElement,
      hχ.apply_mul_integralElement, Bialgebra.counit_mul, smul_eq_mul, mul_comm]

/-- A left integral in `H` is a multiple of the integral element. -/
theorem IsLeftIntegral.eq_smul_integralElement (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) {L : H}
    (hL : ∀ h, h * L = counit (R := k) h • L) : L = χ L • hχ.integralElement hne :=
  hχ.ext_apply_mul hne fun y => by
    rw [hL, map_smul, mul_smul_comm, map_smul, hχ.apply_mul_integralElement, smul_eq_mul,
      smul_eq_mul, mul_comm]

/-- Right multiples of the integral element. -/
theorem IsLeftIntegral.integralElement_mul (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) (h : H) :
    hχ.integralElement hne * h =
      χ (hχ.integralElement hne * h) • hχ.integralElement hne :=
  hχ.eq_smul_integralElement hne fun a => by
    rw [← mul_assoc, hχ.mul_integralElement, smul_mul_assoc]

/-- The modular character `α h = χ (Λ h)`, with `Λ h = α(h) Λ`. -/
def IsLeftIntegral.modularCharacter (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) : H →ₐ[k] k :=
  AlgHom.ofLinearMap (χ ∘ₗ LinearMap.mulLeft k (hχ.integralElement hne))
    (by
      have h := hχ.apply_mul_integralElement hne 1
      simp only [one_mul, Bialgebra.counit_one] at h
      simpa using h)
    (fun a b => by
      have h := hχ.apply_mul_integralElement hne 1
      simp only [one_mul, Bialgebra.counit_one] at h
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc]
      rw [hχ.integralElement_mul hne a]
      simp [h])

/-- The defining property of the modular character. -/
theorem IsLeftIntegral.integralElement_mul_eq (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) (h : H) :
    hχ.integralElement hne * h =
      hχ.modularCharacter hne h • hχ.integralElement hne :=
  hχ.integralElement_mul hne h

/-- The Nakayama automorphism: `χ (x y) = χ (y ∑ α(S z'') z')` with `z = S² x`. -/
theorem IsLeftIntegral.mul_comm_modularCharacter (hχ : IsLeftIntegral χ) (hne : χ ≠ 0)
    (x y : H) :
    χ (x * y) =
      χ (y * rightHit ((hχ.modularCharacter hne).toLinearMap ∘ₗ antipode k)
        (antipode k (antipode k x))) := by
  set n := (hχ.pairingEquiv hne).symm (χ ∘ₗ LinearMap.mulLeft k x)
  have hn : χ ∘ₗ LinearMap.mulRight k n = χ ∘ₗ LinearMap.mulLeft k x :=
    LinearMap.ext fun z => hχ.apply_mul_pairingEquiv_symm hne _ z
  set α := hχ.modularCharacter hne
  have hS : antipode k (antipode k x) = rightHit α.toLinearMap n := by
    have hΛ : χ ∘ₗ LinearMap.mulRight k (hχ.integralElement hne) = counit :=
      LinearMap.ext (hχ.apply_mul_integralElement hne)
    have h₁ := hχ.rightHit_mulLeft (hχ.integralElement hne) x
    rw [hΛ, rightHit_counit] at h₁
    have h₂ := hχ.antipode_rightHit_mulRight (hχ.integralElement hne) n
    rw [hn, h₁] at h₂
    exact h₂
  have hinv : toConv (α.toLinearMap ∘ₗ antipode k) * toConv α.toLinearMap = 1 := by
    ext z
    rw [(ℛ k z).convMul_apply]
    simpa [map_sum] using congr(α $(sum_antipode_mul_eq_algebraMap_counit (ℛ k z)))
  have h1 : (1 : WithConv (H →ₗ[k] k)).ofConv = counit := by
    rw [LinearMap.convOne_def]
    ext z
    simp
  rw [hS, rightHit_rightHit, hinv, h1, rightHit_counit]
  exact (hχ.apply_mul_pairingEquiv_symm hne (χ ∘ₗ LinearMap.mulLeft k x) y).symm

/-- A non-zero left integral is ad-invariant exactly when its modular character is the counit. -/
theorem IsLeftIntegral.isAdInvariant_iff_modularCharacter (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) :
    IsAdInvariant χ ↔ ∀ h, hχ.modularCharacter hne h = counit (R := k) h := by
  set α := hχ.modularCharacter hne
  constructor
  · intro had h
    have e : ∀ x, rightHit (α.toLinearMap ∘ₗ antipode k) (antipode k (antipode k x)) =
        antipode k (antipode k x) := fun x => hχ.ext_apply_mul hne fun y => by
      rw [← hχ.mul_comm_modularCharacter hne, had.mul_comm]
    have h₁ := congr(counit (R := k) $(e h))
    rw [counit_rightHit, counit_antipode, counit_antipode] at h₁
    have h₂ := algHom_antipode_antipode α h
    have e' := congr(counit (R := k) $(e (antipode k h)))
    rw [counit_rightHit, counit_antipode, counit_antipode, counit_antipode] at e'
    rw [← e', LinearMap.comp_apply, AlgHom.toLinearMap_apply, algHom_antipode_antipode α,
      algHom_antipode_antipode α]
  · intro hα
    refine isAdInvariant_of_mul_comm fun x y => ?_
    have e : α.toLinearMap ∘ₗ antipode k = counit := LinearMap.ext fun z => by
      simp [hα]
    rw [hχ.mul_comm_modularCharacter hne, e, rightHit_counit]

/-- A non-zero left integral is ad-invariant exactly when the Hopf algebra is unimodular: left
integrals in `H` are right integrals. -/
theorem IsLeftIntegral.isAdInvariant_iff_unimodular (hχ : IsLeftIntegral χ) (hne : χ ≠ 0) :
    IsAdInvariant χ ↔ ∀ L : H, (∀ h, h * L = counit (R := k) h • L) →
      ∀ h, L * h = counit (R := k) h • L := by
  rw [hχ.isAdInvariant_iff_modularCharacter hne]
  refine ⟨fun hα L hL h => ?_, fun hu h => ?_⟩
  · rw [hχ.eq_smul_integralElement hne hL, smul_mul_assoc, hχ.integralElement_mul_eq hne, hα,
      smul_comm]
  · have e := congr(χ $(hu _ (hχ.mul_integralElement hne) h))
    have h1 := hχ.apply_mul_integralElement hne 1
    rw [one_mul, Bialgebra.counit_one] at h1
    rw [map_smul, h1, smul_eq_mul, mul_one] at e
    exact e

end Field

end Canon

end
