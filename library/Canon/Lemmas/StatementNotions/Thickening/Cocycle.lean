import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# The cocycle of a linear lift

Let `p : A' → B` be a map of algebras whose kernel has square zero. A linear lift to `A'` of an
algebra map from a Hopf algebra to `B` is invertible for convolution. Where it is exchanged with the
elements of `A'` by an action, it is multiplicative up to a two-cocycle with central values. Where
this cocycle becomes a coboundary, the lift can be corrected to an algebra map.

## Main results

* `StatementNotions.Thickening.exists_cocycle`: the cocycle.
* `StatementNotions.Thickening.exists_algHom_of_cochain`: the corrected lift.
-/

open Coalgebra TensorProduct WithConv

noncomputable section

namespace StatementNotions.Thickening

section Convolution

variable {k C D E A : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
  [AddCommGroup D] [Module k D] [Coalgebra k D] [AddCommGroup E] [Module k E] [Coalgebra k E]
  [Ring A] [Algebra k A]

variable (k C D) in
/-- The counit on the second factor. -/
private def fstMap : C ⊗[k] D →ₗc[k] C :=
  (Coalgebra.TensorProduct.rid k k C).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (CoalgHom.id k C) (counitCoalgHom k D))

variable (k C D) in
/-- The counit on the first factor. -/
private def sndMap : C ⊗[k] D →ₗc[k] D :=
  (Coalgebra.TensorProduct.lid k D).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (counitCoalgHom k C) (CoalgHom.id k D))

private theorem fstMap_tmul (c : C) (d : D) :
    fstMap k C D (c ⊗ₜ d) = counit (R := k) d • c := rfl

private theorem sndMap_tmul (c : C) (d : D) :
    sndMap k C D (c ⊗ₜ d) = counit (R := k) c • d := rfl

private theorem conv_tmul (f g : C ⊗[k] D →ₗ[k] A) (c : C) (d : D) :
    (toConv f * toConv g) (c ⊗ₜ d) = ∑ i ∈ (ℛ k c).index, ∑ j ∈ (ℛ k d).index,
      f ((ℛ k c).left i ⊗ₜ (ℛ k d).left j) * g ((ℛ k c).right i ⊗ₜ (ℛ k d).right j) := by
  rw [LinearMap.convMul_apply, comul_tmul]
  conv_lhs => rw [← (ℛ k c).eq, ← (ℛ k d).eq]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
    AlgebraTensorModule.tensorTensorTensorComm_tmul, _root_.TensorProduct.map_tmul,
    LinearMap.mul'_apply]
  exact Finset.sum_comm

private theorem sum_map_smul_counit (f : C →ₗ[k] A) (c : C) :
    ∑ i ∈ (ℛ k c).index, counit (R := k) ((ℛ k c).right i) • f ((ℛ k c).left i) = f c := by
  have h := congr($(mul_one (toConv f)) c)
  rw [(ℛ k c).convMul_apply] at h
  simpa [Algebra.smul_def, Algebra.commutes] using h

private theorem sum_counit_smul_map (f : C →ₗ[k] A) (c : C) :
    ∑ i ∈ (ℛ k c).index, counit (R := k) ((ℛ k c).left i) • f ((ℛ k c).right i) = f c := by
  simpa using congr(f $(Coalgebra.sum_counit_smul (ℛ k c)))

private theorem conv_fst_snd (f : C →ₗ[k] A) (g : D →ₗ[k] A) (c : C) (d : D) :
    (toConv (f ∘ₗ (fstMap k C D).toLinearMap) * toConv (g ∘ₗ (sndMap k C D).toLinearMap))
      (c ⊗ₜ d) = f c * g d := by
  rw [conv_tmul, ← sum_map_smul_counit f c, ← sum_counit_smul_map g d, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [fstMap_tmul, sndMap_tmul, smul_smul, mul_comm]

private theorem conv_snd_fst (f : C →ₗ[k] A) (g : D →ₗ[k] A) (c : C) (d : D) :
    (toConv (g ∘ₗ (sndMap k C D).toLinearMap) * toConv (f ∘ₗ (fstMap k C D).toLinearMap))
      (c ⊗ₜ d) = g d * f c := by
  rw [conv_tmul, ← sum_counit_smul_map f c, ← sum_map_smul_counit g d, Finset.sum_mul_sum,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp [fstMap_tmul, sndMap_tmul, smul_smul, mul_comm]

private theorem convMul_comp (m : E →ₗc[k] C) (f g : C →ₗ[k] A) :
    toConv (f ∘ₗ m.toLinearMap) * toConv (g ∘ₗ m.toLinearMap) =
      toConv ((toConv f * toConv g).ofConv ∘ₗ m.toLinearMap) :=
  WithConv.ext (LinearMap.convMul_comp_coalgHom_distrib (toConv f) (toConv g) m).symm

private theorem convOne_comp (m : E →ₗc[k] C) :
    (1 : WithConv (C →ₗ[k] A)).ofConv ∘ₗ m.toLinearMap = (1 : WithConv (E →ₗ[k] A)).ofConv := by
  ext x
  simp

private theorem conv_eq_zero {B : Type*} [Ring B] [Algebra k B] {p : A →ₐ[k] B}
    (hp : ∀ a b, p a = 0 → p b = 0 → a * b = 0) {u v : WithConv (C →ₗ[k] A)}
    (hu : ∀ c, p (u c) = 0) (hv : ∀ c, p (v c) = 0) : u * v = 0 := by
  refine WithConv.ext (LinearMap.ext fun c ↦ ?_)
  rw [(ℛ k c).convMul_apply]
  exact Finset.sum_eq_zero fun i _ ↦ hp _ _ (hu _) (hv _)

/-- Convolution with a map whose image in the quotient is invertible. -/
private theorem exists_conv_inverse {B : Type*} [Ring B] [Algebra k B] {p : A →ₐ[k] B}
    (hp : ∀ a b, p a = 0 → p b = 0 → a * b = 0) {f g : C →ₗ[k] A}
    (h₁ : ∀ c, p ((toConv f * toConv g) c) = p ((1 : WithConv (C →ₗ[k] A)) c))
    (h₂ : ∀ c, p ((toConv g * toConv f) c) = p ((1 : WithConv (C →ₗ[k] A)) c)) :
    ∃ f' : C →ₗ[k] A, toConv f * toConv f' = 1 ∧ toConv f' * toConv f = 1 := by
  obtain ⟨u, hu⟩ : ∃ u, u = toConv f * toConv g - 1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = toConv g * toConv f - 1 := ⟨_, rfl⟩
  have hu0 : ∀ c, p (u c) = 0 := fun c ↦ by
    subst hu
    exact (map_sub p _ _).trans (sub_eq_zero.2 (h₁ c))
  have hv0 : ∀ c, p (v c) = 0 := fun c ↦ by
    subst hv
    exact (map_sub p _ _).trans (sub_eq_zero.2 (h₂ c))
  have hr : toConv f * (toConv g * (1 - u)) = 1 := by
    rw [← mul_assoc, sub_eq_iff_eq_add.1 hu.symm, mul_sub, mul_one, add_mul, one_mul,
      conv_eq_zero hp hu0 hu0, zero_add, add_sub_cancel_left]
  have hl : (1 - v) * toConv g * toConv f = 1 := by
    rw [mul_assoc, sub_eq_iff_eq_add.1 hv.symm, sub_mul, one_mul, mul_add, mul_one,
      conv_eq_zero hp hv0 hv0, zero_add, add_sub_cancel_left]
  refine ⟨(toConv g * (1 - u)).ofConv, hr, ?_⟩
  rw [toConv_ofConv, ← left_inv_eq_right_inv hl hr, hl]

variable (k C) in
/-- The multiples of an element by the counit. -/
private def constMap (x : A) : C →ₗ[k] A := LinearMap.toSpanSingleton k A x ∘ₗ counit

private theorem conv_const (f : C →ₗ[k] A) (x : A) (c : C) :
    (toConv f * toConv (constMap k C x)) c = f c * x := by
  rw [(ℛ k c).convMul_apply, ← sum_map_smul_counit f c, Finset.sum_mul]
  simp [constMap]

private theorem const_conv (f : C →ₗ[k] A) (x : A) (c : C) :
    (toConv (constMap k C x) * toConv f) c = x * f c := by
  rw [(ℛ k c).convMul_apply, ← sum_counit_smul_map f c, Finset.mul_sum]
  simp [constMap]

private theorem constMap_comp (m : E →ₗc[k] C) (x : A) :
    constMap k C x ∘ₗ m.toLinearMap = constMap k E x := by
  ext
  simp [constMap]

end Convolution

section Hopf

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
  {A A' B : Type*} [Ring A] [Algebra k A] [Ring A'] [Algebra k A'] [Ring B] [Algebra k B]
  {α : H →ₐ[k] Module.End k A} {π : A →ₐ[k] A'} {p : A' →ₐ[k] B}

/-- The convolution inverse of a linear lift. -/
private theorem exists_inverse_lift (hp : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    {φ : H →ₐ[k] B} {θ : H →ₗ[k] A'} (hφ : ∀ h, p (θ h) = φ h) :
    ∃ θ' : H →ₗ[k] A', toConv θ * toConv θ' = 1 ∧ toConv θ' * toConv θ = 1 := by
  refine exists_conv_inverse (g := θ ∘ₗ HopfAlgebra.antipode k) hp (fun c ↦ ?_) fun c ↦ ?_
  · rw [(ℛ k c).convMul_apply]
    simp only [map_sum, map_mul, hφ, LinearMap.comp_apply, LinearMap.convOne_apply, AlgHom.commutes]
    simp only [← map_mul, ← map_sum, HopfAlgebra.sum_mul_antipode_eq_algebraMap_counit,
      AlgHom.commutes]
  · rw [(ℛ k c).convMul_apply]
    simp only [map_sum, map_mul, hφ, LinearMap.comp_apply, LinearMap.convOne_apply, AlgHom.commutes]
    simp only [← map_mul, ← map_sum, HopfAlgebra.sum_antipode_mul_eq_algebraMap_counit,
      AlgHom.commutes]

/-- The two factors of a product of values of a lift are exchanged with the elements. -/
private theorem conv_lift_const {θ : H →ₗ[k] A'} (hθ : ∀ h a, θ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * θ ((ℛ k h).right i)) (y : A) :
    toConv (θ ∘ₗ (fstMap k H H).toLinearMap) * toConv (θ ∘ₗ (sndMap k H H).toLinearMap) *
        toConv (constMap k (H ⊗[k] H) (π y)) =
      toConv ((π.toLinearMap ∘ₗ α.toLinearMap.flip y) ∘ₗ
          (Bialgebra.mulCoalgHom k H).toLinearMap) *
        (toConv (θ ∘ₗ (fstMap k H H).toLinearMap) *
          toConv (θ ∘ₗ (sndMap k H H).toLinearMap)) := by
  refine WithConv.ext (TensorProduct.ext' fun a b ↦ ?_)
  refine (conv_const (toConv (θ ∘ₗ (fstMap k H H).toLinearMap) *
    toConv (θ ∘ₗ (sndMap k H H).toLinearMap)).ofConv (π y) (a ⊗ₜ b)).trans ?_
  refine Eq.trans ?_ (conv_tmul _ (toConv (θ ∘ₗ (fstMap k H H).toLinearMap) *
    toConv (θ ∘ₗ (sndMap k H H).toLinearMap)).ofConv a b).symm
  rw [conv_fst_snd, mul_assoc, hθ b, Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_assoc, hθ a, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [conv_fst_snd, mul_assoc]
  simp

/-- The cocycle of a lift as an element of the convolution algebra. -/
private theorem exists_conv_cocycle (hπ : Function.Surjective π)
    (hp : ∀ a b, p a = 0 → p b = 0 → a * b = 0) {φ : H →ₐ[k] B} {θ : H →ₗ[k] A'}
    (hθ : ∀ h a, θ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * θ ((ℛ k h).right i))
    (hφ : ∀ h, p (θ h) = φ h) :
    ∃ τ : H ⊗[k] H →ₗ[k] A', (∀ u, p (τ u) = 0) ∧ (∀ u x, Commute (τ u) x) ∧
      toConv (θ ∘ₗ (fstMap k H H).toLinearMap) * toConv (θ ∘ₗ (sndMap k H H).toLinearMap) =
        toConv (θ ∘ₗ (Bialgebra.mulCoalgHom k H).toLinearMap) * (1 + toConv τ) := by
  obtain ⟨θ', h₁, h₂⟩ := exists_inverse_lift hp hφ
  set m := Bialgebra.mulCoalgHom k H
  have h₁' : toConv (θ ∘ₗ m.toLinearMap) * toConv (θ' ∘ₗ m.toLinearMap) = 1 := by
    rw [convMul_comp, h₁, convOne_comp]
  have h₂' : toConv (θ' ∘ₗ m.toLinearMap) * toConv (θ ∘ₗ m.toLinearMap) = 1 := by
    rw [convMul_comp, h₂, convOne_comp]
  obtain ⟨ω, hω⟩ : ∃ ω, ω = toConv (θ ∘ₗ (fstMap k H H).toLinearMap) *
    toConv (θ ∘ₗ (sndMap k H H).toLinearMap) := ⟨_, rfl⟩
  have hω0 : ∀ u, p ((ω - toConv (θ ∘ₗ m.toLinearMap)) u) = 0 := fun u ↦ by
    have h : p.toLinearMap ∘ₗ (ω - toConv (θ ∘ₗ m.toLinearMap)).ofConv = 0 :=
      TensorProduct.ext' fun a b ↦ by
        rw [LinearMap.comp_apply, ofConv_sub, LinearMap.sub_apply, hω, conv_fst_snd]
        simp [m, hφ]
    exact congr($h u)
  refine ⟨(toConv (θ' ∘ₗ m.toLinearMap) * ω - 1).ofConv, fun u ↦ ?_, fun u x ↦ ?_, ?_⟩
  · rw [← h₂', ← mul_sub, (ℛ k u).convMul_apply, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [map_mul, hω0, mul_zero]
  · obtain ⟨y, rfl⟩ := hπ x
    have hy : toConv θ * toConv (constMap k H (π y)) =
        toConv (π.toLinearMap ∘ₗ α.toLinearMap.flip y) * toConv θ :=
      WithConv.ext <| LinearMap.ext fun h ↦ by
        rw [conv_const, hθ, (ℛ k h).convMul_apply]
        rfl
    have hm : toConv (θ ∘ₗ m.toLinearMap) * toConv (constMap k (H ⊗[k] H) (π y)) =
        toConv ((π.toLinearMap ∘ₗ α.toLinearMap.flip y) ∘ₗ m.toLinearMap) *
          toConv (θ ∘ₗ m.toLinearMap) := by
      rw [← constMap_comp m, convMul_comp, hy, convMul_comp]
    have hm' : toConv (θ' ∘ₗ m.toLinearMap) *
        toConv ((π.toLinearMap ∘ₗ α.toLinearMap.flip y) ∘ₗ m.toLinearMap) =
          toConv (constMap k (H ⊗[k] H) (π y)) * toConv (θ' ∘ₗ m.toLinearMap) := by
      rw [← mul_one (_ * toConv ((π.toLinearMap ∘ₗ _) ∘ₗ _)), ← h₁', mul_assoc, ← mul_assoc _ _
        (toConv (θ' ∘ₗ m.toLinearMap)), ← hm, mul_assoc, ← mul_assoc, h₂', one_mul]
    have h : (toConv (θ' ∘ₗ m.toLinearMap) * ω - 1) * toConv (constMap k (H ⊗[k] H) (π y)) =
        toConv (constMap k (H ⊗[k] H) (π y)) * (toConv (θ' ∘ₗ m.toLinearMap) * ω - 1) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, hω, conv_lift_const hθ, ← mul_assoc, hm',
        mul_assoc]
    exact (conv_const _ (π y) u).symm.trans (congr($h u).trans (const_conv _ (π y) u))
  · rw [toConv_ofConv, add_sub_cancel, ← mul_assoc, h₁', one_mul, hω]

/-- The pullback of the law of a cocycle along a map of coalgebras. -/
private theorem conv_cocycle_comp {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]
    {θ : H →ₗ[k] A'} {τ : H ⊗[k] H →ₗ[k] A'}
    (h : toConv (θ ∘ₗ (fstMap k H H).toLinearMap) * toConv (θ ∘ₗ (sndMap k H H).toLinearMap) =
        toConv (θ ∘ₗ (Bialgebra.mulCoalgHom k H).toLinearMap) * (1 + toConv τ))
    (f : C →ₗc[k] H ⊗[k] H) {x y z : C →ₗ[k] H}
    (hx : (fstMap k H H).toLinearMap ∘ₗ f.toLinearMap = x)
    (hy : (sndMap k H H).toLinearMap ∘ₗ f.toLinearMap = y)
    (hz : (Bialgebra.mulCoalgHom k H).toLinearMap ∘ₗ f.toLinearMap = z) :
    toConv (θ ∘ₗ x) * toConv (θ ∘ₗ y) =
      toConv (θ ∘ₗ z) * (1 + toConv (τ ∘ₗ f.toLinearMap)) := by
  have h1 : (1 : WithConv (C →ₗ[k] A')) + toConv (τ ∘ₗ f.toLinearMap) =
      toConv ((1 + toConv τ).ofConv ∘ₗ f.toLinearMap) := by
    rw [ofConv_add, LinearMap.add_comp, convOne_comp]
    rfl
  rw [h1, ← hx, ← hy, ← hz, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    convMul_comp, convMul_comp, h]

/-- The law of a two-cocycle. -/
private theorem cocycle_law (hp : ∀ a b, p a = 0 → p b = 0 → a * b = 0) {θ θ' : H →ₗ[k] A'}
    (hθ' : toConv θ' * toConv θ = 1) {τ : H ⊗[k] H →ₗ[k] A'} (hτ : ∀ u, p (τ u) = 0)
    (hc : ∀ u x, Commute (τ u) x)
    (h : toConv (θ ∘ₗ (fstMap k H H).toLinearMap) * toConv (θ ∘ₗ (sndMap k H H).toLinearMap) =
        toConv (θ ∘ₗ (Bialgebra.mulCoalgHom k H).toLinearMap) * (1 + toConv τ)) (a b c : H) :
    counit (R := k) a • τ (b ⊗ₜ c) + τ (a ⊗ₜ (b * c)) =
      τ ((a * b) ⊗ₜ c) + counit (R := k) c • τ (a ⊗ₜ b) := by
  obtain ⟨f₁, hf₁⟩ : ∃ f, f = fstMap k (H ⊗[k] H) H := ⟨_, rfl⟩
  obtain ⟨f₂, hf₂⟩ : ∃ f, f = Coalgebra.TensorProduct.map (sndMap k H H) (CoalgHom.id k H) :=
    ⟨_, rfl⟩
  obtain ⟨f₃, hf₃⟩ : ∃ f,
    f = Coalgebra.TensorProduct.map (Bialgebra.mulCoalgHom k H) (CoalgHom.id k H) := ⟨_, rfl⟩
  obtain ⟨f₄, hf₄⟩ : ∃ f, f =
    (Coalgebra.TensorProduct.map (CoalgHom.id k H) (Bialgebra.mulCoalgHom k H)).comp
      (Coalgebra.TensorProduct.assoc k k H H H).toCoalgHom := ⟨_, rfl⟩
  have h₁ := conv_cocycle_comp h f₁ rfl rfl rfl
  have h₂ := conv_cocycle_comp h f₂
    (x := (sndMap k H H).toLinearMap ∘ₗ f₁.toLinearMap)
    (y := (sndMap k (H ⊗[k] H) H).toLinearMap)
    (TensorProduct.ext_threefold fun a b c ↦ by simp [hf₁, hf₂, fstMap_tmul, sndMap_tmul])
    (TensorProduct.ext_threefold fun a b c ↦ by simp [hf₂, sndMap_tmul, mul_comm]) rfl
  have h₃ := conv_cocycle_comp h f₃
    (x := (Bialgebra.mulCoalgHom k H).toLinearMap ∘ₗ f₁.toLinearMap)
    (y := (sndMap k (H ⊗[k] H) H).toLinearMap)
    (TensorProduct.ext_threefold fun a b c ↦ by simp [hf₁, hf₃, fstMap_tmul])
    (TensorProduct.ext_threefold fun a b c ↦ by simp [hf₃, sndMap_tmul, mul_comm]) rfl
  have h₄ := conv_cocycle_comp h f₄
    (x := (fstMap k H H).toLinearMap ∘ₗ f₁.toLinearMap)
    (y := (Bialgebra.mulCoalgHom k H).toLinearMap ∘ₗ f₂.toLinearMap)
    (z := (Bialgebra.mulCoalgHom k H).toLinearMap ∘ₗ f₃.toLinearMap)
    (TensorProduct.ext_threefold fun a b c ↦ by
      simp [hf₁, hf₄, fstMap_tmul, smul_smul, mul_comm])
    (TensorProduct.ext_threefold fun a b c ↦ by simp [hf₂, hf₄, sndMap_tmul])
    (TensorProduct.ext_threefold fun a b c ↦ by simp [hf₃, hf₄, mul_assoc])
  have hV : toConv (θ' ∘ₗ (Bialgebra.mulCoalgHom k H).toLinearMap ∘ₗ f₃.toLinearMap) *
      toConv (θ ∘ₗ (Bialgebra.mulCoalgHom k H).toLinearMap ∘ₗ f₃.toLinearMap) = 1 := by
    rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, convMul_comp, convMul_comp, hθ',
      convOne_comp, convOne_comp]
  have hZ : (1 + toConv (τ ∘ₗ f₁.toLinearMap)) * toConv (θ ∘ₗ (sndMap k (H ⊗[k] H) H).toLinearMap) =
      toConv (θ ∘ₗ (sndMap k (H ⊗[k] H) H).toLinearMap) * (1 + toConv (τ ∘ₗ f₁.toLinearMap)) := by
    rw [add_mul, mul_add, one_mul, mul_one, hf₁]
    refine congrArg _ (WithConv.ext (TensorProduct.ext' fun u c ↦ ?_))
    rw [conv_fst_snd, conv_snd_fst, hc u]
  have hT := calc (1 + toConv (τ ∘ₗ f₃.toLinearMap)) * (1 + toConv (τ ∘ₗ f₁.toLinearMap))
    _ = toConv (θ' ∘ₗ (Bialgebra.mulCoalgHom k H).toLinearMap ∘ₗ f₃.toLinearMap) *
        (toConv (θ ∘ₗ (fstMap k H H).toLinearMap ∘ₗ f₁.toLinearMap) *
          toConv (θ ∘ₗ (sndMap k H H).toLinearMap ∘ₗ f₁.toLinearMap) *
          toConv (θ ∘ₗ (sndMap k (H ⊗[k] H) H).toLinearMap)) := by
      rw [h₁, mul_assoc _ _ (toConv (θ ∘ₗ (sndMap k (H ⊗[k] H) H).toLinearMap)), hZ, ← mul_assoc _ _
        (1 + toConv (τ ∘ₗ f₁.toLinearMap)), h₃, ← mul_assoc, ← mul_assoc, hV, one_mul]
    _ = (1 + toConv (τ ∘ₗ f₄.toLinearMap)) * (1 + toConv (τ ∘ₗ f₂.toLinearMap)) := by
      rw [mul_assoc (toConv (θ ∘ₗ (fstMap k H H).toLinearMap ∘ₗ f₁.toLinearMap)), h₂,
        ← mul_assoc _ _ (1 + toConv (τ ∘ₗ f₂.toLinearMap)), h₄, ← mul_assoc, ← mul_assoc,
        hV, one_mul]
  have h₀ : ∀ f g : (H ⊗[k] H) ⊗[k] H →ₗc[k] H ⊗[k] H,
      (1 + toConv (τ ∘ₗ f.toLinearMap)) * (1 + toConv (τ ∘ₗ g.toLinearMap)) =
        1 + (toConv (τ ∘ₗ f.toLinearMap) + toConv (τ ∘ₗ g.toLinearMap)) := fun f g ↦ by
    rw [mul_add, mul_one, add_mul, one_mul, conv_eq_zero hp (fun c ↦ hτ (f c)) fun c ↦ hτ (g c),
      add_zero, add_assoc]
  rw [h₀, h₀, add_right_inj] at hT
  simpa [hf₁, hf₂, hf₃, hf₄, fstMap_tmul, sndMap_tmul, ← TensorProduct.smul_tmul', add_comm]
    using congr($hT ((a ⊗ₜ b) ⊗ₜ c)).symm

/-- A linear lift of an algebra map along an extension with square zero is multiplicative up to a
two-cocycle with central values. -/
theorem exists_cocycle (hπ : Function.Surjective π) (hp : ∀ a b, p a = 0 → p b = 0 → a * b = 0)
    {φ : H →ₐ[k] B} {θ : H →ₗ[k] A'} (hθ : ∀ h a, θ h * π a =
      ∑ i ∈ (ℛ k h).index, π (α ((ℛ k h).left i) a) * θ ((ℛ k h).right i))
    (hφ : ∀ h, p (θ h) = φ h) :
    ∃ τ : H →ₗ[k] H →ₗ[k] A', (∀ a b, p (τ a b) = 0) ∧ (∀ a b x, Commute (τ a b) x) ∧
      (∀ a b c, counit (R := k) a • τ b c + τ a (b * c) =
        τ (a * b) c + counit (R := k) c • τ a b) ∧
      ∀ a b, θ a * θ b = θ (a * b) + ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
        θ ((ℛ k a).left i * (ℛ k b).left j) * τ ((ℛ k a).right i) ((ℛ k b).right j) := by
  obtain ⟨τ, h₁, h₂, h₃⟩ := exists_conv_cocycle hπ hp hθ hφ
  obtain ⟨θ', -, h₄⟩ := exists_inverse_lift hp hφ
  refine ⟨TensorProduct.curry τ, fun a b ↦ h₁ _, fun a b ↦ h₂ _, fun a b c ↦
    cocycle_law hp h₄ h₁ h₂ h₃ a b c, fun a b ↦ ?_⟩
  have h := congr($h₃ (a ⊗ₜ b))
  rw [conv_fst_snd, mul_add, mul_one] at h
  exact h.trans (congrArg _ (conv_tmul _ τ a b))

/-- The correction term of a lift, as a bilinear map. -/
private def correction (θ : H →ₗ[k] A') (τ : H →ₗ[k] H →ₗ[k] A') :
    H ⊗[k] H →ₗ[k] H ⊗[k] H →ₗ[k] A' :=
  TensorProduct.curry (LinearMap.mul' k A' ∘ₗ
    TensorProduct.map (θ ∘ₗ LinearMap.mul' k H) (TensorProduct.lift τ) ∘ₗ
      (TensorProduct.tensorTensorTensorComm k H H H H).toLinearMap)

private theorem correction_tmul (θ : H →ₗ[k] A') (τ : H →ₗ[k] H →ₗ[k] A') (a b c d : H) :
    correction θ τ (a ⊗ₜ b) (c ⊗ₜ d) = θ (a * c) * τ b d := by
  simp [correction]

private theorem correction_comul (θ : H →ₗ[k] A') (τ : H →ₗ[k] H →ₗ[k] A') (a b : H) :
    correction θ τ (comul a) (comul b) = ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
      θ ((ℛ k a).left i * (ℛ k b).left j) * τ ((ℛ k a).right i) ((ℛ k b).right j) := by
  conv_lhs => rw [← (ℛ k a).eq, ← (ℛ k b).eq]
  simp only [map_sum, LinearMap.sum_apply, correction_tmul]
  exact Finset.sum_comm

private theorem correction_comul_mul {N : Submodule k A'} (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = 0)
    (θ : H →ₗ[k] A') {τ : H →ₗ[k] H →ₗ[k] A'} (hτ : ∀ a b, τ a b ∈ N) (a b : H) {n : A'}
    (hn : n ∈ N) : correction θ τ (comul a) (comul b) * n = 0 := by
  rw [correction_comul, Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [mul_assoc, hN _ (hτ _ _) _ hn, mul_zero]

/-- The multiplicativity of a corrected lift before the cochain is used. -/
private theorem mul_correction {θ : H →ₗ[k] A'} {N : Submodule k A'}
    (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = 0) (hNθ : ∀ a ∈ N, ∀ h, Commute a (θ h))
    {τ : H →ₗ[k] H →ₗ[k] A'} (hτ : ∀ a b, τ a b ∈ N)
    (hθτ : ∀ a b, θ a * θ b = θ (a * b) + correction θ τ (comul a) (comul b))
    {U : Type*} [Ring U] [Algebra k U] {ε : U →ₐ[k] k} {s : U →ₐ[k] H} {κ : U →ₗ[k] A'}
    (hκN : ∀ x, κ x ∈ N)
    (hκ : ∀ a b, κ (a * b) = ε a • κ b + ε b • κ a + τ (s a) (s b)) (z w : H ⊗[k] U) :
    LinearMap.mul' k A' (TensorProduct.map θ (Algebra.linearMap k A' ∘ₗ ε.toLinearMap + κ) z) *
      LinearMap.mul' k A' (TensorProduct.map θ (Algebra.linearMap k A' ∘ₗ ε.toLinearMap + κ) w) =
    LinearMap.mul' k A'
        (TensorProduct.map θ (Algebra.linearMap k A' ∘ₗ ε.toLinearMap + κ) (z * w)) +
      correction θ τ (comul (TensorProduct.rid k H (ε.toLinearMap.lTensor H z)))
        (comul (TensorProduct.rid k H (ε.toLinearMap.lTensor H w))) -
      correction θ τ (s.toLinearMap.lTensor H z) (s.toLinearMap.lTensor H w) := by
  induction z with
  | zero => simp
  | add z z' hz hz' =>
    simp only [map_add, add_mul, hz, hz', LinearMap.add_apply]
    abel
  | tmul h u =>
    induction w with
    | zero => simp
    | add w w' hw hw' =>
      simp only [map_add, mul_add, hw, hw']
      abel
    | tmul h' u' =>
      have h₁ : (algebraMap k A' (ε u) + κ u) * θ h' = θ h' * (algebraMap k A' (ε u) + κ u) := by
        rw [add_mul, mul_add, Algebra.commutes, hNθ _ (hκN u)]
      have h₂ : (algebraMap k A' (ε u) + κ u) * (algebraMap k A' (ε u') + κ u') =
          algebraMap k A' (ε (u * u')) + (κ (u * u') - τ (s u) (s u')) := by
        rw [hκ, add_mul, mul_add, mul_add, hN _ (hκN u) _ (hκN u'), map_mul, map_mul,
          Algebra.smul_def, Algebra.smul_def, Algebra.commutes (ε u') (κ u)]
        abel
      have h₃ : correction θ τ (comul h) (comul h') * (κ (u * u') - τ (s u) (s u')) = 0 :=
        correction_comul_mul hN θ hτ h h' (N.sub_mem (hκN _) (hτ _ _))
      simp only [_root_.TensorProduct.map_tmul, LinearMap.mul'_apply, LinearMap.add_apply,
        LinearMap.comp_apply, Algebra.linearMap_apply, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul,
        LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, LinearMap.smul_apply,
        correction_tmul]
      rw [mul_assoc, ← mul_assoc _ (θ h'), h₁, mul_assoc, h₂, ← mul_assoc, hθτ, add_mul,
        mul_add (correction _ _ _ _), h₃, mul_add, mul_sub, mul_add]
      rw [← Algebra.commutes (ε (u * u')) (correction _ _ _ _), ← Algebra.smul_def, smul_smul,
        mul_comm (ε u'), ← map_mul ε]
      abel

/-- Where the cocycle of a linear lift becomes a coboundary, the corrected lift is an algebra
map. -/
theorem exists_algHom_of_cochain {θ : H →ₗ[k] A'} (h1 : θ 1 = 1) {N : Submodule k A'}
    (hN : ∀ a ∈ N, ∀ b ∈ N, a * b = 0) (hNθ : ∀ a ∈ N, ∀ h, Commute a (θ h))
    {τ : H →ₗ[k] H →ₗ[k] A'} (hτ : ∀ a b, τ a b ∈ N) (hθτ : ∀ a b, θ a * θ b = θ (a * b) +
      ∑ i ∈ (ℛ k a).index, ∑ j ∈ (ℛ k b).index,
        θ ((ℛ k a).left i * (ℛ k b).left j) * τ ((ℛ k a).right i) ((ℛ k b).right j))
    {U : Type*} [Ring U] [Algebra k U] {Δ : U →ₐ[k] H ⊗[k] U} {ε : U →ₐ[k] k} {s : U →ₐ[k] H}
    (hΔ : ∀ x, s.toLinearMap.lTensor H (Δ x) = comul (s x))
    (hε : ∀ x, TensorProduct.rid k H (ε.toLinearMap.lTensor H (Δ x)) = s x) {κ : U →ₗ[k] A'}
    (hκN : ∀ x, κ x ∈ N)
    (hκ : ∀ a b, κ (a * b) = ε a • κ b + ε b • κ a + τ (s a) (s b)) :
    ∃ Θ : U →ₐ[k] A', ∀ x, Θ x = LinearMap.mul' k A'
      (TensorProduct.map θ (Algebra.linearMap k A' ∘ₗ ε.toLinearMap + κ) (Δ x)) := by
  simp only [← correction_comul] at hθτ
  have hτ1 : τ 1 1 = 0 := by
    have h := hθτ 1 1
    rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def, correction_tmul, mul_one, h1, mul_one,
      one_mul] at h
    exact left_eq_add.1 h
  have hκ1 : κ 1 = 0 := by
    have h := hκ 1 1
    rw [mul_one, map_one ε, map_one s, one_smul, hτ1, add_zero] at h
    exact left_eq_add.1 h
  refine ⟨AlgHom.ofLinearMap (LinearMap.mul' k A' ∘ₗ
    TensorProduct.map θ (Algebra.linearMap k A' ∘ₗ ε.toLinearMap + κ) ∘ₗ Δ.toLinearMap) ?_ ?_,
    fun x ↦ rfl⟩
  · simp [Algebra.TensorProduct.one_def, h1, hκ1]
  · intro x y
    have h := mul_correction hN hNθ hτ hθτ hκN hκ (Δ x) (Δ y)
    rw [hε, hε, hΔ, hΔ, add_sub_cancel_right, ← map_mul Δ] at h
    exact h.symm

end Hopf

end StatementNotions.Thickening
