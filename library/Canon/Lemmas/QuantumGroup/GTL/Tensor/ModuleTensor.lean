/-
The Drinfeld tensor product of finite-dimensional modules over a Yangian.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.Descend
import Canon.Lemmas.QuantumGroup.GTL.Tensor.DrinfeldModule
import Canon.Lemmas.QuantumGroup.GTL.Tensor.NonCongruent
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepSolution
import Mathlib.Algebra.Category.ModuleCat.Algebra

/-!
# Tensor products of modules

The tensor product of two finite-dimensional modules exists for generic `s`, has poles in those of
the first moved by `s` and those of the second, and is associative.

## Main results

* `QuantumGroup.GTL.exists_isDrinfeldTensor`
* `QuantumGroup.GTL.eventually_isDrinfeldTensor_assoc`
-/

noncomputable section

open CategoryTheory Filter Topology Finset
open scoped ModuleCat TensorProduct

namespace QuantumGroup.GTL

open Yangian

/-- Translates outside the integers are generic. -/
theorem eventually_forall_ne_intCast (a : ℂ) :
    ∀ᶠ s in codiscrete ℂ, ∀ n : ℤ, s + a ≠ n := by
  have h1 : ∀ t : ℝ, t ≤ 0 → (1 : ℂ) ≠ t := fun t ht e => by
    have : (1 : ℝ) = t := by exact_mod_cast e
    linarith
  filter_upwards [(tendsto_add_codiscrete a).eventually (stepSet_mem_codiscrete h1 {0}),
    ((tendsto_neg_codiscrete.comp (tendsto_add_codiscrete a))).eventually
      (stepSet_mem_codiscrete h1 {0})] with s hs hs' n hn
  rcases le_or_gt 0 n with hn0 | hn0
  · refine hs' n.toNat ?_
    rw [mem_singleton, Function.comp_apply, hn, ← Int.cast_natCast, Int.toNat_of_nonneg hn0]
    ring
  · refine hs (-n).toNat ?_
    rw [mem_singleton, hn, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast
    ring

/-- For generic `s` the union of a translate by `s` of a non-congruent set with another one is
non-congruent. -/
theorem eventually_isNonCongruent_union (P Q : Finset ℂ) (hP : Complex.IsNonCongruent (P : Set ℂ))
    (hQ : Complex.IsNonCongruent (Q : Set ℂ)) :
    ∀ᶠ s in codiscrete ℂ, Complex.IsNonCongruent ((P.image (· + s) ∪ Q : Finset ℂ) : Set ℂ) := by
  filter_upwards [(P ×ˢ Q).eventually_all.2 fun x _ => eventually_forall_ne_intCast (x.1 - x.2)]
    with s hs a ha b hb n hn
  simp only [coe_union, coe_image, Set.mem_union, Set.mem_image, mem_coe] at ha hb
  rcases ha with ⟨p, hp, rfl⟩ | ha <;> rcases hb with ⟨p', hp', rfl⟩ | hb
  · exact hP p hp p' hp' n (by linear_combination hn)
  · exact absurd (by linear_combination hn : s + (p - b) = (n : ℂ)) (hs (p, b) (mk_mem_product hp hb) n)
  · refine absurd (?_ : s + (p' - a) = ((-n : ℤ) : ℂ)) (hs (p', a) (mk_mem_product hp' ha) (-n))
    push_cast
    linear_combination -hn
  · exact hQ a ha b hb n hn

universe u

variable {I : Type u} [Fintype I] {C : CartanDatum I} {ħ : ℂ}

/-- Generic shifts separate the poles. -/
theorem eventually_isGenericShift (P Q : I → Finset ℂ) :
    ∀ᶠ s in codiscrete ℂ, IsGenericShift P Q s := by
  simp only [IsGenericShift, eventually_all, eventually_all_finset]
  intro i j p _
  filter_upwards [(Q j).eventually_all.2 fun q _ => eventually_forall_ne_intCast (p - q)]
    with s hs h
  exact hs _ h 0 (by push_cast; ring)

/-- An equivalence of spaces does not change the poles of a series of operators. -/
theorem isAdapted_of_conj {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (e : M ≃ₗ[ℂ] N) {c : ℕ → Module.End ℂ M} {d : ℕ → Module.End ℂ N}
    (h : ∀ r, d r = e.conjAlgEquiv ℂ (c r)) {P : Finset ℂ} {K : ℕ} (hc : IsAdapted c P K) :
    IsAdapted d P K := by
  rw [show d = fun r => (e.conjAlgEquiv ℂ).toLinearMap (c r) from funext h]
  exact hc.map _

universe v

/-- A finite-dimensional module has a bound for the poles of its currents in those of its
`ξ_i(u)`. -/
theorem exists_isPoleBound_xiPoles (hħ : ħ ≠ 0) (V : Type v) [AddCommGroup V] [Module ℂ V]
    [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V] :
    ∃ (P : I → Finset ℂ) (K : ℕ),
      IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) P K ∧
        ∀ i, (P i : Set ℂ) ⊆ xiPoles C ħ V i :=
  hasBoundIn_xiPoles hħ V

variable (C ħ) in
/-- The space `M` with the Yangian acting through `f`. -/
def yangianTwist {M : Type v} [AddCommGroup M] [Module ℂ M]
    (f : Yangian C ħ →ₐ[ℂ] Module.End ℂ M) : ModuleCat.{v} (Yangian C ħ) :=
  letI : Module (Yangian C ħ) M := Module.compHom M f.toRingHom
  ModuleCat.of (Yangian C ħ) M

/-- The identification of `M` with the space of `yangianTwist f`. -/
def yangianTwistEquiv {M : Type v} [AddCommGroup M] [Module ℂ M]
    (f : Yangian C ħ →ₐ[ℂ] Module.End ℂ M) : M ≃ₗ[ℂ] yangianTwist C ħ f where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r v := by
    change r • v = f (algebraMap ℂ (Yangian C ħ) r) v
    rw [f.commutes]
    rfl

variable {V W : ModuleCat.{v} (Yangian C ħ)} [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
  {P Q : I → Finset ℂ} {K : ℕ} {s : ℂ}

omit [Fintype I] in
/-- **The tensor product exists** for a generic shift at which the poles are disjoint. -/
theorem exists_isDrinfeldTensor (hħ : ħ ≠ 0)
    (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K)
    (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K)
    (hs : IsGenericShift P Q s)
    (hd : Disjoint ((· + s) '' poleSet C ħ V) (poleSet C ħ W)) :
    ∃ (U : ModuleCat.{v} (Yangian C ħ)) (e : V ⊗[ℂ] W ≃ₗ[ℂ] U), IsDrinfeldTensor C ħ s e :=
  ⟨yangianTwist C ħ (tensorAction hħ hV hW hs), yangianTwistEquiv _,
    (isDrinfeldTensor_iff hħ hV hW hs _).2 ⟨hd, fun _ _ => rfl⟩⟩

omit [Fintype I] in
/-- The tensor product is finite-dimensional with a bound for its poles. -/
theorem isPoleBound_of_isDrinfeldTensor (hħ : ħ ≠ 0)
    (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K)
    (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K)
    (hs : IsGenericShift P Q s) {U : ModuleCat.{v} (Yangian C ħ)} {e : V ⊗[ℂ] W ≃ₗ[ℂ] U}
    (he : IsDrinfeldTensor C ħ s e) :
    FiniteDimensional ℂ U ∧
      IsPoleBound (Algebra.lsmul ℂ ℂ U : Yangian C ħ →ₐ[ℂ] _)
        (fun i => (P i).image (· + s) ∪ Q i) K := by
  refine ⟨Module.Finite.equiv e, fun ε i => isAdapted_of_conj e (fun r => LinearMap.ext fun u => ?_)
    (isPoleBound_tensorHom hħ (isPoleBound_leftAction hV) (isPoleBound_rightAction hW)
      commute_leftAction_rightAction hs ε i)⟩
  have := ((isDrinfeldTensor_iff hħ hV hW hs e).1 he).2 (x C ħ ε i r) (e.symm u)
  simpa [LinearEquiv.conjAlgEquiv_apply, tensorAction, xSeq] using this

omit [Fintype I] in
/-- The poles of the `ξ_i(u)` of a tensor product. -/
theorem xiPoles_subset_of_isDrinfeldTensor (hħ : ħ ≠ 0)
    (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K)
    (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K)
    (hs : IsGenericShift P Q s) {U : ModuleCat.{v} (Yangian C ħ)} {e : V ⊗[ℂ] W ≃ₗ[ℂ] U}
    (he : IsDrinfeldTensor C ħ s e) (i : I) :
    xiPoles C ħ U i ⊆ ((P i).image (· + s) ∪ Q i : Finset ℂ) :=
  (RationalSeries.poles_const_smul hħ _).trans_subset
    ((isPoleBound_of_isDrinfeldTensor hħ hV hW hs he).2.xiSeq_adapted i).poles_subset

/-- Two modules have bounds of one order inside the poles of their `ξ_i(u)`. -/
theorem exists_isPoleBound_pair (hħ : ħ ≠ 0) (V W : ModuleCat.{v} (Yangian C ħ))
    [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] :
    ∃ (P Q : I → Finset ℂ) (K : ℕ),
      IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K ∧
      IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K ∧
      (∀ i, (P i : Set ℂ) ⊆ xiPoles C ħ V i) ∧ ∀ i, (Q i : Set ℂ) ⊆ xiPoles C ħ W i := by
  obtain ⟨P, K, hV, hP⟩ := exists_isPoleBound_xiPoles (C := C) (ħ := ħ) hħ V
  obtain ⟨Q, L, hW, hQ⟩ := exists_isPoleBound_xiPoles (C := C) (ħ := ħ) hħ W
  exact ⟨P, Q, max K L, fun s i => (hV s i).mono subset_rfl (le_max_left _ _),
    fun s i => (hW s i).mono subset_rfl (le_max_right _ _), hP, hQ⟩

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] [Fintype I] in
/-- Equal representations have equal tensor products. -/
theorem tensorHom_congr {R : Type*} [Ring R] [Algebra ℂ R] [FiniteDimensional ℂ R]
    (hħ : ħ ≠ 0) {ρ₁ ρ₂ ρ₁' ρ₂' : Yangian C ħ →ₐ[ℂ] R} {P' Q' : I → Finset ℂ} {K' : ℕ}
    (e₁ : ρ₁ = ρ₁') (e₂ : ρ₂ = ρ₂') (h₁ : IsPoleBound ρ₁ P K) (h₂ : IsPoleBound ρ₂ Q K)
    (hcomm : ∀ y z, Commute (ρ₁ y) (ρ₂ z)) (hs : IsGenericShift P Q s)
    (h₁' : IsPoleBound ρ₁' P' K') (h₂' : IsPoleBound ρ₂' Q' K')
    (hcomm' : ∀ y z, Commute (ρ₁' y) (ρ₂' z)) (hs' : IsGenericShift P' Q' s) :
    tensorHom hħ h₁ h₂ hcomm hs = tensorHom hħ h₁' h₂' hcomm' hs' := by
  subst e₁ e₂
  exact tensorHom_congr_poles hħ h₁ h₂ hcomm hs h₁' h₂' hs'

omit [Fintype I] in
/-- An algebra map out of the operators of a tensor product gives the tensor product of the two
composites. -/
theorem comp_lsmul_of_isDrinfeldTensor (hħ : ħ ≠ 0)
    (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) P K)
    (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) Q K)
    (hs : IsGenericShift P Q s) {A : ModuleCat.{v} (Yangian C ħ)} {e : V ⊗[ℂ] W ≃ₗ[ℂ] A}
    (he : IsDrinfeldTensor C ħ s e) {R : Type*} [Ring R] [Algebra ℂ R] [FiniteDimensional ℂ R]
    (ψ : Module.End ℂ (V ⊗[ℂ] W) →ₐ[ℂ] R) (φ : Module.End ℂ A →ₐ[ℂ] R)
    (hφ : ∀ x, φ (e.conjAlgEquiv ℂ x) = ψ x) :
    φ.comp (Algebra.lsmul ℂ ℂ A : Yangian C ħ →ₐ[ℂ] Module.End ℂ A) =
      tensorHom hħ ((isPoleBound_leftAction hV).comp ψ) ((isPoleBound_rightAction hW).comp ψ)
        (commute_comp ψ commute_leftAction_rightAction) hs := by
  rw [← tensorHom_natural hħ (isPoleBound_leftAction hV) (isPoleBound_rightAction hW)
    commute_leftAction_rightAction hs ψ]
  refine AlgHom.ext fun y => ?_
  rw [AlgHom.comp_apply, AlgHom.comp_apply, ← hφ]
  congr 1
  refine LinearMap.ext fun t => ?_
  have := ((isDrinfeldTensor_iff hħ hV hW hs e).1 he).2 y (e.symm t)
  simpa [LinearEquiv.conjAlgEquiv_apply, tensorAction] using this

/-- **The tensor product is associative.** -/
theorem eventually_isDrinfeldTensor_assoc (hħ : ħ ≠ 0) (U V W : ModuleCat.{v} (Yangian C ħ))
    [FiniteDimensional ℂ U] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] :
    ∀ᶠ s₁ in codiscrete ℂ, ∀ᶠ s₂ in codiscrete ℂ,
      ∀ (A B L R : ModuleCat.{v} (Yangian C ħ)) (t₁ : U ⊗[ℂ] V ≃ₗ[ℂ] A)
          (t₂ : V ⊗[ℂ] W ≃ₗ[ℂ] B) (l : A ⊗[ℂ] W ≃ₗ[ℂ] L) (r : U ⊗[ℂ] B ≃ₗ[ℂ] R),
        IsDrinfeldTensor C ħ s₁ t₁ → IsDrinfeldTensor C ħ s₂ t₂ → IsDrinfeldTensor C ħ s₂ l →
        IsDrinfeldTensor C ħ (s₁ + s₂) r → ∀ (a : Yangian C ħ) (x : (U ⊗[ℂ] V) ⊗[ℂ] W),
          r.symm (a • r (TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ U V W x))) =
            TensorProduct.map LinearMap.id t₂ (TensorProduct.assoc ℂ U V W
              ((TensorProduct.congr t₁ (LinearEquiv.refl ℂ W)).symm
                (l.symm (a • l (TensorProduct.map t₁ LinearMap.id x))))) := by
  obtain ⟨P, Q, K₁, hU₁, hV₁, -, -⟩ := exists_isPoleBound_pair hħ U V
  obtain ⟨S, K₂, hW₂, -⟩ := exists_isPoleBound_xiPoles (C := C) (ħ := ħ) hħ W
  set K := max K₁ K₂
  have hU : IsPoleBound (Algebra.lsmul ℂ ℂ U : Yangian C ħ →ₐ[ℂ] _) P K := fun b i =>
    (hU₁ b i).mono subset_rfl (le_max_left _ _)
  have hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) Q K := fun b i =>
    (hV₁ b i).mono subset_rfl (le_max_left _ _)
  have hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) S K := fun b i =>
    (hW₂ b i).mono subset_rfl (le_max_right _ _)
  filter_upwards [eventually_isGenericShift P Q] with s₁ hPQ
  filter_upwards [eventually_isGenericShift Q S,
    (tendsto_add_codiscrete s₁).eventually (eventually_isGenericShift P S)] with s₂ hQS hPS'
  have hPS : IsGenericShift P S (s₁ + s₂) := add_comm s₂ s₁ ▸ hPS'
  intro A B L R t₁ t₂ l r ht₁ ht₂ hl hr a x
  obtain ⟨hA, hAP⟩ := isPoleBound_of_isDrinfeldTensor hħ hU hV hPQ ht₁
  obtain ⟨hB, hBP⟩ := isPoleBound_of_isDrinfeldTensor hħ hV hW hQS ht₂
  -- the three actions on the triple product
  set ρ₁ : Yangian C ħ →ₐ[ℂ] Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W) :=
    (Module.End.rTensorAlgHom ℂ (U ⊗[ℂ] V) W).comp (leftAction C ħ (U : Type v) (V : Type v))
  set ρ₂ : Yangian C ħ →ₐ[ℂ] Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W) :=
    (Module.End.rTensorAlgHom ℂ (U ⊗[ℂ] V) W).comp (rightAction C ħ (U : Type v) (V : Type v))
  set ρ₃ : Yangian C ħ →ₐ[ℂ] Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W) :=
    (Module.End.lTensorAlgHom ℂ W (U ⊗[ℂ] V)).comp (Algebra.lsmul ℂ ℂ W)
  have h12 : ∀ y z, Commute (ρ₁ y) (ρ₂ z) := fun y z =>
    (commute_leftAction_rightAction y z).map (Module.End.rTensorAlgHom ℂ (U ⊗[ℂ] V) W)
  have h13 : ∀ y z, Commute (ρ₁ y) (ρ₃ z) := fun y z =>
    (LinearMap.rTensor_comp_lTensor _ _ _).trans (LinearMap.lTensor_comp_rTensor _ _ _).symm
  have h23 : ∀ y z, Commute (ρ₂ y) (ρ₃ z) := fun y z =>
    (LinearMap.rTensor_comp_lTensor _ _ _).trans (LinearMap.lTensor_comp_rTensor _ _ _).symm
  have k1 := (isPoleBound_leftAction (W := V) hU).comp
    (B := Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W)) (Module.End.rTensorAlgHom ℂ (U ⊗[ℂ] V) W)
  have k2 := (isPoleBound_rightAction (V := U) hV).comp
    (B := Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W)) (Module.End.rTensorAlgHom ℂ (U ⊗[ℂ] V) W)
  have k3 := hW.comp (B := Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W))
    (Module.End.lTensorAlgHom ℂ W (U ⊗[ℂ] V))
  -- the left tensor product
  set eA := TensorProduct.congr t₁ (LinearEquiv.refl ℂ W)
  set φA := (eA.symm.conjAlgEquiv ℂ).toAlgHom
  have hA₁ : φA.comp (leftAction C ħ A W) = tensorHom hħ k1 k2 h12 hPQ :=
    comp_lsmul_of_isDrinfeldTensor hħ hU hV hPQ ht₁
      (R := Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W)) (Module.End.rTensorAlgHom ℂ (U ⊗[ℂ] V) W)
      (φA.comp (Module.End.rTensorAlgHom ℂ A W)) fun z => TensorProduct.ext' fun t w => by
        simp [φA, eA, LinearEquiv.conjAlgEquiv_apply, TensorProduct.liftAux_tmul]
  have hA₂ : φA.comp (rightAction C ħ A W) = ρ₃ :=
    AlgHom.ext fun y => TensorProduct.ext' fun t w => by simp [φA, eA, ρ₃, rightAction, TensorProduct.liftAux_tmul]
  -- the right tensor product
  set eB := (TensorProduct.assoc ℂ U V W).trans (TensorProduct.congr (LinearEquiv.refl ℂ U) t₂)
  set φB := (eB.symm.conjAlgEquiv ℂ).toAlgHom
  set ψ : Module.End ℂ (V ⊗[ℂ] W) →ₐ[ℂ] Module.End ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W) :=
    ((TensorProduct.assoc ℂ U V W).symm.conjAlgEquiv ℂ).toAlgHom.comp
      (Module.End.lTensorAlgHom ℂ (V ⊗[ℂ] W) U)
  have hψ₁ : ψ.comp (leftAction C ħ V W) = ρ₂ :=
    AlgHom.ext fun y => TensorProduct.ext_threefold fun u v w => by
      simp [ψ, ρ₂, leftAction, rightAction, TensorProduct.liftAux_tmul]
  have hψ₂ : ψ.comp (rightAction C ħ V W) = ρ₃ :=
    AlgHom.ext fun y => TensorProduct.ext_threefold fun u v w => by simp [ψ, ρ₃, rightAction, TensorProduct.liftAux_tmul]
  have hB₁ : φB.comp (leftAction C ħ U B) = ρ₁ :=
    AlgHom.ext fun y => TensorProduct.ext_threefold fun u v w => by
      simp [φB, eB, ρ₁, leftAction, TensorProduct.liftAux_tmul]
  have hB₂ : φB.comp (rightAction C ħ U B) = tensorHom hħ k2 k3 h23 hQS :=
    (comp_lsmul_of_isDrinfeldTensor hħ hV hW hQS ht₂ ψ (φB.comp (Module.End.lTensorAlgHom ℂ B U)) fun z =>
      TensorProduct.ext_threefold fun u v w => by
        simp [φB, eB, ψ, LinearEquiv.conjAlgEquiv_apply, TensorProduct.liftAux_tmul]).trans
      (tensorHom_congr hħ hψ₁ hψ₂ _ _ _ _ k2 k3 h23 hQS)
  have hL := ((isDrinfeldTensor_iff hħ hAP hW (hPS.union_left hQS) l).1 hl).2 a
  have hR := ((isDrinfeldTensor_iff hħ hU hBP (hPQ.union_right hPS) r).1 hr).2 a
  have key : φA (tensorAction hħ hAP hW (hPS.union_left hQS) a) =
      φB (tensorAction hħ hU hBP (hPQ.union_right hPS) a) := by
    refine (DFunLike.congr_fun ((tensorHom_natural hħ (isPoleBound_leftAction hAP)
      (isPoleBound_rightAction hW) commute_leftAction_rightAction (hPS.union_left hQS) φA).trans
      ((tensorHom_congr hħ hA₁ hA₂ _ _ _ _ (isPoleBound_tensorHom hħ k1 k2 h12 hPQ) k3
        (fun y z => (commute_tensorHom hħ k1 k2 h12 hPQ (fun x => (h13 x z).symm)
          (fun x => (h23 x z).symm) y).symm) (hPS.union_left hQS)).trans
        (tensorHom_assoc hħ k1 k2 k3 h12 h23 h13 hPQ hQS hPS))) a).trans
      (DFunLike.congr_fun ((tensorHom_natural hħ (isPoleBound_leftAction hU)
        (isPoleBound_rightAction hBP) commute_leftAction_rightAction (hPQ.union_right hPS)
        φB).trans (tensorHom_congr hħ hB₁ hB₂ _ _ _ _ k1 (isPoleBound_tensorHom hħ k2 k3 h23 hQS)
          (fun y z => commute_tensorHom hħ k2 k3 h23 hQS (fun x => h12 y x) (fun x => h13 y x) z)
          (hPQ.union_right hPS))) a).symm
  have hx : eA.symm (tensorAction hħ hAP hW (hPS.union_left hQS) a (eA x)) =
      eB.symm (tensorAction hħ hU hBP (hPQ.union_right hPS) a (eB x)) :=
    LinearMap.congr_fun key x
  change r.symm (a • r (eB x)) = eB (eA.symm (l.symm (a • l (eA x))))
  rw [hR, hL, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hx,
    LinearEquiv.apply_symm_apply]

end QuantumGroup.GTL
