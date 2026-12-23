/-
Admissible shifts next to a tensor product.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TensorShift
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TriplePair
import Canon.Lemmas.QuantumGroup.GTL.Tensor.TwistTensor

/-!
# Admissible shifts next to a tensor product

For `B = V ⊗_{s₂} W` the shift `s₁ + s₂` is admissible for `U` and `B` when `s₁` is for `U` and
`V` and `s₁ + s₂` for `U` and `W`: the series of `B` is the product of those of `V`, moved by `s₂`,
and `W`, and the exceptional sets of the two pairs give one of the step of `U` and `B`.

## Main results

* `QuantumGroup.GTL.eventually_exists_isTensorShift_right`
-/

noncomputable section

open CategoryTheory Filter Topology Finset
open scoped Matrix.Norms.Operator ModuleCat TensorProduct

namespace QuantumGroup.GTL

open Yangian

universe u v

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ}

section Units

variable {R R' : Type*} [NormedRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R]
  [NormedRing R'] [NormedAlgebra ℂ R'] {π : RepPair C ħ R} {P : Bool → I → Finset ℂ} {K : ℕ}
  {b : Bool} {i : I} {y : ℂ}

/-- A unit value of `ξ_i(u)` stays one in the image of the pair. -/
theorem RepPair.isUnit_xiVal_map (φ : R →ₐ[ℂ] R') (hy : IsUnit (π.xiPair P K b i y)) :
    IsUnit (xiVal ((π.map φ).rep b) (P b) K i y) := by
  have := (hy.map π.cartan.val).map φ
  rwa [Subalgebra.coe_val, RepPair.coe_xiPair, map_xiVal] at this

/-- A unit value of `ξ_i(u)` in an isomorphic algebra is one of the pair. -/
theorem RepPair.isUnit_xiPair_of_equiv (e : R ≃ₐ[ℂ] R')
    (hy : IsUnit (xiVal ((π.map e.toAlgHom).rep b) (P b) K i y)) :
    IsUnit (π.xiPair P K b i y) := by
  rw [← RepPair.isUnit_coe_iff, RepPair.coe_xiPair]
  have := hy.map e.symm
  rw [show (π.map e.toAlgHom).rep b = e.toAlgHom.comp (π.rep b) from rfl, ← map_xiVal,
    AlgEquiv.coe_toAlgHom, e.symm_apply_apply] at this
  exact this

end Units

variable [Fintype I] {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {σ : Bool}
  {U V W B : ModuleCat.{v} (Yangian C ħ)} [FiniteDimensional ℂ U] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] [FiniteDimensional ℂ B] {P Q S : I → Finset ℂ} {K : ℕ} {s₁ s₂ : ℂ}

omit [Fintype I] in
/-- **A slot shift next to a tensor product.** -/
theorem isSlotShift_tensor_right (hħ : ħ ≠ 0)
    (hU : IsPoleBound (Algebra.lsmul ℂ ℂ U : Yangian C ħ →ₐ[ℂ] _) P K)
    (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) Q K)
    (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) S K)
    (hQS : IsGenericShift Q S s₂)
    (h₁₂ : (RepPair.ofModules C ħ U V).IsSlotShift (fun b => if b then P else Q) K s₁)
    (h₁₃ : (RepPair.ofModules C ħ U W).IsSlotShift (fun b => if b then P else S) K (s₁ + s₂))
    {t₂ : V ⊗[ℂ] W ≃ₗ[ℂ] B} (ht : IsDrinfeldTensor C ħ s₂ t₂) :
    (RepPair.ofModules C ħ U B).IsSlotShift
      (fun b => if b then P else fun i => (Q i).image (· + s₂) ∪ S i) K (s₁ + s₂) := by
  intro b i p hp n
  cases b with
  | true =>
    obtain ⟨hnQ, huQ⟩ := h₁₂ true i p hp n
    obtain ⟨hnS, huS⟩ := h₁₃ true i p hp n
    have e : p + slotDir true * s₁ + n = p + slotDir true * (s₁ + s₂) + n - s₂ := by
      simp only [slotDir, if_true]
      ring
    rw [e] at hnQ huQ
    refine ⟨fun hm => ?_, RepPair.isUnit_xiPair_of_equiv (rightEquiv U t₂) ?_⟩
    · rcases mem_union.1 hm with hm | hm
      · obtain ⟨q, hq, hqe⟩ := mem_image.1 hm
        exact hnQ (by rw [← hqe, add_sub_cancel_right]; exact hq)
      · exact hnS hm
    · change IsUnit (xiVal ((rightPair U t₂).rep false) (fun i => (Q i).image (· + s₂) ∪ S i) K i _)
      have k₂ : IsPoleBound ((pair₁₂ U V W).rep false) Q K :=
        (isPoleBound_ofModules (P := fun b => if b then P else Q) hU hV false).comp _
      have k₃ : IsPoleBound ((pair₁₃ U V W).rep false) S K :=
        (isPoleBound_ofModules (P := fun b => if b then P else S) hU hW false).comp _
      rw [rightPair_rep_false hħ hV hW hQS ht k₂ k₃]
      refine (congrArg IsUnit
        (xiVal_tensorHom hħ k₂ k₃ commute_pair₁₂_pair₁₃ hQS i hnQ hnS)).mpr ?_
      rw [pair₁₂, pair₁₃]
      exact (RepPair.isUnit_xiVal_map (P := fun b => if b then P else Q) (b := false) _ huQ).mul
        (RepPair.isUnit_xiVal_map (P := fun b => if b then P else S) (b := false) _ huS)
  | false =>
    suffices h : p + slotDir false * (s₁ + s₂) + n ∉ P i ∧
        IsUnit (xiVal ((pair₁₂ U V W).rep true) P K i (p + slotDir false * (s₁ + s₂) + n)) by
      rw [← rightPair_rep_true t₂] at h
      exact ⟨h.1, RepPair.isUnit_xiPair_of_equiv (P := fun b =>
        if b then P else fun i => (Q i).image (· + s₂) ∪ S i) (b := true) (rightEquiv U t₂) h.2⟩
    rcases mem_union.1 hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := mem_image.1 hp
      obtain ⟨h₁, h₂⟩ := h₁₂ false i q hq n
      have e : q + slotDir false * s₁ + n = q + s₂ + slotDir false * (s₁ + s₂) + n := by
        simp only [slotDir, Bool.false_eq_true, if_false]
        ring
      rw [e] at h₁ h₂
      rw [pair₁₂]
      exact ⟨h₁, RepPair.isUnit_xiVal_map (P := fun b => if b then P else Q) (b := true) _ h₂⟩
    · obtain ⟨h₁, h₂⟩ := h₁₃ false i p hp n
      rw [pair₁₂_rep_true, pair₁₃]
      exact ⟨h₁, RepPair.isUnit_xiVal_map (P := fun b => if b then P else S) (b := true) _ h₂⟩

/-- **An exceptional set of the step next to a tensor product.** -/
theorem exists_regStepSet_tensor_right (hħ : ħ ≠ 0)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (hU : IsPoleBound (Algebra.lsmul ℂ ℂ U : Yangian C ħ →ₐ[ℂ] _) P K)
    (hV : IsPoleBound (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] _) Q K)
    (hW : IsPoleBound (Algebra.lsmul ℂ ℂ W : Yangian C ħ →ₐ[ℂ] _) S K)
    (hQS : IsGenericShift Q S s₂) {F₁₂ F₁₃ : Finset ℂ}
    (hF₁₂ : IsStep ((RepPair.ofModules C ħ U V).step l c σ)
      ((RepPair.ofModules C ħ U V).stepVal l c σ)
      (sgn σ • (RepPair.ofModules C ħ U V).stepLog l c 2) F₁₂)
    (hF₁₃ : IsStep ((RepPair.ofModules C ħ U W).step l c σ)
      ((RepPair.ofModules C ħ U W).stepVal l c σ)
      (sgn σ • (RepPair.ofModules C ħ U W).stepLog l c 2) F₁₃)
    (hs₁ : s₁ ∈ regStepSet F₁₂ (stepShift ħ l σ))
    (hs : s₁ + s₂ ∈ regStepSet F₁₃ (stepShift ħ l σ))
    {t₂ : V ⊗[ℂ] W ≃ₗ[ℂ] B} (ht : IsDrinfeldTensor C ħ s₂ t₂) :
    ∃ F : Finset ℂ, IsStep ((RepPair.ofModules C ħ U B).step l c σ)
        ((RepPair.ofModules C ħ U B).stepVal l c σ)
        (sgn σ • (RepPair.ofModules C ħ U B).stepLog l c 2) F ∧
      s₁ + s₂ ∈ regStepSet F (stepShift ħ l σ) := by
  have h₁₂ := isPoleBound_ofModules (P := fun b => if b then P else Q) hU hV
  have h₁₃ := isPoleBound_ofModules (P := fun b => if b then P else S) hU hW
  obtain ⟨PB, KB, hB⟩ := RepPair.exists_isPoleBound_ofModules C ħ U B
  have k₁₂ : ∀ b, IsPoleBound ((pair₁₂ U V W).rep b) (if b then P else Q) K :=
    fun b => (h₁₂ b).comp _
  have k₁₃ : ∀ b, IsPoleBound ((pair₁₃ U V W).rep b) (if b then P else S) K :=
    fun b => (h₁₃ b).comp _
  have k₂ : IsPoleBound ((pair₁₂ U V W).rep false) Q K := k₁₂ false
  have k₃ : IsPoleBound ((pair₁₃ U V W).rep false) S K := k₁₃ false
  have kB : ∀ b, IsPoleBound ((rightPair U t₂).rep b) (PB b) KB := fun b => (hB b).comp _
  have g₁₂ : IsStep ((pair₁₂ U V W).step l c σ) ((pair₁₂ U V W).stepVal l c σ)
      (sgn σ • (pair₁₂ U V W).stepLog l c 2) F₁₂ :=
    RepPair.isStep_map h₁₂ _ (fun _ => rfl) hF₁₂
  have g₁₃ : IsStep ((pair₁₃ U V W).step l c σ) ((pair₁₃ U V W).stepVal l c σ)
      (sgn σ • (pair₁₃ U V W).stepLog l c 2) F₁₃ :=
    RepPair.isStep_map h₁₃ _ (fun _ => rfl) hF₁₃
  obtain ⟨hG, -⟩ := RepPair.twistElt_tensor_right (π := rightPair U t₂) (π₁ := pair₁₂ U V W)
    (π₂ := pair₁₃ U V W) (rightPair_rep_true t₂).symm
    ((pair₁₂_rep_true U V W).symm.trans (rightPair_rep_true t₂).symm) commute_pair₁₂_pair₁₃
    (t := s₂) (fun i => (congrArg (fun ρ => xiSeq ρ i)
      (rightPair_rep_false hħ hV hW hQS ht k₂ k₃)).trans
      (congrFun (tensorHom_xi hħ k₂ k₃ commute_pair₁₂_pair₁₃ hQS) i))
    kB k₁₂ k₁₃ hω g₁₂ g₁₃
  refine ⟨_, RepPair.isStep_map kB (rightEquiv U t₂).symm.toAlgHom
    (fun _ => AlgHom.ext fun _ => (rightEquiv U t₂).symm_apply_apply _) hG, fun n m hm => ?_⟩
  rcases mem_union.1 hm with hm | hm
  · obtain ⟨p, hp, e⟩ := mem_image.1 hm
    refine hs₁ n m (?_ : s₁ + ((m : ℂ) + 1) + n * stepShift ħ l σ ∈ F₁₂)
    rwa [show s₁ + ((m : ℂ) + 1) + n * stepShift ħ l σ = p by linear_combination -e]
  · exact hs n m hm

variable (U V W) in
/-- **Almost every pair of shifts is admissible for `U` and `V ⊗_{s₂} W`.** -/
theorem eventually_exists_isTensorShift_right (hħ : ħ ≠ 0)
    (hω : ∀ t : ℝ, t ≤ 0 → stepShift ħ l σ ≠ t)
    (hU : ∀ i, Complex.IsNonCongruent (xiPoles C ħ U i))
    (hV : ∀ i, Complex.IsNonCongruent (xiPoles C ħ V i))
    (hW : ∀ i, Complex.IsNonCongruent (xiPoles C ħ W i)) :
    ∀ᶠ s₁ in codiscrete ℂ, ∀ᶠ s₂ in codiscrete ℂ,
      ∀ (B : ModuleCat.{v} (Yangian C ħ)) [FiniteDimensional ℂ B] (t₂ : V ⊗[ℂ] W ≃ₗ[ℂ] B),
        IsDrinfeldTensor C ħ s₂ t₂ → ∃ P K, IsTensorShift C ħ l c σ U B P K (s₁ + s₂) := by
  obtain ⟨P, Q, S, K, hbU, hbV, hbW, hP, hQ, hS⟩ := exists_isPoleBound_triple U V W hħ
  have hPn := fun i => isNonCongruent_mono (hU i) (hP i)
  have hQn := fun i => isNonCongruent_mono (hV i) (hQ i)
  have hSn := fun i => isNonCongruent_mono (hW i) (hS i)
  have h₁₃ : ∀ᶠ s in codiscrete ℂ,
      IsTensorShift C ħ l c σ U W (fun b => if b then P else S) K s :=
    eventually_isTensorShift hω hbU hbW fun b i => by cases b; exacts [hSn i, hPn i]
  filter_upwards [eventually_isTensorShift (C := C) (V := U) (W := V) (c := c)
    (P := fun b => if b then P else Q) hω hbU hbV fun b i => by cases b; exacts [hQn i, hPn i]]
    with s₁ hs₁
  filter_upwards [eventually_isGenericShift Q S, (tendsto_add_codiscrete s₁).eventually h₁₃,
    eventually_all.2 fun i => eventually_isNonCongruent_union ((P i).image (· + s₁) ∪ Q i) (S i)
      (hs₁.nonCongruent i) (hSn i)] with s₂ hQS hs₁₃ hnc
  rw [add_comm s₂ s₁] at hs₁₃
  intro B _ t₂ ht
  obtain ⟨-, hbB⟩ := isPoleBound_of_isDrinfeldTensor hħ hbV hbW hQS ht
  obtain ⟨F₁₂, hF₁₂, hm₁⟩ := hs₁.regular
  obtain ⟨F₁₃, hF₁₃, hm⟩ := hs₁₃.regular
  refine ⟨fun b => if b then P else fun i => (Q i).image (· + s₂) ∪ S i, K, hbU, hbB,
    hs₁.genericShift.union_right hs₁₃.genericShift, fun i => ?_,
    isSlotShift_tensor_right hħ hbU hbV hbW hQS hs₁.slotShift hs₁₃.slotShift ht,
    exists_regStepSet_tensor_right hħ hω hbU hbV hbW hQS hF₁₂ hF₁₃ hm₁ hm ht⟩
  have := hnc i
  simp only [image_union, image_image, Function.comp_def, add_assoc, union_assoc] at this
  simpa only [if_true, Bool.false_eq_true, if_false] using this

end QuantumGroup.GTL

end
