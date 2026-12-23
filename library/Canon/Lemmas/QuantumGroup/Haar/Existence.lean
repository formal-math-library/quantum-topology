/-
The Haar state of a comultiplication with the two cancellation properties.
-/
import Canon.Lemmas.QuantumGroup.Haar.Convolution

/-!
# Existence and uniqueness of the Haar state

Let `Δ : A → A ⊗ A` be a comultiplication whose coefficients are dense and for which the spans of
`(x ⊗ 1) Δ y` and `(1 ⊗ x) Δ y` are dense. Then one state `h` satisfies
`(id ⊗ h) Δ a = h a • 1 = (h ⊗ id) Δ a`, and it is the only state with either of these properties.

The proof is Van Daele's: a Cesàro limit gives a state fixed by one state `ω`, a Cauchy–Schwarz
argument passes from a mean of states to each of them, and compactness does the rest.

## Main results

* `QuantumHaar.exists_haar`: the invariant state.
* `QuantumHaar.eq_of_invariant`: uniqueness.
-/

noncomputable section

open CStarAlgebra CStarMinTensor Filter Topology
open scoped ComplexOrder

universe u

namespace QuantumHaar

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- A state is fixed by `ω` when its two convolutions with `ω` give it back. -/
def IsFixed (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (ω h : StrongDual ℂ A) : Prop :=
  (∀ a, h (rightConv Δ ω a) = h a) ∧ ∀ a, h (leftConv Δ ω a) = h a

variable {ω h : StrongDual ℂ A}

/-- A state fixed by a state `ω` absorbs `ω` on the right under convolution. -/
theorem IsFixed.conv_right (hf : IsFixed Δ ω h) (hh : IsState h.toLinearMap)
    (hω : IsState ω.toLinearMap) :
    conv Δ h ω = h :=
  ContinuousLinearMap.ext fun a => (conv_apply' hh hω a).trans (hf.1 a)

/-- A functional fixed by `ω` absorbs `ω` on the left under convolution. -/
theorem IsFixed.conv_left (hf : IsFixed Δ ω h) : conv Δ ω h = h :=
  ContinuousLinearMap.ext hf.2

/-- The convolution powers of a functional, starting with the first. -/
def convPow (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A) (ω : StrongDual ℂ A) : ℕ → StrongDual ℂ A
  | 0 => ω
  | n + 1 => conv Δ ω (convPow Δ ω n)

/-- Convolution powers of a state are states. -/
theorem isState_convPow (hω : IsState ω.toLinearMap) : ∀ n, IsState (convPow Δ ω n).toLinearMap
  | 0 => hω
  | n + 1 => isState_conv hω (isState_convPow hω n)

/-- A convolution power followed by one more factor on the right is the next power. -/
theorem convPow_succ' (hd : Dense (coeffSpan Δ : Set A)) (hω : IsState ω.toLinearMap) :
    ∀ n, conv Δ (convPow Δ ω n) ω = convPow Δ ω (n + 1)
  | 0 => rfl
  | n + 1 => by
    rw [convPow, conv_assoc hd hω (isState_convPow hω n) hω, convPow_succ' hd hω n]
    rfl

/-- For every state `ω` some state is fixed by `ω`. -/
theorem exists_isFixed (hd : Dense (coeffSpan Δ : Set A)) (hω : IsState ω.toLinearMap) :
    ∃ h, IsState h.toLinearMap ∧ IsFixed Δ ω h := by
  set avg : ℕ → WeakDual ℂ A := fun n => StrongDual.toWeakDual
    (((Finset.range (n + 1)).card : ℂ)⁻¹ • ∑ k ∈ Finset.range (n + 1), convPow Δ ω k) with havg
  have hst : ∀ n, IsState (WeakDual.toStrongDual (avg n)).toLinearMap := fun n =>
    IsState.average (Finset.nonempty_range_add_one) fun k _ => isState_convPow hω k
  have heval : ∀ n b, avg n b =
      ((n : ℂ) + 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), convPow Δ ω k b := by
    intro n b
    simp only [havg, StrongDual.toWeakDual_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      Finset.card_range, Nat.cast_add, Nat.cast_one, smul_eq_mul]
  obtain ⟨h, hh, hclu⟩ := (isCompact_states (A := A)).exists_mapClusterPt (f := atTop) (u := avg)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hst)))
  have key : ∀ b b' : A, (∀ k, convPow Δ ω k b' = convPow Δ ω (k + 1) b) → h b' = h b := by
    intro b b' hb
    have hlim : Tendsto (fun n => avg n b' - avg n b) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => 2 * ‖b‖ / ((n : ℝ) + 1)) (fun n => ?_) ?_
      · rw [heval, heval, ← mul_sub, ← Finset.sum_sub_distrib]
        simp only [hb]
        rw [Finset.sum_range_sub fun k => convPow Δ ω k b, norm_mul, norm_inv,
          ← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one, ← div_eq_inv_mul]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        refine (norm_sub_le _ _).trans ?_
        linarith [(isState_convPow (Δ := Δ) hω (n + 1)).norm_le,
          (convPow Δ ω (n + 1)).le_of_opNorm_le (isState_convPow (Δ := Δ) hω (n + 1)).norm_le b,
          (convPow Δ ω 0).le_of_opNorm_le (isState_convPow (Δ := Δ) hω 0).norm_le b]
      · exact Tendsto.div_atTop tendsto_const_nhds
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have h' : MapClusterPt (h b' - h b) atTop fun n => avg n b' - avg n b :=
      hclu.continuousAt_comp
        ((WeakDual.eval_continuous b').sub (WeakDual.eval_continuous b)).continuousAt
    exact sub_eq_zero.1 (eq_of_nhds_neBot (h'.clusterPt.neBot.mono (inf_le_inf_left _ hlim)))
  refine ⟨WeakDual.toStrongDual h, hh, fun a => key a _ fun k => ?_, fun a => key a _ fun k => rfl⟩
  rw [← convPow_succ' hd hω k, conv_apply' (isState_convPow hω k) hω]

/-- A state fixed by the mean of states is fixed by each of them. -/
theorem IsFixed.of_average (hd : Dense (coeffSpan Δ : Set A))
    (hL : Dense (Submodule.span ℂ (Set.range fun p : A × A => inl A A p.1 * Δ p.2) :
      Set (CStarMinTensor A A)))
    (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => inr A A p.1 * Δ p.2) :
      Set (CStarMinTensor A A)))
    {ι : Type*} {s : Finset ι} {ψ : ι → StrongDual ℂ A} (hψ : ∀ i ∈ s, IsState (ψ i).toLinearMap)
    (hh : IsState h.toLinearMap)
    (hf : IsFixed Δ ((s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i) h) {i : ι} (hi : i ∈ s) :
    IsFixed Δ (ψ i) h := by
  have hs : s.Nonempty := ⟨i, hi⟩
  set ω := (s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i
  have hω : IsState ω.toLinearMap := IsState.average hs hψ
  have hnull : ∀ P : StrongDual ℂ A → StrongDual ℂ (CStarMinTensor A A),
      (∀ z, P ω z = (s.card : ℂ)⁻¹ * ∑ j ∈ s, P (ψ j) z) →
      (∀ j ∈ s, IsState (P (ψ j)).toLinearMap) →
      ∀ z, P ω (star z * z) = 0 → P (ψ i) (star z * z) = 0 := by
    intro P hP hst z hz
    rw [hP] at hz
    have := (mul_eq_zero.1 hz).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.2 hs.card_pos.ne'))
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j hj => (hst j hj).nonneg z).1 this i hi
  have hi' := hψ i hi
  have hω1 : ω 1 = 1 := hω.map_one
  constructor
  · -- `h * ψ i = h`, through `b = (h ⊗ id) Δ a` and `c = Δ b - 1 ⊗ b`
    suffices hp : prodState (conv Δ h (ψ i)) h = prodState h h by
      intro a
      rw [← conv_apply' hh hi']
      have := congrArg (fun F => F (tmul a 1)) hp
      simpa [prodState_tmul (isState_conv hh hi'), prodState_tmul hh, hh.map_one] using this
    refine ContinuousLinearMap.ext_on hR ?_
    rintro _ ⟨⟨x, a⟩, rfl⟩
    set b := leftConv Δ h a with hb
    have hfix : leftConv Δ ω b = b := by rw [hb, leftConv_leftConv hd hh hω, hf.conv_right hh hω]
    have hzero : prodState ω h (star (Δ b - tmul 1 b) * (Δ b - tmul 1 b)) = 0 := by
      rw [star_sub, star_tmul, star_one, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub,
        prodState_apply, prodState_apply, prodState_apply, prodState_apply,
        leftSlice_mul_inr hω, leftSlice_inr_mul hω, tmul_mul_tmul, one_mul, leftSlice_tmul hω,
        hω1, one_smul, leftSlice_star hω, ← StarHomClass.map_star Δ, ← map_mul]
      simp only [← comulCLM_apply, show ∀ y, leftSlice ω (comulCLM Δ y) = leftConv Δ ω y from
        fun _ => rfl, hf.2, hfix, sub_self]
    have h1 := (isState_prodState hi' hh).mul_eq_zero
      (hnull (fun φ => prodState φ h) (fun z => ?_) (fun j hj => isState_prodState (hψ j hj) hh) _
        hzero) (tmul 1 x)
    · rw [mul_sub, map_sub, sub_eq_zero, tmul_mul_tmul, one_mul, prodState_apply, prodState_apply,
        leftSlice_inr_mul hi', leftSlice_tmul hi', hi'.map_one, one_smul] at h1
      change h (x * leftConv Δ (ψ i) b) = h (x * b) at h1
      rw [hb, leftConv_leftConv hd hh hi'] at h1
      simp only [inr_apply, prodState_apply, leftSlice_inr_mul hh,
        leftSlice_inr_mul (isState_conv hh hi')]
      exact h1
    · simp only [prodState_eq_comp_rightSlice hω hh, ω, smul_apply, FunLike.coe_sum,
        Finset.sum_apply, smul_eq_mul]
      exact congrArg _ (Finset.sum_congr rfl fun j hj =>
        (prodState_eq_comp_rightSlice (hψ j hj) hh z).symm)
  · -- `ψ i * h = h`, through `b = (id ⊗ h) Δ a` and `c = Δ b - b ⊗ 1`
    suffices hp : prodState h (conv Δ (ψ i) h) = prodState h h by
      intro a
      have := congrArg (fun F => F (tmul 1 a)) hp
      simpa [prodState_tmul hh, hh.map_one, conv_apply] using this
    refine ContinuousLinearMap.ext_on hL ?_
    rintro _ ⟨⟨x, a⟩, rfl⟩
    set b := rightConv Δ h a with hb
    have hfix : rightConv Δ ω b = b := by rw [hb, rightConv_rightConv hd hω hh, hf.conv_left]
    have hzero : prodState h ω (star (Δ b - tmul b 1) * (Δ b - tmul b 1)) = 0 := by
      rw [star_sub, star_tmul, star_one, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub,
        prodState_eq_comp_rightSlice hh hω, prodState_eq_comp_rightSlice hh hω,
        prodState_eq_comp_rightSlice hh hω, prodState_eq_comp_rightSlice hh hω,
        rightSlice_mul_inl hω, rightSlice_inl_mul hω, tmul_mul_tmul, one_mul, rightSlice_tmul hω,
        hω1, one_smul, rightSlice_star hω, ← StarHomClass.map_star Δ, ← map_mul]
      simp only [← comulCLM_apply, show ∀ y, rightSlice ω (comulCLM Δ y) = rightConv Δ ω y from
        fun _ => rfl, hf.1, hfix, sub_self]
    have h1 := (isState_prodState hh hi').mul_eq_zero
      (hnull (fun φ => prodState h φ) (fun z => ?_) (fun j hj => isState_prodState hh (hψ j hj)) _
        hzero) (tmul x 1)
    · rw [mul_sub, map_sub, sub_eq_zero, tmul_mul_tmul, one_mul,
        prodState_eq_comp_rightSlice hh hi', prodState_eq_comp_rightSlice hh hi',
        rightSlice_inl_mul hi', rightSlice_tmul hi', hi'.map_one, one_smul] at h1
      change h (x * rightConv Δ (ψ i) b) = h (x * b) at h1
      rw [hb, rightConv_rightConv hd hi' hh] at h1
      simp only [inl_apply, prodState_eq_comp_rightSlice hh (isState_conv hi' hh),
        prodState_eq_comp_rightSlice hh hh, rightSlice_inl_mul hh,
        rightSlice_inl_mul (isState_conv hi' hh)]
      exact h1
    · simp only [prodState_apply, ω, smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]

variable [Nontrivial A]

/-- A comultiplication with dense coefficients and the cancellation properties has an invariant
state. -/
theorem exists_haar (hd : Dense (coeffSpan Δ : Set A))
    (hL : Dense (Submodule.span ℂ (Set.range fun p : A × A => inl A A p.1 * Δ p.2) :
      Set (CStarMinTensor A A)))
    (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => inr A A p.1 * Δ p.2) :
      Set (CStarMinTensor A A))) :
    ∃ h, IsState h.toLinearMap ∧ (∀ a, rightConv Δ h a = h a • 1) ∧
      ∀ a, leftConv Δ h a = h a • 1 := by
  let F : {φ : StrongDual ℂ A // IsState φ.toLinearMap} → Set (WeakDual ℂ A) := fun ω =>
    {h | IsFixed Δ ω.1 (WeakDual.toStrongDual h)}
  have hF : ∀ ω, IsClosed (F ω) := by
    intro ω
    simp only [F, IsFixed, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun a => isClosed_eq (WeakDual.eval_continuous _)
      (WeakDual.eval_continuous _)).inter (isClosed_iInter fun a =>
        isClosed_eq (WeakDual.eval_continuous _) (WeakDual.eval_continuous _))
  have hne := (isCompact_states (A := A)).inter_iInter_nonempty F hF fun s => by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · obtain ⟨φ, hφ, -⟩ := exists_state_apply_star_mul_self (1 : A)
      exact ⟨StrongDual.toWeakDual φ, hφ, by simp⟩
    · obtain ⟨h, hh, hf⟩ := exists_isFixed hd
        (IsState.average hs (ψ := fun j => j.1) fun j _ => j.2)
      exact ⟨StrongDual.toWeakDual h, hh, Set.mem_iInter₂.2 fun j hj =>
        IsFixed.of_average hd hL hR (fun k _ => k.2) hh hf hj⟩
  obtain ⟨h, hh, hmem⟩ := hne
  rw [Set.mem_iInter] at hmem
  refine ⟨WeakDual.toStrongDual h, hh, fun a => ?_, fun a => ?_⟩
  · refine sub_eq_zero.1 (eq_zero_of_forall_state fun φ hφ => ?_)
    rw [map_sub, map_smul, hφ.map_one, smul_eq_mul, mul_one, sub_eq_zero, ← conv_apply' hφ hh,
      (hmem ⟨φ, hφ⟩).conv_left]
  · refine sub_eq_zero.1 (eq_zero_of_forall_state fun φ hφ => ?_)
    rw [map_sub, map_smul, hφ.map_one, smul_eq_mul, mul_one, sub_eq_zero, ← conv_apply,
      (hmem ⟨φ, hφ⟩).conv_right hh hφ]

omit [Nontrivial A] in
/-- A state with one invariance agrees with a state with both. -/
theorem eq_of_invariant {k : StrongDual ℂ A}
    (hh : IsState h.toLinearMap) (hk : IsState k.toLinearMap)
    (hr : ∀ a, rightConv Δ h a = h a • 1) (hl : ∀ a, leftConv Δ h a = h a • 1)
    (hinv : (∀ a, rightConv Δ k a = k a • 1) ∨ ∀ a, leftConv Δ k a = k a • 1) : k = h := by
  refine ContinuousLinearMap.ext fun a => ?_
  rcases hinv with hkr | hkl
  · have h1 : conv Δ h k a = k a := by rw [conv_apply' hh hk, hkr, map_smul, hh.map_one,
      smul_eq_mul, mul_one]
    rw [← h1, conv_apply, hl, map_smul, hk.map_one, smul_eq_mul, mul_one]
  · have h1 : conv Δ k h a = k a := by rw [conv_apply, hkl, map_smul, hh.map_one,
      smul_eq_mul, mul_one]
    rw [← h1, conv_apply' hk hh, hr, map_smul, hk.map_one, smul_eq_mul, mul_one]

end QuantumHaar
