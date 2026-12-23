import Canon.Lemmas.QuantumGroup.Haar.Existence

/-!
# The Haar state of a comultiplication with associative convolution

Let `Δ : A → A ⊗ A` be a unital `*`-homomorphism whose convolution of states is associative and
for which the spans of `(x ⊗ 1) Δ y` and `(1 ⊗ x) Δ y` are dense. Then exactly one state is
invariant. Unlike `QuantumHaar.exists_haar`, nothing is asked of the matrix coefficients.

The proof is Van Daele's. Only the step from a mean of states to each of them uses cancellation.
It is proved on one side and transported to the other through the opposite comultiplication
`(swap A A).comp Δ`, for which the convolution has its arguments exchanged.

## Main results

* `exists_invariant_of_conv_assoc`: an invariant state.
* `existsUnique_invariant_of_conv_assoc`: there is only one.
-/

noncomputable section

open CStarAlgebra CStarMinTensor Filter Topology QuantumHaar
open scoped ComplexOrder

universe u

namespace StandardForms.CompactQuantumGroup

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A}

/-- Exchanging the factors twice does nothing. -/
theorem swap_swap_apply (z : CStarMinTensor A A) : swap A A (swap A A z) = z :=
  DFunLike.congr_fun (clm_ext (S := swapCLM.comp swapCLM) (T := ContinuousLinearMap.id ℂ _)
    fun a b => by
      rw [ContinuousLinearMap.comp_apply, swapCLM_apply, swapCLM_apply, swap_tmul, swap_tmul,
        ContinuousLinearMap.id_apply]) z

/-- The left slice along the opposite comultiplication is the right slice along the given one. -/
theorem leftConv_swap_comp (φ : StrongDual ℂ A) :
    leftConv ((swap A A).comp Δ) φ = rightConv Δ φ :=
  rfl

/-- The opposite comultiplication exchanges the factors of a convolution of states. -/
theorem conv_swap_comp {φ ψ : StrongDual ℂ A} (hφ : IsState φ.toLinearMap)
    (hψ : IsState ψ.toLinearMap) : conv ((swap A A).comp Δ) φ ψ = conv Δ ψ φ :=
  ContinuousLinearMap.ext fun a => by
    rw [QuantumHaar.conv_apply, leftConv_swap_comp, ← conv_apply' hψ hφ]

variable (hassoc : ∀ φ ψ χ : StrongDual ℂ A, IsState φ.toLinearMap → IsState ψ.toLinearMap →
  IsState χ.toLinearMap → conv Δ (conv Δ φ ψ) χ = conv Δ φ (conv Δ ψ χ))
include hassoc

/-- Associativity of convolution says that slicing twice on the left is slicing by a
convolution. -/
theorem leftConv_leftConv_of_conv_assoc {φ ψ : StrongDual ℂ A} (hφ : IsState φ.toLinearMap)
    (hψ : IsState ψ.toLinearMap) (a : A) :
    leftConv Δ ψ (leftConv Δ φ a) = leftConv Δ (conv Δ φ ψ) a :=
  sub_eq_zero.1 <| eq_zero_of_forall_state fun χ hχ => by
    rw [map_sub, sub_eq_zero, ← QuantumHaar.conv_apply, ← QuantumHaar.conv_apply,
      ← QuantumHaar.conv_apply, hassoc φ ψ χ hφ hψ hχ]

/-- A state invariant on both sides under the mean of finitely many states absorbs each of them
on the right. -/
theorem conv_right_eq_of_average
    (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => inr A A p.1 * Δ p.2) :
      Set (CStarMinTensor A A)))
    {ι : Type*} {s : Finset ι} {ψ : ι → StrongDual ℂ A} (hψ : ∀ i ∈ s, IsState (ψ i).toLinearMap)
    {h : StrongDual ℂ A} (hh : IsState h.toLinearMap)
    (hright : conv Δ h ((s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i) = h)
    (hleft : conv Δ ((s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i) h = h) {i : ι} (hi : i ∈ s) :
    conv Δ h (ψ i) = h := by
  set ω := (s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i with hωdef
  have hω : IsState ω.toLinearMap := IsState.average ⟨i, hi⟩ hψ
  have hω1 : ω 1 = 1 := hω.map_one
  have hi' := hψ i hi
  suffices hp : prodState (conv Δ h (ψ i)) h = prodState h h by
    ext a
    have := congrArg (fun F => F (tmul a 1)) hp
    simpa [prodState_tmul (isState_conv hh hi'), prodState_tmul hh, hh.map_one] using this
  refine ContinuousLinearMap.ext_on hR ?_
  rintro _ ⟨⟨x, a⟩, rfl⟩
  set b := leftConv Δ h a with hb
  have hfix : leftConv Δ ω b = b := by
    rw [hb, leftConv_leftConv_of_conv_assoc hassoc hh hω, hright]
  have hinv : ∀ y, h (leftSlice ω (Δ y)) = h y := fun y =>
    (QuantumHaar.conv_apply (Δ := Δ) (φ := ω) (ψ := h) y).symm.trans (DFunLike.congr_fun hleft y)
  have hzero : prodState ω h (star (Δ b - tmul 1 b) * (Δ b - tmul 1 b)) = 0 := by
    rw [star_sub, star_tmul, star_one, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub,
      prodState_apply, prodState_apply, prodState_apply, prodState_apply,
      leftSlice_mul_inr hω, leftSlice_inr_mul hω, tmul_mul_tmul, one_mul, leftSlice_tmul hω,
      hω1, one_smul, leftSlice_star hω, ← StarHomClass.map_star Δ, ← map_mul]
    simp only [← comulCLM_apply, show ∀ y, leftSlice ω (comulCLM Δ y) = leftConv Δ ω y from
      fun _ => rfl] at hinv ⊢
    simp only [hinv, hfix, sub_self]
  have hpart : prodState (ψ i) h (star (Δ b - tmul 1 b) * (Δ b - tmul 1 b)) = 0 := by
    rw [prodState_eq_comp_rightSlice hω hh, hωdef] at hzero
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul] at hzero
    have hsum := (mul_eq_zero.1 hzero).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hi)))
    rw [prodState_eq_comp_rightSlice hi' hh]
    refine (Finset.sum_eq_zero_iff_of_nonneg fun j hj => ?_).1 hsum i hi
    rw [← prodState_eq_comp_rightSlice (hψ j hj) hh]
    exact (isState_prodState (hψ j hj) hh).nonneg _
  have h1 := (isState_prodState hi' hh).mul_eq_zero hpart (tmul 1 x)
  rw [mul_sub, map_sub, sub_eq_zero, tmul_mul_tmul, one_mul, prodState_apply, prodState_apply,
    leftSlice_inr_mul hi', leftSlice_tmul hi', hi'.map_one, one_smul] at h1
  change h (x * leftConv Δ (ψ i) b) = h (x * b) at h1
  rw [hb, leftConv_leftConv_of_conv_assoc hassoc hh hi'] at h1
  simp only [inr_apply, prodState_apply, leftSlice_inr_mul hh,
    leftSlice_inr_mul (isState_conv hh hi')]
  exact h1

/-- A state invariant on both sides under the mean of finitely many states absorbs each of them
on the left. -/
theorem conv_left_eq_of_average
    (hL : Dense (Submodule.span ℂ (Set.range fun p : A × A => inl A A p.1 * Δ p.2) :
      Set (CStarMinTensor A A)))
    {ι : Type*} {s : Finset ι} {ψ : ι → StrongDual ℂ A} (hψ : ∀ i ∈ s, IsState (ψ i).toLinearMap)
    {h : StrongDual ℂ A} (hh : IsState h.toLinearMap)
    (hright : conv Δ h ((s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i) = h)
    (hleft : conv Δ ((s.card : ℂ)⁻¹ • ∑ i ∈ s, ψ i) h = h) {i : ι} (hi : i ∈ s) :
    conv Δ (ψ i) h = h := by
  have hω := IsState.average ⟨i, hi⟩ hψ
  have hR' : Dense (Submodule.span ℂ (Set.range fun p : A × A =>
      inr A A p.1 * (swap A A).comp Δ p.2) : Set (CStarMinTensor A A)) := by
    have himage := (Function.Surjective.denseRange fun z => ⟨swap A A z, swap_swap_apply z⟩ :
      DenseRange (swapCLM (A := A) (B := A))).dense_image swapCLM.continuous hL
    refine himage.mono ?_
    rintro _ ⟨z, hz, rfl⟩
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨p, rfl⟩ := hz
      refine Submodule.subset_span ⟨p, ?_⟩
      simp only [swapCLM_apply, map_mul, inl_apply, inr_apply, swap_tmul]
      rfl
    | zero => simp
    | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
    | smul c z _ hz => rw [map_smul]; exact Submodule.smul_mem _ c hz
  have hassoc' : ∀ φ ψ χ : StrongDual ℂ A, IsState φ.toLinearMap → IsState ψ.toLinearMap →
      IsState χ.toLinearMap → conv ((swap A A).comp Δ) (conv ((swap A A).comp Δ) φ ψ) χ =
        conv ((swap A A).comp Δ) φ (conv ((swap A A).comp Δ) ψ χ) := by
    intro φ ψ χ hφ hψ hχ
    rw [conv_swap_comp hφ hψ, conv_swap_comp hψ hχ, conv_swap_comp (isState_conv hψ hφ) hχ,
      conv_swap_comp hφ (isState_conv hχ hψ), hassoc χ ψ φ hχ hψ hφ]
  rw [← conv_swap_comp hh (hψ i hi)]
  refine conv_right_eq_of_average hassoc' hR' hψ hh ?_ ?_ hi
  · rwa [conv_swap_comp hh hω]
  · rwa [conv_swap_comp hω hh]

/-- Every state absorbs some state on both sides. -/
theorem exists_conv_eq_self {ω : StrongDual ℂ A} (hω : IsState ω.toLinearMap) :
    ∃ h, IsState h.toLinearMap ∧ conv Δ h ω = h ∧ conv Δ ω h = h := by
  set avg : ℕ → WeakDual ℂ A := fun n => StrongDual.toWeakDual
    (((Finset.range (n + 1)).card : ℂ)⁻¹ • ∑ k ∈ Finset.range (n + 1), convPow Δ ω k) with havg
  have hst : ∀ n, IsState (WeakDual.toStrongDual (avg n)).toLinearMap := fun n =>
    IsState.average Finset.nonempty_range_add_one fun k _ => isState_convPow hω k
  have hsucc : ∀ k, conv Δ (convPow Δ ω k) ω = convPow Δ ω (k + 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [convPow, hassoc ω (convPow Δ ω k) ω hω (isState_convPow hω k) hω, ih]
      rfl
  obtain ⟨h, hh, hclu⟩ := (isCompact_states (A := A)).exists_mapClusterPt (f := atTop) (u := avg)
    (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hst)))
  have key : ∀ b b' : A, (∀ k, convPow Δ ω k b' = convPow Δ ω (k + 1) b) → h b' = h b := by
    intro b b' hb
    have hlim : Tendsto (fun n => avg n b' - avg n b) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ => 2 * ‖b‖ / ((n : ℝ) + 1)) (fun n => ?_)
        (Tendsto.div_atTop tendsto_const_nhds
          (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
      have hbd : ∀ k, ‖convPow Δ ω k b‖ ≤ ‖b‖ := (isState_convPow hω · |>.norm_apply_le b)
      simp only [havg, StrongDual.toWeakDual_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_eq_mul, hb]
      rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_range_sub fun k => convPow Δ ω k b,
        norm_mul, norm_inv, Finset.card_range, Complex.norm_natCast, Nat.cast_add_one,
        ← div_eq_inv_mul]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      exact (norm_sub_le _ _).trans ((add_le_add (hbd _) (hbd _)).trans_eq (two_mul _).symm)
    have h' : MapClusterPt (h b' - h b) atTop fun n => avg n b' - avg n b :=
      hclu.continuousAt_comp
        ((WeakDual.eval_continuous b').sub (WeakDual.eval_continuous b)).continuousAt
    exact sub_eq_zero.1 (eq_of_nhds_neBot (h'.clusterPt.neBot.mono (inf_le_inf_left _ hlim)))
  refine ⟨WeakDual.toStrongDual h, hh, ContinuousLinearMap.ext fun a => ?_,
    ContinuousLinearMap.ext fun a => key a _ fun k => rfl⟩
  rw [conv_apply' hh hω]
  exact key a _ fun k => by rw [← conv_apply' (isState_convPow hω k) hω, hsucc]

variable [Nontrivial A]
  (hL : Dense (Submodule.span ℂ (Set.range fun p : A × A => inl A A p.1 * Δ p.2) :
    Set (CStarMinTensor A A)))
  (hR : Dense (Submodule.span ℂ (Set.range fun p : A × A => inr A A p.1 * Δ p.2) :
    Set (CStarMinTensor A A)))
include hL hR

/-- A comultiplication with associative convolution and the two cancellation properties has an
invariant state. -/
theorem exists_invariant_of_conv_assoc :
    ∃ h, IsState h.toLinearMap ∧ (∀ a, rightConv Δ h a = h a • 1) ∧
      ∀ a, leftConv Δ h a = h a • 1 := by
  let F : {φ : StrongDual ℂ A // IsState φ.toLinearMap} → Set (WeakDual ℂ A) := fun ω =>
    {h | ∀ a, h (rightConv Δ ω.1 a) = h a ∧ h (leftConv Δ ω.1 a) = h a}
  have hF : ∀ ω, IsClosed (F ω) := by
    intro ω
    simp only [F, Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun a => (isClosed_eq (WeakDual.eval_continuous _)
      (WeakDual.eval_continuous _)).inter (isClosed_eq (WeakDual.eval_continuous _)
        (WeakDual.eval_continuous _))
  have hne := (isCompact_states (A := A)).inter_iInter_nonempty F hF fun s => by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · obtain ⟨φ, hφ, -⟩ := exists_state_apply_star_mul_self (1 : A)
      exact ⟨StrongDual.toWeakDual φ, hφ, by simp⟩
    · obtain ⟨h, hh, hr, hl⟩ := exists_conv_eq_self hassoc
        (IsState.average hs (ψ := fun j => j.1) fun j _ => j.2)
      refine ⟨StrongDual.toWeakDual h, hh, Set.mem_iInter₂.2 fun j hj a => ⟨?_, ?_⟩⟩
      · change h (rightConv Δ j.1 a) = h a
        rw [← conv_apply' hh j.2, conv_right_eq_of_average hassoc hR (fun k _ => k.2) hh hr hl hj]
      · change h (leftConv Δ j.1 a) = h a
        rw [← QuantumHaar.conv_apply,
          conv_left_eq_of_average hassoc hL (fun k _ => k.2) hh hr hl hj]
  obtain ⟨h, hh, hmem⟩ := hne
  rw [Set.mem_iInter] at hmem
  refine ⟨WeakDual.toStrongDual h, hh, fun a => ?_, fun a => ?_⟩
  · refine sub_eq_zero.1 (eq_zero_of_forall_state fun φ hφ => ?_)
    rw [map_sub, map_smul, hφ.map_one, smul_eq_mul, mul_one, sub_eq_zero, ← conv_apply' hφ hh]
    exact (hmem ⟨φ, hφ⟩ a).2
  · refine sub_eq_zero.1 (eq_zero_of_forall_state fun φ hφ => ?_)
    rw [map_sub, map_smul, hφ.map_one, smul_eq_mul, mul_one, sub_eq_zero, ← QuantumHaar.conv_apply,
      conv_apply' hh hφ]
    exact (hmem ⟨φ, hφ⟩ a).1

/-- A comultiplication with associative convolution and the two cancellation properties has
exactly one invariant state. -/
theorem existsUnique_invariant_of_conv_assoc :
    ∃! h : StrongDual ℂ A, IsState h.toLinearMap ∧ (∀ a, rightConv Δ h a = h a • 1) ∧
      ∀ a, leftConv Δ h a = h a • 1 := by
  obtain ⟨h, hh, hr, hl⟩ := exists_invariant_of_conv_assoc hassoc hL hR
  exact ⟨h, ⟨hh, hr, hl⟩, fun k ⟨hk, hkr, _⟩ => eq_of_invariant hh hk hr hl (Or.inl hkr)⟩

end StandardForms.CompactQuantumGroup
