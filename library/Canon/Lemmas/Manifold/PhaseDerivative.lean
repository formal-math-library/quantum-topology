/-
Complex phases on parts of a manifold whose derivatives nearly agree are near one phase.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# Gluing phases with their derivatives

A partition of unity makes one complex function out of phases on parts of a manifold.  If these
nearly agree where they are both given, then the function has no zero and can be divided by its
length.  If their derivatives are near multiples of one one-form, then so is the derivative of the
quotient.

## Main results

* `Manifold.exists_phaseOn_frameDeriv_sub_le`: one phase over an open set.
* `Manifold.exists_phase_frameDeriv_sub_le`: one phase over the manifold.
-/

open Filter Set Topology
open scoped ComplexConjugate ContDiff Manifold

namespace Manifold

variable {E H M κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {e : κ → (x : M) → TangentSpace I x} {k : κ} {a c : ℝ} {p : M}

/-- The derivative of the quotient of a function by its length. -/
theorem norm_frameDeriv_sub_le_of_smul {s : M → ℝ} {γ : M → ℂ} (hs : MDifferentiableAt I 𝓘(ℝ) s p)
    (hγ : MDifferentiableAt I 𝓘(ℝ, ℂ) γ p) (h1 : ∀ᶠ q in 𝓝 p, ‖γ q‖ = 1) (hs0 : 1 / 2 ≤ s p)
    (h : ‖frameDeriv e k (fun q => s q • γ q) p - a * Complex.I * (s p • γ p)‖ ≤ c) :
    ‖frameDeriv e k γ p - a * Complex.I * γ p‖ ≤ 2 * c := by
  have h0 : (fun q => γ q * conj (γ q)) =ᶠ[𝓝 p] fun _ => 1 := h1.mono fun q hq => by
    simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, hq, one_pow, Complex.ofReal_one]
  have h2 := h0.self_of_nhds
  replace h1 := h1.self_of_nhds
  have hγ' : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun q => conj (γ q)) p :=
    Complex.conjCLE.differentiable.differentiableAt.comp_mdifferentiableAt hγ
  have h3 := frameDeriv_fun_mul e k hγ hγ'
  rw [show frameDeriv e k (fun q => γ q * conj (γ q)) p = frameDeriv e k (fun _ => 1) p from
    congrArg (fun L : TangentSpace I p →L[ℝ] ℂ => L (e k p)) h0.mfderiv_eq,
    frameDeriv_fun_const] at h3
  have h4 : frameDeriv e k (fun q => conj (γ q)) p = conj (frameDeriv e k γ p) :=
    frameDeriv_clm_apply e k (Complex.conjCLE : ℂ →L[ℝ] ℂ) hγ
  rw [h4] at h3
  set D := frameDeriv e k γ p
  set w := conj (γ p) * (D - a * Complex.I * γ p) with hw
  have h5 : w = conj (γ p) * D - a * Complex.I := by
    rw [hw]
    linear_combination -a * Complex.I * h2
  have h6 : w.re = 0 := by
    have := congrArg Complex.re h3
    rw [h5]
    simp at this ⊢
    linarith
  have h7 : ‖D - a * Complex.I * γ p‖ = |w.im| := by
    have h8 : ‖w‖ = ‖D - a * Complex.I * γ p‖ := by
      rw [hw, norm_mul, RCLike.norm_conj, h1, one_mul]
    rw [← h8, Complex.norm_eq_sqrt_sq_add_sq, h6, zero_pow two_ne_zero, zero_add,
      Real.sqrt_sq_eq_abs]
  rw [frameDeriv_fun_smul e k hs hγ] at h
  set b : ℝ := frameDeriv e k s p
  have h8 : conj (γ p) * (s p • D + b • γ p - a * Complex.I * (s p • γ p)) = s p * w + b := by
    rw [hw, Complex.real_smul, Complex.real_smul, Complex.real_smul]
    linear_combination (b : ℂ) * h2
  have h9 : s p * |w.im| ≤ c := by
    refine le_trans ?_ h
    have h10 := Complex.abs_im_le_norm (s p * w + b)
    rw [← h8, norm_mul, RCLike.norm_conj, h1, one_mul, h8, Complex.add_im, Complex.im_ofReal_mul,
      Complex.ofReal_im, add_zero, abs_mul] at h10
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)).trans h10
  rw [h7]
  linarith [mul_le_mul_of_nonneg_right hs0 (abs_nonneg w.im)]

/-- **Local phases** over an open set whose derivatives are near multiples of one one-form are near
one phase. -/
theorem exists_phaseOn_frameDeriv_sub_le {ι : Type*} {O : Set M} (hO : IsOpen O) {χ : ι → M → ℝ}
    {g : ι → M → ℂ} {N : ℕ} {a : κ → M → ℝ} {B c : M → ℝ} {η : ℝ} (hη : η ≤ 1 / 2)
    (hχ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (χ i))
    (hχ0 : ∀ i p, 0 ≤ χ i p ∧ ∀ k, |frameDeriv e k (χ i) p| ≤ B p)
    (hχ1 : ∀ p ∈ O, ∃ S : Finset ι, S.card ≤ N ∧ ∀ᶠ q in 𝓝 p, (∀ i ∉ S, χ i q = 0) ∧
      ∑ i ∈ S, χ i q = 1)
    (hg : ∀ i, ∀ p ∈ O, p ∈ tsupport (χ i) → ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g i) p ∧ ‖g i p‖ = 1 ∧
      ∀ k, ‖frameDeriv e k (g i) p - a k p * Complex.I * g i p‖ ≤ c p)
    (h : ∀ i j, ∀ p ∈ O, p ∈ tsupport (χ i) ∩ tsupport (χ j) → ‖g i p - g j p‖ ≤ η) :
    ∃ γ : M → ℂ, ∀ p ∈ O, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ γ p ∧ ‖γ p‖ = 1 ∧
      (∃ i, p ∈ tsupport (χ i) ∧ ‖γ p - g i p‖ ≤ 2 * η) ∧
        ∀ k, ‖frameDeriv e k γ p - a k p * Complex.I * γ p‖ ≤ 2 * (N * B p * η + c p) := by
  classical
  -- finitely many functions near a point
  have h1 (p : M) (hp : p ∈ O) : ∃ T : Finset ι, T.card ≤ N ∧ (∀ i ∈ T, p ∈ tsupport (χ i)) ∧
      ∀ᶠ q in 𝓝 p, (∀ i ∉ T, χ i q = 0) ∧ ∑ i ∈ T, χ i q = 1 := by
    obtain ⟨S, hS, h2⟩ := hχ1 p hp
    refine ⟨S.filter fun i => p ∈ tsupport (χ i), (Finset.card_filter_le _ _).trans hS,
      fun i hi => (Finset.mem_filter.1 hi).2, ?_⟩
    have h3 : ∀ᶠ q in 𝓝 p, ∀ i ∈ S, p ∉ tsupport (χ i) → χ i q = 0 :=
      (Filter.eventually_all_finset S).2 fun i _ => by
        by_cases hi : p ∈ tsupport (χ i)
        · exact .of_forall fun q hq => (hq hi).elim
        · exact (notMem_tsupport_iff_eventuallyEq.1 hi).mono fun q hq _ => hq
    filter_upwards [h2, h3] with q h4 h5
    refine ⟨fun i hi => ?_, ?_⟩
    · by_cases hS : i ∈ S
      · exact h5 i hS fun h6 => hi (Finset.mem_filter.2 ⟨hS, h6⟩)
      · exact h4.1 i hS
    · rw [← h4.2]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun i hi hi' =>
        h5 i hi fun h6 => hi' (Finset.mem_filter.2 ⟨hi, h6⟩)
  choose! T hTN hT hT1 using h1
  let σ : M → ℂ := fun q => ∑ᶠ i, χ i q • g i q
  have hσ (p : M) (hp : p ∈ O) : σ =ᶠ[𝓝 p] fun q => ∑ i ∈ T p, χ i q • g i q := by
    filter_upwards [hT1 p hp] with q hq
    refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
    by_contra h2
    exact hi (by simp [hq.1 i h2])
  have hσ' (p : M) (hp : p ∈ O) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ σ p := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ (hσ p hp)
    refine contMDiffAt_finsetSum fun i hi => ?_
    exact ((hχ i) p).smul (hg i p hp (hT p hp i hi)).1
  -- the sum is near each of the functions
  have h2 (p : M) (hp : p ∈ O) (i : ι) (hi : p ∈ tsupport (χ i)) : ‖σ p - g i p‖ ≤ η := by
    have h3 := (hT1 p hp).self_of_nhds.2
    have h4 : σ p - g i p = ∑ j ∈ T p, χ j p • (g j p - g i p) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h3, one_smul,
        (hσ p hp).self_of_nhds]
    rw [h4]
    calc _ ≤ ∑ j ∈ T p, χ j p * η := norm_sum_le_of_le _ fun j hj => by
          rw [norm_smul, Real.norm_of_nonneg (hχ0 j p).1]
          exact mul_le_mul_of_nonneg_left (h j i p hp ⟨hT p hp j hj, hi⟩) (hχ0 j p).1
      _ = η := by rw [← Finset.sum_mul, h3, one_mul]
  have h3 (p : M) (hp : p ∈ O) : ∃ i ∈ T p, p ∈ tsupport (χ i) := by
    obtain ⟨i, hi⟩ : (T p).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h3
      have h4 := (hT1 p hp).self_of_nhds.2
      simp [h3] at h4
    exact ⟨i, hi, hT p hp i hi⟩
  have h4 (p : M) (hp : p ∈ O) (i : ι) (hi : p ∈ tsupport (χ i)) : |‖σ p‖ - 1| ≤ η := by
    rw [← (hg i p hp hi).2.1]
    exact (abs_norm_sub_norm_le _ _).trans (h2 p hp i hi)
  have h5 (p : M) (hp : p ∈ O) : 1 / 2 ≤ ‖σ p‖ := by
    obtain ⟨i, -, hi⟩ := h3 p hp
    linarith [(abs_le.1 (h4 p hp i hi)).1]
  have h6 (p : M) (hp : p ∈ O) : σ p ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le (h5 p hp))
  have hγ (p : M) (hp : p ∈ O) : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun q => ‖σ q‖⁻¹ • σ q) p :=
    ContMDiffAt.comp p (g := fun w : ℂ => ‖w‖⁻¹ • w)
      (((contDiffAt_norm ℝ (h6 p hp)).inv (norm_ne_zero_iff.2 (h6 p hp))).smul
        contDiffAt_id).contMDiffAt (hσ' p hp)
  have hγ1 (p : M) (hp : p ∈ O) : ‖‖σ p‖⁻¹ • σ p‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h6 p hp))]
  have hγσ (p : M) (hp : p ∈ O) : ‖σ p‖ • ‖σ p‖⁻¹ • σ p = σ p :=
    smul_inv_smul₀ (norm_ne_zero_iff.2 (h6 p hp)) _
  refine ⟨_, fun p hp => ⟨hγ p hp, hγ1 p hp, ?_, fun k => ?_⟩⟩
  · obtain ⟨i, -, hi⟩ := h3 p hp
    refine ⟨i, hi, ?_⟩
    have h7 : ‖‖σ p‖⁻¹ • σ p - σ p‖ = |‖σ p‖ - 1| := by
      have h8 : ‖σ p‖⁻¹ • σ p - σ p = (1 - ‖σ p‖) • ‖σ p‖⁻¹ • σ p := by
        rw [sub_smul, one_smul, hγσ p hp]
      rw [h8, norm_smul, hγ1 p hp, mul_one, Real.norm_eq_abs, abs_sub_comm]
    linarith [norm_sub_le_norm_sub_add_norm_sub (‖σ p‖⁻¹ • σ p) (σ p) (g i p), h2 p hp i hi,
      h4 p hp i hi]
  · have hs : MDifferentiableAt I 𝓘(ℝ) (fun q => ‖σ q‖) p :=
      ((contDiffAt_norm ℝ (h6 p hp) (n := 1)).differentiableAt one_ne_zero).comp_mdifferentiableAt
        ((hσ' p hp).mdifferentiableAt (by simp))
    refine norm_frameDeriv_sub_le_of_smul hs ((hγ p hp).mdifferentiableAt (by simp))
      (Filter.eventually_of_mem (hO.mem_nhds hp) hγ1) (h5 p hp) ?_
    rw [hγσ p hp, show frameDeriv e k (fun q => ‖σ q‖ • ‖σ q‖⁻¹ • σ q) p = frameDeriv e k σ p from
      congrArg (fun L : TangentSpace I p →L[ℝ] ℂ => L (e k p))
        (EventuallyEq.mfderiv_eq (Filter.eventually_of_mem (hO.mem_nhds hp) hγσ))]
    obtain ⟨i, -, hi⟩ := h3 p hp
    have h7 : frameDeriv e k σ p =
        ∑ j ∈ T p, (χ j p • frameDeriv e k (g j) p + frameDeriv e k (χ j) p • g j p) := by
      have h8 : frameDeriv e k σ p = frameDeriv e k (fun q => ∑ j ∈ T p, χ j q • g j q) p :=
        congrArg (fun L : TangentSpace I p →L[ℝ] ℂ => L (e k p)) (hσ p hp).mfderiv_eq
      have h9 (j : ι) (hj : j ∈ T p) : MDifferentiableAt I 𝓘(ℝ, ℂ) (g j) p :=
        (hg j p hp (hT p hp j hj)).1.mdifferentiableAt (by simp)
      have h10 (j : ι) : MDifferentiableAt I 𝓘(ℝ) (χ j) p := (hχ j p).mdifferentiableAt (by simp)
      rw [h8, frameDeriv_finsetSum e k _ (f := fun j q => χ j q • g j q) fun j hj =>
        (h10 j).smul (h9 j hj)]
      exact Finset.sum_congr rfl fun j hj => frameDeriv_fun_smul e k (h10 j) (h9 j hj)
    have h8 : ∑ j ∈ T p, frameDeriv e k (χ j) p = 0 := by
      rw [← frameDeriv_finsetSum e k _ fun j _ => (hχ j p).mdifferentiableAt (by simp),
        ← frameDeriv_fun_const e k (1 : ℝ) p]
      exact congrArg (fun L : TangentSpace I p →L[ℝ] ℝ => L (e k p))
        (EventuallyEq.mfderiv_eq ((hT1 p hp).mono fun q hq => hq.2))
    have h9 : frameDeriv e k σ p - a k p * Complex.I * σ p =
        ∑ j ∈ T p, (frameDeriv e k (χ j) p • (g j p - g i p) +
          χ j p • (frameDeriv e k (g j) p - a k p * Complex.I * g j p)) := by
      have h10 : ∑ j ∈ T p, frameDeriv e k (χ j) p • g i p = 0 := by
        rw [← Finset.sum_smul, h8, zero_smul]
      rw [h7, (hσ p hp).self_of_nhds, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← sub_zero (∑ j ∈ T p, _), ← h10, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Complex.real_smul]
      ring
    have hB : 0 ≤ B p * η := mul_nonneg ((abs_nonneg _).trans ((hχ0 i p).2 k))
      ((norm_nonneg _).trans (h i i p hp ⟨hi, hi⟩))
    rw [h9]
    calc _ ≤ ∑ j ∈ T p, (B p * η + χ j p * c p) := norm_sum_le_of_le _ fun j hj => by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul]
            exact mul_le_mul ((hχ0 j p).2 k) (h j i p hp ⟨hT p hp j hj, hi⟩) (norm_nonneg _)
              ((abs_nonneg _).trans ((hχ0 j p).2 k))
          · rw [norm_smul, Real.norm_of_nonneg (hχ0 j p).1]
            exact mul_le_mul_of_nonneg_left ((hg j p hp (hT p hp j hj)).2.2 k) (hχ0 j p).1
      _ = (T p).card * (B p * η) + c p := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul,
            (hT1 p hp).self_of_nhds.2, one_mul]
      _ ≤ N * B p * η + c p := by
          rw [mul_assoc]
          gcongr
          exact hTN p hp

/-- **Local phases** whose derivatives are near multiples of one one-form are near a global one. -/
theorem exists_phase_frameDeriv_sub_le {ι : Type*} {χ : ι → M → ℝ} {g : ι → M → ℂ} {N : ℕ}
    {a : κ → M → ℝ} {B c : M → ℝ} {η : ℝ} (hη : η ≤ 1 / 2) (hχ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (χ i))
    (hχ0 : ∀ i p, 0 ≤ χ i p ∧ ∀ k, |frameDeriv e k (χ i) p| ≤ B p)
    (hχ1 : ∀ p, ∃ S : Finset ι, S.card ≤ N ∧ ∀ᶠ q in 𝓝 p, (∀ i ∉ S, χ i q = 0) ∧
      ∑ i ∈ S, χ i q = 1)
    (hg : ∀ i, ∀ p ∈ tsupport (χ i), ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (g i) p ∧ ‖g i p‖ = 1 ∧
      ∀ k, ‖frameDeriv e k (g i) p - a k p * Complex.I * g i p‖ ≤ c p)
    (h : ∀ i j, ∀ p ∈ tsupport (χ i) ∩ tsupport (χ j), ‖g i p - g j p‖ ≤ η) :
    ∃ γ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ ∧ ∀ p, ‖γ p‖ = 1 ∧
      (∃ i, p ∈ tsupport (χ i) ∧ ‖γ p - g i p‖ ≤ 2 * η) ∧
        ∀ k, ‖frameDeriv e k γ p - a k p * Complex.I * γ p‖ ≤ 2 * (N * B p * η + c p) := by
  obtain ⟨γ, hγ⟩ := exists_phaseOn_frameDeriv_sub_le isOpen_univ hη hχ hχ0 (fun p _ => hχ1 p)
    (fun i p _ => hg i p) fun i j p _ => h i j p
  exact ⟨γ, fun p => (hγ p (mem_univ p)).1, fun p => (hγ p (mem_univ p)).2⟩

end Manifold
