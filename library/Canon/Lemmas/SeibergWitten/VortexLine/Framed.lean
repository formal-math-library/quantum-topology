/-
Vortices with the phase of a power near infinity.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Profile

/-!
# Vortices with the phase of a power near infinity

In a suitable gauge a vortex of degree `m` is near infinity the connection `m i / z̄` with the
section `(z / |z|) ^ m`, up to terms which decay exponentially. So it is bounded with all its
derivatives.

## Main definition

* `SeibergWitten.VortexLine.IsFramed`: these vortices.

## Main results

* `SeibergWitten.VortexLine.isFramed_pow`: the vortices with a zero at the origin only.
* `SeibergWitten.VortexLine.IsFramed.hasExpBound`: bounds for all derivatives.
* `SeibergWitten.VortexLine.IsFramed.exists_norm_mul_le`: the size near infinity.
-/

open Complex Metric SeibergWitten.PlaneVortex
open scoped ComplexConjugate ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ} {m : ℕ} {q α : ℂ → ℂ}

/-- A vortex that near infinity is the vacuum with the phase of `z ^ m`, up to decaying terms. -/
structure IsFramed (κ : ℝ) (m : ℕ) (q α : ℂ → ℂ) : Prop where
  isVortex : IsVortex κ q α
  exists_eq : ∃ a c : ℂ → ℂ, HasDecay (fun p : ℝ × ℂ => a p.2) ∧
    HasDecay (fun p : ℝ × ℂ => c p.2) ∧ ∀ z, 1 ≤ ‖z‖ →
      q z + a z = m * I / conj z ∧ α z + c z = (z / ‖z‖) ^ m

/-- The vortices with a zero at the origin only. -/
theorem isFramed_pow {g : ℂ → ℝ} (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g)
    (h : IsVortex κ (realConnection g) fun z => z ^ m * Real.exp (g z)) :
    IsFramed κ m (realConnection g) fun z => z ^ m * Real.exp (g z) :=
  ⟨h, exists_vacuum_eq_pow hκ hg h⟩

/-- The radial vortex of degree one. -/
theorem IsProfile.isFramed {g : ℂ → ℝ} (hg : IsProfile κ g) (hκ : 0 < κ) :
    IsFramed κ 1 (realConnection g) (profileSection g) := by
  have h := hg.isVortex
  rw [profileSection_eq_pow] at h ⊢
  exact isFramed_pow hκ hg.contDiff h

/-- The derivatives of functions of the plane which are smooth off the origin and homogeneous of
degree `-k`. -/
private theorem exists_norm_mul_pow_le {f : ℂ → ℂ} (hf : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f z) (k : ℕ)
    (h : ∀ (r : ℝ) (z : ℂ), 0 < r → f (r • z) = r⁻¹ ^ k • f z) (n : ℕ) :
    ∃ C : ℝ, ∀ z, z ≠ 0 → ‖iteratedFDeriv ℝ n f z‖ * ‖z‖ ^ (k + n) ≤ C := by
  have h1 : ContinuousOn (fun z => ‖iteratedFDeriv ℝ n f z‖) (sphere 0 1) := fun z hz =>
    ((hf z (ne_zero_of_mem_unit_sphere ⟨z, hz⟩)).continuousAt_iteratedFDeriv
      (mod_cast le_top)).norm.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn h1
  refine ⟨C, fun z hz => ?_⟩
  have hr : 0 < ‖z‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hz)
  let L : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 ‖z‖⁻¹ hr.ne')
  have hL (w : ℂ) : L w = ‖z‖⁻¹ • w := rfl
  have h2 : f = ‖z‖⁻¹ ^ k • (f ∘ L) := funext fun w => by
    rw [Pi.smul_apply, Function.comp_apply, ← h _ _ (inv_pos.1 hr), hL, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hz), one_smul]
  have h3 : L z ∈ sphere (0 : ℂ) 1 := by
    rw [hL, mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  have h4 : iteratedFDeriv ℝ n (f ∘ L) z =
      (iteratedFDeriv ℝ n f (L z)).compContinuousLinearMap fun _ => L := by
    simpa only [iteratedFDerivWithin_univ, Set.preimage_univ] using
      L.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ (Set.mem_univ (L z)) n
  have h5 : ContDiffAt ℝ n (f ∘ L) z :=
    ((hf _ (ne_zero_of_mem_unit_sphere ⟨_, h3⟩)).comp z L.contDiff.contDiffAt).of_le
      (mod_cast le_top)
  have h6 : ‖(L : ℂ →L[ℝ] ℂ)‖ ≤ ‖z‖⁻¹ := ContinuousLinearMap.opNorm_le_bound _ hr.le fun w => by
    rw [ContinuousLinearEquiv.coe_coe, hL, norm_smul, Real.norm_of_nonneg hr.le]
  have h7 := (iteratedFDeriv ℝ n f (L z)).norm_compContinuousLinearMap_le fun _ => (L : ℂ →L[ℝ] ℂ)
  rw [Finset.prod_const, Finset.card_fin] at h7
  have h8 := hC _ h3
  rw [norm_norm] at h8
  rw [h2, iteratedFDeriv_const_smul_apply h5, h4, norm_smul, norm_pow, Real.norm_of_nonneg hr.le]
  calc _ ≤ ‖z‖⁻¹ ^ k * (C * ‖z‖⁻¹ ^ n) * ‖z‖ ^ (k + n) := by
        gcongr
        exact h7.trans (by gcongr; exact (norm_nonneg _).trans h8)
    _ = C := by
        rw [pow_add, inv_pow, inv_pow]
        field_simp

/-- The derivatives of a decaying function of the plane. -/
private theorem HasDecay.exists_norm_iteratedFDeriv_le {a : ℂ → ℂ} (h : HasDecay fun p => a p.2) :
    ContDiff ℝ ∞ a ∧ ∀ n k : ℕ, ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n a z‖ * ‖z‖ ^ k ≤ C := by
  obtain ⟨c, hc, h⟩ := h
  have ha : ContDiff ℝ ∞ a := h.contDiff.comp (contDiff_prodMk_right (0 : ℝ))
  refine ⟨ha, fun n k => ?_⟩
  obtain ⟨C, h0, hC⟩ := h.exists_nonneg n
  refine ⟨C * (k.factorial / c ^ k), fun z => ?_⟩
  have h1 : iteratedFDeriv ℝ n a z = (iteratedFDeriv ℝ n (fun p : ℝ × ℂ => a p.2)
      (0, z)).compContinuousLinearMap fun _ => .inr ℝ ℝ ℂ :=
    (ContinuousLinearMap.inr ℝ ℝ ℂ).iteratedFDeriv_comp_right (n := n)
      (h.contDiff.of_le (mod_cast le_top)) z le_rfl
  have h2 : ‖iteratedFDeriv ℝ n a z‖ ≤ C * Real.exp (-c * ‖z‖) := by
    rw [h1]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hC (0, z))
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ =>
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simp
  have h3 := Real.pow_div_factorial_le_exp (c * ‖z‖) (by positivity) k
  have h4 : Real.exp (-c * ‖z‖) * ‖z‖ ^ k ≤ k.factorial / c ^ k := by
    rw [neg_mul, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_div_assoc', le_div_iff₀
      (by positivity), ← mul_pow, mul_comm ‖z‖]
    exact (div_le_iff₀ (by positivity)).1 h3
  calc _ ≤ C * Real.exp (-c * ‖z‖) * ‖z‖ ^ k := by gcongr
    _ ≤ _ := by
        rw [mul_assoc]
        gcongr

/-- Functions which are homogeneous of degree `-k` near infinity up to decaying terms. -/
private theorem exists_norm_le_of_eq {f f₀ a : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h₀ : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ f₀ z) (k : ℕ)
    (h : ∀ (r : ℝ) (z : ℂ), 0 < r → f₀ (r • z) = r⁻¹ ^ k • f₀ z) (ha : HasDecay fun p => a p.2)
    (he : ∀ z, 1 ≤ ‖z‖ → f z + a z = f₀ z) (n : ℕ) :
    ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ C ∧ ‖iteratedFDeriv ℝ n f z‖ * ‖z‖ ^ (k + n) ≤ C := by
  obtain ⟨C₀, hC₀⟩ := exists_norm_mul_pow_le h₀ k h n
  obtain ⟨ha', h1⟩ := ha.exists_norm_iteratedFDeriv_le
  obtain ⟨C₁, hC₁⟩ := h1 n (k + n)
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (hf.continuous_iteratedFDeriv (m := n) (mod_cast le_top)).continuousOn
  refine ⟨max C₂ (C₀ + C₁), fun z => ?_⟩
  obtain hz | hz := le_or_gt ‖z‖ 1
  · have h2 := hC₂ z (by simpa using hz)
    exact ⟨h2.trans (le_max_left _ _), ((mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg z) hz)).trans h2).trans (le_max_left _ _)⟩
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
    have h2 : f =ᶠ[𝓝 z] f₀ - a := by
      filter_upwards [continuous_norm.continuousAt.eventually_const_lt hz] with w hw
      rw [Pi.sub_apply, ← he w hw.le, add_sub_cancel_right]
    have h3 : iteratedFDeriv ℝ n f z = iteratedFDeriv ℝ n f₀ z - iteratedFDeriv ℝ n a z := by
      rw [(h2.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_sub_apply
        ((h₀ z hz0).of_le (mod_cast le_top)) (ha'.contDiffAt.of_le (mod_cast le_top))]
    have h4 : ‖iteratedFDeriv ℝ n f z‖ * ‖z‖ ^ (k + n) ≤ C₀ + C₁ := by
      rw [h3]
      exact (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)).trans
        ((add_mul _ _ _).trans_le (add_le_add (hC₀ z hz0) (hC₁ z)))
    exact ⟨((le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hz.le)).trans h4).trans
      (le_max_right _ _), h4.trans (le_max_right _ _)⟩

namespace IsFramed

variable (h : IsFramed κ m q α)
include h

/-- The derivatives of the connection near infinity. -/
theorem exists_connection_le (n : ℕ) : ∃ C : ℝ, ∀ z,
    ‖iteratedFDeriv ℝ n q z‖ ≤ C ∧ ‖iteratedFDeriv ℝ n q z‖ * ‖z‖ ^ (1 + n) ≤ C := by
  obtain ⟨a, c, ha, -, he⟩ := h.exists_eq
  refine exists_norm_le_of_eq h.isVortex.contDiff_connection (f₀ := fun z => m * I / conj z)
    (fun z hz => contDiffAt_const.mul (conjCLE.contDiff.contDiffAt.inv (by simpa using hz))) 1
      (fun r z hr => ?_) ha (fun z hz => (he z hz).1) n
  simp only [real_smul, map_mul, conj_ofReal, ofReal_inv, pow_one]
  ring

/-- The derivatives of the section near infinity. -/
theorem exists_section_le (n : ℕ) : ∃ C : ℝ, ∀ z,
    ‖iteratedFDeriv ℝ n α z‖ ≤ C ∧ ‖iteratedFDeriv ℝ n α z‖ * ‖z‖ ^ n ≤ C := by
  obtain ⟨a, c, -, hc, he⟩ := h.exists_eq
  have h1 := exists_norm_le_of_eq h.isVortex.contDiff_section (f₀ := fun z => (z / ‖z‖) ^ m)
    (fun z hz => (contDiffAt_id.mul ((ofRealCLM.contDiff.contDiffAt.comp z
      (contDiffAt_norm ℝ hz)).inv (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)))).pow m) 0
      (fun r z hr => ?_) hc (fun z hz => (he z hz).2) n
  · simpa only [zero_add] using h1
  · rw [norm_smul, Real.norm_of_nonneg hr.le, pow_zero, one_smul, real_smul, ofReal_mul,
      mul_div_mul_left _ _ (ofReal_ne_zero.2 hr.ne')]

/-- All derivatives of the vortex are bounded. -/
theorem hasExpBound : HasExpBound 0 (fun p : ℝ × ℂ => q p.2) ∧
    HasExpBound 0 fun p : ℝ × ℂ => α p.2 :=
  ⟨.of_bound h.isVortex.contDiff_connection fun n =>
      (h.exists_connection_le n).imp fun _ hC z => (hC z).1,
    .of_bound h.isVortex.contDiff_section fun n =>
      (h.exists_section_le n).imp fun _ hC z => (hC z).1⟩

/-- **The size** of the vortex near infinity. -/
theorem exists_norm_mul_le : ∃ C : ℝ, ∀ z : ℂ,
    ‖q z‖ * ‖z‖ ≤ C ∧ ‖fderiv ℝ α z‖ * ‖z‖ ≤ C ∧ (1 - ‖α z‖) * ‖z‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ := h.exists_connection_le 0
  obtain ⟨C₁, hC₁⟩ := h.exists_section_le 1
  obtain ⟨a, c, -, hc, he⟩ := h.exists_eq
  obtain ⟨C₂, hC₂⟩ := hc.exists_norm_iteratedFDeriv_le.2 0 1
  refine ⟨max (max C₀ C₁) (max C₂ 1), fun z => ⟨?_, ?_, ?_⟩⟩
  · have h1 := (hC₀ z).2
    rw [norm_iteratedFDeriv_zero, add_zero, pow_one] at h1
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  · have h1 := (hC₁ z).2
    rw [norm_iteratedFDeriv_one, pow_one] at h1
    exact h1.trans ((le_max_right _ _).trans (le_max_left _ _))
  · obtain hz | hz := le_or_gt 1 ‖z‖
    · have h1 : ‖α z + c z‖ = 1 := by
        rw [(he z hz).2, norm_pow, norm_div, norm_real, norm_norm,
          div_self (one_pos.trans_le hz).ne', one_pow]
      have h2 := hC₂ z
      rw [norm_iteratedFDeriv_zero, pow_one] at h2
      refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg z)).trans
        (h2.trans ((le_max_left _ _).trans (le_max_right _ _)))
      linarith [norm_add_le (α z) (c z)]
    · refine (mul_le_one₀ ?_ (norm_nonneg z) hz.le).trans
        ((le_max_right _ _).trans (le_max_right _ _))
      linarith [norm_nonneg (α z)]

end IsFramed

end SeibergWitten.VortexLine
