/-
Vortices that a rotation keeps.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.NearDecay

/-!
# Vortices that a rotation keeps

## Main results

* `SeibergWitten.PlaneVortex.IsVortex.norm_eq_of_rotation`: if a rotation of large order keeps the
  norm of a vortex, then all zeros are at the centre.
* `SeibergWitten.PlaneVortex.exists_forall_sub_le_of_rotation`: **rigidity**, for near vortices.
-/

open Complex Set Filter Metric Polynomial MeasureTheory Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.PlaneVortex

variable {P : ℂ[X]}

/-- A polynomial with no zero but the origin is a monomial. -/
theorem eq_X_pow (hP : P.Monic) (h : ∀ z, P.eval z = 0 → z = 0) : P = X ^ P.natDegree := by
  conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP,
    Multiset.eq_replicate.2 ⟨(IsAlgClosed.splits P).natDegree_eq_card_roots.symm,
      fun z hz => h z (isRoot_of_mem_roots hz)⟩]
  simp

/-- The zeros of a polynomial that a rotation of large order keeps. -/
theorem eq_zero_of_rotation (hP : P.Monic) {a : ℂ} (ha : a ≠ 0)
    (ham : ∀ j, 0 < j → j ≤ P.natDegree → a ^ j ≠ 1) (h : ∀ z, P.eval z = 0 → P.eval (a * z) = 0)
    {z : ℂ} (hz : P.eval z = 0) : z = 0 := by
  by_contra hz0
  have h1 (j : ℕ) : P.eval (a ^ j * z) = 0 := by
    induction j with
    | zero => simpa using hz
    | succ j ih => rw [pow_succ', mul_assoc]; exact h _ ih
  have h2 (i j : ℕ) (hij : i < j) (hj : j ≤ P.natDegree) (h2 : a ^ i * z = a ^ j * z) : False := by
    refine ham (j - i) (by omega) (by omega) ?_
    rw [← Nat.add_sub_of_le hij.le, pow_add] at h2
    exact (mul_eq_left₀ (pow_ne_zero i ha)).1 (mul_right_cancel₀ hz0 h2).symm
  have h3 := Finset.card_le_card_of_injOn (s := Finset.range (P.natDegree + 1))
    (t := P.roots.toFinset) (fun j => a ^ j * z)
    (fun j _ => by simpa using ⟨hP.ne_zero, h1 j⟩) fun i hi j hj hij => by
      rw [Finset.coe_range, Set.mem_Iio, Nat.lt_succ_iff] at hi hj
      by_contra hne
      obtain h4 | h4 := Ne.lt_or_gt hne
      · exact h2 i j h4 hj hij
      · exact h2 j i h4 hi hij.symm
  have h4 := (P.roots.toFinset_card_le).trans P.card_roots'
  rw [Finset.card_range] at h3
  omega

/-- **A vortex that a rotation keeps** has all its zeros at the centre, if the order of the rotation
is large. -/
theorem IsVortex.norm_eq_of_rotation {κ : ℝ} (hκ : 0 < κ) {q α : ℂ → ℂ} (h : IsVortex κ q α) {m : ℕ}
    (hE : ∫ z, κ * (1 - ‖α z‖ ^ 2) = 2 * Real.pi * m) {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hm : IsVortex κ (realConnection g) fun z => z ^ m * Real.exp (g z)) {a : ℂ} (ha : a ≠ 0)
    (ham : ∀ j, 0 < j → j ≤ m → a ^ j ≠ 1) (hα : ∀ z, ‖α (a * z)‖ = ‖α z‖) (z : ℂ) :
    ‖α z‖ = ‖z‖ ^ m * Real.exp (g z) := by
  obtain ⟨P, u, hP, hu, hα', hI⟩ := h.exists_eq_mul_exp hκ
  have h1 : P.natDegree = m := by
    rw [hE] at hI
    exact_mod_cast (mul_left_cancel₀ Real.two_pi_pos.ne' hI).symm
  have h2 := eq_X_pow hP fun z => eq_zero_of_rotation hP ha (h1 ▸ ham) fun z hz => by
    have h3 := hα z
    rw [hα' z, hz, zero_mul, norm_zero, norm_eq_zero, hα'] at h3
    exact (mul_eq_zero.1 h3).resolve_right (exp_ne_zero _)
  rw [h1] at h2
  obtain ⟨f, -, hf, -⟩ := hm.exists_gauge hκ h hP.ne_zero (u := fun z => g z)
    (ofRealCLM.contDiff.comp hg) hu (fun z => by simp [h2]) hα'
  rw [hf, norm_mul, mul_comm I, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_pow, norm_real,
    Real.norm_eq_abs, Real.abs_exp]

/-- **Rigidity**: a near vortex that a rotation of large order nearly keeps is near the vortex with
all zeros at the centre. -/
theorem exists_forall_sub_le_of_rotation {κ : ℝ} (hκ : 0 < κ) {m : ℕ} {g : ℂ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hm : IsVortex κ (realConnection g) fun z => z ^ m * Real.exp (g z))
    {a : ℂ} (ha : a ≠ 0) (ham : ∀ j, 0 < j → j ≤ m → a ^ j ≠ 1) (K r' : ℝ) {r ε : ℝ} (hr : 0 < r)
    (hε : 0 < ε) :
    ∃ R ρ₀ : ℝ, 0 < R ∧ 0 < ρ₀ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ q α, IsNearVortex κ K ρ 0 R q α →
      ∫ z in ball 0 R, κ * (1 - ‖α z‖ ^ 2) ≤ 2 * Real.pi * m + 1 →
      ContinuousOn α (ball 0 (2 * r)) →
      (∀ z₀ ∈ ball (0 : ℂ) R, ∃ z ∈ ball z₀ R⁻¹, |‖α (a * z)‖ ^ 2 - ‖α z‖ ^ 2| ≤ R⁻¹) →
      2 * Real.pi * m - 1 ≤ ∫ z, discCutoff r z * (κ * (1 - ‖α z‖ ^ 2)) →
        ∀ z ∈ closedBall 0 r', |‖α z‖ - ‖z‖ ^ m * Real.exp (g z)| ≤ ε := by
  obtain ⟨R, ρ₀, hR, hρ₀, h⟩ := exists_forall_isNearVortex hκ K (2 * Real.pi * m + 1)
    (P := fun R N => ContinuousOn N (ball 0 (2 * r)) →
      (∀ z₀ ∈ ball (0 : ℂ) R, ∃ z ∈ ball z₀ R⁻¹, |N (a * z) ^ 2 - N z ^ 2| ≤ R⁻¹) →
      2 * Real.pi * m - 1 ≤ ∫ z, discCutoff r z * (κ * (1 - N z ^ 2)) →
        ∀ z ∈ closedBall (0 : ℂ) r', |N z - ‖z‖ ^ m * Real.exp (g z)| ≤ ε)
    fun R N q' α' hR h1 h2 h3 h4 => by
      by_contra! H
      have hR' : Tendsto (fun n => (R n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
      have hα' := h1.contDiff_section.continuous
      obtain ⟨P, u, hP, hu, hα, hI⟩ := h1.exists_eq_mul_exp hκ
      have h5 (z₀ : ℂ) : ‖α' (a * z₀)‖ = ‖α' z₀‖ := by
        choose! z hz hz' using fun n => (H n).2.1
        have h6 := hR.eventually_gt_atTop ‖z₀‖
        have h7 : Tendsto (fun n => z n z₀) atTop (𝓝 z₀) :=
          tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
            (h6.mono fun n hn => (hz n z₀ (by simpa using hn)).le) hR')
        have h8 {x : ℕ → ℂ} {x₀ : ℂ} (hx : Tendsto x atTop (𝓝 x₀)) :
            Tendsto (fun n => N n (x n)) atTop (𝓝 ‖α' x₀‖) :=
          (h4 (‖x₀‖ + 1)).tendsto_comp hα'.norm.continuousWithinAt (tendsto_nhdsWithin_iff.2
            ⟨hx, hx.eventually_mem (closedBall_mem_nhds_of_mem (by simp))⟩)
        have h9 := le_of_tendsto_of_tendsto (((h8 (h7.const_mul a)).pow 2).sub ((h8 h7).pow 2)).abs
          hR' (h6.mono fun n hn => hz' n z₀ (by simpa using hn))
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_eq_zero.1 (abs_nonpos_iff.1 h9))
      obtain ⟨n, hn, hn'⟩ := ((eventually_le_degree hκ h1 hI hr (h4 (2 * r))).and
        (Metric.tendstoUniformlyOn_iff.1 (h4 r') ε hε)).exists
      obtain ⟨h6, -, h7, z, hz, hz'⟩ := H n
      have h8 : m ≤ P.natDegree := by exact_mod_cast hn h6 m h7
      have h9 : P.natDegree ≤ m := by
        by_contra! h9
        have h10 : (m : ℝ) + 1 ≤ P.natDegree := by exact_mod_cast h9
        rw [hI] at h3
        nlinarith [Real.pi_gt_three]
      have h10 := hn' z hz
      rw [h1.norm_eq_of_rotation hκ (by rw [hI, le_antisymm h9 h8]) hg hm ha ham h5, dist_comm,
        Real.dist_eq] at h10
      exact h10.not_gt hz'
  refine ⟨R, ρ₀, hR, hρ₀, fun ρ hρ q α h1 h2 h3 h4 h5 => ?_⟩
  have h6 := h ρ hρ 0 q α h1 h2
  simp only [zero_add] at h6
  exact h6 h3.norm h4 h5

end SeibergWitten.PlaneVortex
