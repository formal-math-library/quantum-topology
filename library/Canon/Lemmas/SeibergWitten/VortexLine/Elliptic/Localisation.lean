/-
Vortices that return after a rotation stay near the orbit.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Shear.Localisation

/-!
# Vortices stay near an elliptic orbit

Without flow the places where the section of a solution is small stay at a bounded distance for
some time. If the section returns after a rotation, the images of such a place under the rotation
are near such places. There are few of them, as each carries energy; so they are near the orbit.

## Main results

* `SeibergWitten.VortexLine.exists_forall_exists_norm_sub_lt`: the section is small at few places.
* `SeibergWitten.VortexLine.exists_forall_norm_le_of_rotation`: **the section is nearly parallel
  away from the orbit.**
-/

open Complex Set Filter Metric MeasureTheory Topology SeibergWitten.PlaneVortex
open scoped Function

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ : ℝ}

/-- The section is small at few places. -/
theorem exists_forall_exists_norm_sub_lt (hκ : 0 < κ) (K : ℝ) (m : ℕ) :
    ∃ R r₀ ρ₀ : ℝ, ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → ∀ c s q α b,
      IsShearSolution κ K (2 * Real.pi * m + 1) c ρ r s q α b → ∀ t (z : ℕ → ℂ),
        (∀ i ≤ m, ‖z i‖ < 2 * r ∧ ‖α t (z i)‖ ≤ 1 / 2) →
          ∃ i j, i < j ∧ j ≤ m ∧ ‖z i - z j‖ < R := by
  obtain ⟨R, ρ₀, hR, hρ₀, h⟩ := exists_forall_le_energy hκ ((1 + κ) * (1 + K) ^ 2)
    (by positivity : 0 < (1 / (2 * (m + 1)) : ℝ))
  refine ⟨2 * R, R, max ρ₀ (2 * |K| + 1), fun r ρ hr hρ c s q α b hs t z hz => ?_⟩
  rw [max_le_iff] at hρ
  have hr0 := hR.trans_le hr
  have hρ1 : 1 ≤ ρ := by linarith [abs_nonneg K]
  have hK := hs.nonneg hr0 hρ1
  rw [abs_of_nonneg hK] at hρ
  have hKρ : K / ρ ^ 2 < 1 - (1 / 2) ^ 2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have h1 (i : ℕ) (hi : i ≤ m) := hs.norm_lt hKρ (hz i hi).1 (hz i hi).2
  by_contra! H
  have h2 : Set.Pairwise (Finset.range (m + 1)) (Disjoint on fun i => ball (z i) R) := by
    intro i hi j hj hij
    rw [Finset.coe_range, mem_Iio, Nat.lt_succ_iff] at hi hj
    refine ball_disjoint_ball ?_
    rw [dist_eq_norm]
    obtain h3 | h3 := hij.lt_or_gt
    · linarith [H i j h3 hj]
    · rw [norm_sub_rev]
      linarith [H j i h3 hi]
  have hn (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :=
    hs.isNearVortex hκ hr0 hρ1 t (h1 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) hr
  have h3 := hs.energy_le t (⋃ i ∈ Finset.range (m + 1), ball (z i) R)
    (Finset.measurableSet_biUnion _ fun i _ => measurableSet_ball)
    (iUnion₂_subset fun i hi w hw => by
      have h4 := h1 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
      have h5 := norm_add_le (w - z i) (z i)
      rw [sub_add_cancel] at h5
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_ball_zero_iff]
      linarith)
  rw [integral_biUnion_finset _ (fun i _ => measurableSet_ball) h2
    fun i hi => (hn i hi).1.integrableOn] at h3
  have h4 := Finset.card_nsmul_le_sum (Finset.range (m + 1)) _ (2 * Real.pi - 1 / (2 * (m + 1)))
    fun i hi => h ρ hρ.1 (z i) (q t) (α t) (hn i hi).1 ((hz i (Nat.lt_succ_iff.1
      (Finset.mem_range.1 hi))).2.trans (by
        rw [le_sub_comm, div_le_iff₀ (by positivity)]
        linarith [m.cast_nonneg (α := ℝ)]))
  rw [Finset.card_range, nsmul_eq_mul] at h4
  push_cast at h4
  have h5 : ((m : ℝ) + 1) * (1 / (2 * (m + 1))) = 1 / 2 := by field_simp
  linarith [Real.pi_gt_three]

/-- Without flow, the places where the section is small stay at a bounded distance for some time. -/
theorem exists_forall_exists_norm_sub_le (hκ : 0 < κ) (K E l : ℝ) :
    ∃ D r₀ ρ₀ : ℝ, 0 ≤ D ∧ ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → ∀ s q α b, IsShearSolution κ K E 0 ρ r s q α b →
      ∀ t z, ‖z‖ < 2 * r → ‖α t z‖ ≤ 1 / 2 →
        ∃ w, ‖w‖ < 2 * r ∧ ‖w - z‖ ≤ D ∧ ‖α (t + l) w‖ ≤ 1 / 2 := by
  obtain ⟨R, τ₀, r₀, ρ₀, hR, hτ₀, h⟩ := exists_forall_exists_flow hκ le_rfl K E
  obtain ⟨n, hn⟩ := exists_nat_ge (|l| / τ₀)
  refine ⟨(n + 1) * R, r₀, ρ₀, by positivity, fun r ρ hr hρ s q α b hs t z hz hα => ?_⟩
  have h1 (j : ℕ) : ∃ w, ‖w‖ < 2 * r ∧ ‖w - z‖ ≤ j * R ∧ ‖α (t + j * (l / (n + 1))) w‖ ≤ 1 / 2 := by
    induction j with
    | zero => exact ⟨z, hz, by simp, by simpa using hα⟩
    | succ j ih =>
      obtain ⟨w, hw, hwz, hα⟩ := ih
      obtain ⟨w', hw', hww', hα'⟩ := h r ρ hr hρ s q α b hs _ (l / (n + 1)) w (by
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < n + 1), div_le_iff₀ (by positivity)]
        rw [div_le_iff₀ hτ₀] at hn
        linarith) hw hα
      have h2 : shearFlow 0 (l / (n + 1)) w = w := by simp [shearFlow]
      rw [h2] at hww'
      refine ⟨w', hw', ?_, ?_⟩
      · have h3 := norm_sub_le_norm_sub_add_norm_sub w' w z
        push_cast
        linarith
      · rwa [add_assoc, ← add_one_mul, ← Nat.cast_succ] at hα'
  obtain ⟨w, hw, hwz, hα'⟩ := h1 (n + 1)
  push_cast at hwz hα'
  rw [mul_div_cancel₀ _ (by positivity)] at hα'
  exact ⟨w, hw, hwz, hα'⟩

/-- **The section is nearly parallel away from the orbit**, if it returns after a rotation of large
order. -/
theorem exists_forall_norm_le_of_rotation (hκ : 0 < κ) (K l : ℝ) {m : ℕ} {a : ℂ} (ha : ‖a‖ = 1)
    (ham : ∀ j, 0 < j → j ≤ m → a ^ j ≠ 1) {ε : ℝ} (hε : ε < 1) :
    ∃ C r₀ ρ₀ : ℝ, ∀ r ρ, r₀ ≤ r → ρ₀ ≤ ρ → ∀ s q α b,
      IsShearSolution κ K (2 * Real.pi * m + 1) 0 ρ r s q α b →
      (∀ t z, ‖z‖ < 2 * r → ‖α (t + l) z‖ = ‖α t (a * z)‖) →
        ∀ t z, ‖z‖ < 2 * r → ‖α t z‖ ≤ ε → ‖z‖ ≤ C := by
  obtain ⟨R, r₁, ρ₁, hR⟩ := exists_forall_exists_norm_sub_lt hκ K m
  obtain ⟨D, r₂, ρ₂, hD, h⟩ := exists_forall_exists_norm_sub_le hκ K (2 * Real.pi * m + 1) l
  obtain ⟨R', r₃, ρ₃, -, hR'⟩ := exists_forall_exists_half hκ K (2 * Real.pi * m + 1) hε
  obtain ⟨δ, hδ, hδ0⟩ : ∃ δ : ℝ, (∀ j ∈ Finset.Icc 1 m, δ < ‖1 - a ^ j‖) ∧ 0 < δ :=
    (((Finset.eventually_all _).2 fun j hj => (continuous_id.tendsto (0 : ℝ)).eventually_lt_const
      (norm_pos_iff.2 (sub_ne_zero.2 (ham j (Finset.mem_Icc.1 hj).1
        (Finset.mem_Icc.1 hj).2).symm))).filter_mono nhdsWithin_le_nhds |>.and
          (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  refine ⟨(R + 2 * m * D) / δ + R', max r₁ (max r₂ r₃), max ρ₁ (max ρ₂ ρ₃),
    fun r ρ hr hρ s q α b hs hl t z₀ hz₀ hα₀ => ?_⟩
  simp only [max_le_iff] at hr hρ
  obtain ⟨z, hz, hzz₀, hα⟩ := hR' r ρ hr.2.2 hρ.2.2 0 s q α b hs t z₀ hz₀ hα₀
  have h1 (j : ℕ) : ∃ w, (‖w‖ < 2 * r ∧ ‖α t w‖ ≤ 1 / 2) ∧ ‖w - a ^ j * z‖ ≤ j * D := by
    induction j with
    | zero => exact ⟨z, ⟨hz, hα⟩, by simp⟩
    | succ j ih =>
      obtain ⟨w, ⟨hw, hα⟩, hwz⟩ := ih
      obtain ⟨w', hw', hww', hα'⟩ := h r ρ hr.2.1 hρ.2.1 s q α b hs t w hw hα
      refine ⟨a * w', ⟨by rwa [norm_mul, ha, one_mul], by rwa [← hl t w' hw']⟩, ?_⟩
      have h2 := norm_sub_le_norm_sub_add_norm_sub w' w (a ^ j * z)
      rw [pow_succ', mul_assoc, ← mul_sub, norm_mul, ha, one_mul]
      push_cast
      linarith
  choose w hw hwz using h1
  obtain ⟨i, j, hij, hj, hR⟩ := hR r ρ hr.1 hρ.1 0 s q α b hs t w fun i _ => hw i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have h2 := hδ (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have h3 : ‖a ^ i * z - a ^ (i + k + 1) * z‖ = ‖1 - a ^ (k + 1)‖ * ‖z‖ := by
    rw [add_assoc, pow_add, mul_assoc, ← mul_sub, norm_mul, norm_pow, ha, one_pow, one_mul,
      ← one_sub_mul, norm_mul]
  have h4 : ‖a ^ i * z - a ^ (i + k + 1) * z‖ ≤ R + 2 * m * D := by
    have h5 := norm_sub_le_norm_sub_add_norm_sub (a ^ i * z) (w i) (a ^ (i + k + 1) * z)
    have h6 := norm_sub_le_norm_sub_add_norm_sub (w i) (w (i + k + 1)) (a ^ (i + k + 1) * z)
    have h7 := hwz i
    have h8 := hwz (i + k + 1)
    rw [norm_sub_rev] at h7
    have h9 : (i : ℝ) ≤ m := by exact_mod_cast (by omega : i ≤ m)
    have h10 : ((i + k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hj
    have h11 := mul_le_mul_of_nonneg_right h9 hD
    have h12 := mul_le_mul_of_nonneg_right h10 hD
    linarith
  have h5 : ‖z‖ ≤ (R + 2 * m * D) / δ := by
    rw [le_div_iff₀ hδ0, mul_comm]
    exact (mul_le_mul_of_nonneg_right h2.le (norm_nonneg z)).trans (h3 ▸ h4)
  have h6 := norm_sub_norm_le z₀ z
  rw [norm_sub_rev] at h6
  linarith

end SeibergWitten.VortexLine
