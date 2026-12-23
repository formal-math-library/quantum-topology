import Canon.Lemmas.SurfaceSubgroups.GoodPants.FootBump
import Canon.Lemmas.SurfaceSubgroups.GoodPants.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Equidistribution of the feet of good pants

Weighted slots whose sums against periodised test functions are counts of feet in windows are
equidistributed on the tori of periods with an exponentially small error, so they can be glued
with shears `ε / R` from one, and there is a slot at every place of an axis of positive weight.

## Main results

* `Hyperbolic.GoodPants.isEquidistributed_of_tentSum`: tents give cells.
* `Hyperbolic.GoodPants.exists_isEquidistributed`: the equidistribution.
* `Hyperbolic.GoodPants.exists_slot_near`: a slot near every position.
-/

open Complex Matrix MatrixGroups MeasureTheory Set Topology Finset Filter
open SurfaceSubgroups.Matching
open scoped Pointwise Matrix.Norms.Elementwise

noncomputable section

namespace Hyperbolic.GoodPants

variable {Γ : Subgroup SL(2, ℂ)}

/-- A cell lies in its closed box and contains its open box. -/
theorem fract_floor_eq_iff_box {n : ℕ} [NeZero n] (u p : ℝ) (i : Fin n) :
    (⌊Int.fract (u + p) * n⌋₊ = (i : ℕ) →
        ∃ k : ℤ, u + k ∈ Set.Icc ((i : ℝ) / n - p) ((i : ℝ) / n - p + 1 / n)) ∧
      ((∃ k : ℤ, u + k ∈ Set.Ioo ((i : ℝ) / n - p) ((i : ℝ) / n - p + 1 / n)) →
        ⌊Int.fract (u + p) * n⌋₊ = (i : ℕ)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := (floor_fract_eq_iff (n := n) _ _).1 h
    refine ⟨-⌊u + p⌋, ?_, ?_⟩ <;> rw [Int.fract] at h1 h2 <;> push_cast
    · linarith
    · rw [add_div] at h2; linarith
  · rintro ⟨k, h1, h2⟩
    refine (floor_fract_eq_iff (n := n) _ _).2 ?_
    have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
    have h0 : (0 : ℝ) ≤ (i : ℝ) / n := by positivity
    have h1' : ((i : ℝ) + 1) / n ≤ 1 := (div_le_one hn).2 hi
    rw [add_div] at h1' ⊢
    have e : Int.fract (u + p) = u + k + p := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, -k, by push_cast; ring⟩
    rw [e]
    constructor <;> linarith

open Classical in
/-- **Tents give cells.** -/
theorem isEquidistributed_of_tentSum (F : WeightedFeet Γ) {n m K : ℕ} [NeZero n] [NeZero m]
    (hK : 32 ≤ K)
    (h : ∀ a, ∃ P E : ℝ, E * K ≤ P ∧ ∀ x y,
      |tentSum {s | F.axis s = a} F.weight F.foot (n * K) (m * K) x y - P| ≤ E) :
    F.IsEquidistributed n m (16 / K) := by
  intro a p k
  obtain ⟨P, E, hEP, h⟩ := h a
  set S : Finset F.Slot := {s | F.axis s = a}
  have hn := NeZero.pos n
  have hm := NeZero.pos m
  have hw : ∀ s ∈ S, 0 ≤ F.weight s := fun s _ => F.weight_nonneg s
  have hK' : (32 : ℝ) ≤ K := by exact_mod_cast hK
  have hE : 0 ≤ E := (abs_nonneg _).trans (h 0 0)
  have hP : 0 ≤ P := le_trans (by positivity) hEP
  have htot := abs_le.1 (abs_total_sub_le S F.weight F.foot (Q₁ := n * K) (Q₂ := m * K)
    (le_trans (by omega) (Nat.le_mul_of_pos_left K hn))
    (le_trans (by omega) (Nat.le_mul_of_pos_left K hm)) h)
  have hmass : F.mass a = ∑ s ∈ S, F.weight s := by
    simp [WeightedFeet.mass, WeightedFeet.massWhere, S]
  have hnm : (0 : ℝ) < (n : ℝ) * m := by positivity
  have hlo : (K : ℝ) ^ 2 * (P - E) ≤ F.mass a / (n * m) := by
    rw [le_div_iff₀ hnm, hmass]
    push_cast at htot
    linarith
  have hhi : F.mass a / (n * m) ≤ (K : ℝ) ^ 2 * (P + E) := by
    rw [div_le_iff₀ hnm, hmass]
    push_cast at htot
    linarith
  have hKE : ((K : ℝ) + 3) ^ 2 * (P + E) ≤ (K : ℝ) ^ 2 * (P - E) * (1 + 16 / K) := by
    rw [show (K : ℝ) ^ 2 * (P - E) * (1 + 16 / K) = (K * (K + 16)) * (P - E) by field_simp]
    have h5 : 0 ≤ (8 * (K : ℝ) ^ 2 - 31 * K - 9) * P := mul_nonneg (by nlinarith) hP
    have h6 : ((K : ℝ) + 3) ^ 2 * (E * K) + K * (K + 16) * (E * K) ≤
        ((K : ℝ) + 3) ^ 2 * P + K * (K + 16) * P := by gcongr
    nlinarith
  have hKE' : (K : ℝ) ^ 2 * (P + E) * (1 - 16 / K) ≤ ((K : ℝ) - 1) ^ 2 * (P - E) := by
    rw [show (K : ℝ) ^ 2 * (P + E) * (1 - 16 / K) = (K * (K - 16)) * (P + E) by field_simp]
    have h5 : 0 ≤ (12 * (K : ℝ) ^ 2 + 19 * K - 1) * P := mul_nonneg (by nlinarith) hP
    have h6 : (K : ℝ) * (K - 16) * (E * K) + ((K : ℝ) - 1) ^ 2 * (E * K) ≤
        (K : ℝ) * (K - 16) * P + ((K : ℝ) - 1) ^ 2 * P := by
      have : (0 : ℝ) ≤ K * (K - 16) := mul_nonneg (by linarith) (by linarith)
      gcongr
    nlinarith
  have hcell : ∀ q, cell n m (q + p) = k ↔
      ⌊Int.fract (q.1 + p.1) * n⌋₊ = (k.1 : ℕ) ∧ ⌊Int.fract (q.2 + p.2) * m⌋₊ = (k.2 : ℕ) :=
    fun q => by simp [cell, Prod.ext_iff, Fin.ext_iff]
  constructor
  · calc F.mass a / (n * m) * (1 - 16 / K) ≤ (K : ℝ) ^ 2 * (P + E) * (1 - 16 / K) :=
          mul_le_mul_of_nonneg_right hhi (by
            rw [sub_nonneg, div_le_one (by linarith)]; linarith)
      _ ≤ ((K : ℝ) - 1) ^ 2 * (P - E) := hKE'
      _ ≤ _ := le_box_of_tents S F.weight F.foot hw hn hm (by omega)
          (fun x y => by linarith [(abs_le.1 (h x y)).1]) ((k.1 : ℝ) / n - p.1)
          ((k.2 : ℝ) / m - p.2)
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun s hs => ?_) fun s _ _ => F.weight_nonneg s
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        exact ⟨hs.1, (hcell _).2 ⟨(fract_floor_eq_iff_box _ _ _).2 hs.2.1,
          (fract_floor_eq_iff_box _ _ _).2 hs.2.2⟩⟩
  · calc F.massWhere a (fun q => cell n m (q + p) = k) ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (t := {s ∈ S |
            (∃ j : ℤ, (F.foot s).1 + j ∈
                Set.Icc ((k.1 : ℝ) / n - p.1) ((k.1 : ℝ) / n - p.1 + 1 / n)) ∧
              ∃ j : ℤ, (F.foot s).2 + j ∈
                Set.Icc ((k.2 : ℝ) / m - p.2) ((k.2 : ℝ) / m - p.2 + 1 / m)}) (fun s hs => ?_)
            fun s _ _ => F.weight_nonneg s
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          have h' := (hcell _).1 hs.2
          exact ⟨hs.1, (fract_floor_eq_iff_box _ _ _).1 h'.1, (fract_floor_eq_iff_box _ _ _).1 h'.2⟩
      _ ≤ ((K : ℝ) + 3) ^ 2 * (P + E) := box_le_of_tents S F.weight F.foot hw hn hm (by omega)
          (fun x y => by linarith [(abs_le.1 (h x y)).2]) _ _
      _ ≤ (K : ℝ) ^ 2 * (P - E) * (1 + 16 / K) := hKE
      _ ≤ _ := mul_le_mul_of_nonneg_right hlo (by positivity)

/-- Moving the frame along the axis multiplies the foot coordinate. -/
theorem footTest_recentre_axisShift (R : ℝ) (v z : ℂ) (χ φ : ℂ → ℝ) (b g : SL(2, ℂ)) :
    footTest R v χ φ (recentre R ((g * axisShift z)⁻¹ * b * (g * axisShift z))) =
      footTest R v χ (fun x => φ (exp (-z) * x)) (recentre R (g⁻¹ * b * g)) := by
  have e : (g * axisShift z)⁻¹ * b * (g * axisShift z) =
      (axisShift z)⁻¹ * (g⁻¹ * b * g) * axisShift z := by group
  rw [e]
  generalize g⁻¹ * b * g = M
  simp only [footTest, footCoord, scaledTrace₂, scaledTrace₃, coe_recentre, axisShift_conj]
  simp [mul_div_assoc]

/-- The sums of periodised test functions at the feet on an axis count feet in windows. -/
def IsUnfolded (F : WeightedFeet Γ) (R : ℝ) (χ : ℂ → ℝ) (v : F.Axis → ℂ)
    (g : F.Axis → SL(2, ℂ)) (w : F.Axis → ℝ) : Prop :=
  ∀ a (φ : ℂ → ℝ) (r : ℝ), 0 < r → (∀ z, φ z ≠ 0 → r ≤ ‖z‖ ∧ ‖z‖ ≤ r⁻¹) →
    (open Classical in ∑ s with F.axis s = a,
      F.weight s * ∑' k : ℤ, φ (exp (F.position s + k * F.period a))) =
      w a * ∑' b : Γ, footTest R (v a) χ φ (recentre R ((g a)⁻¹ * b * g a))

open Classical in
/-- On unfolded slots the sum against a translate of a product of periodic tents is a count. -/
theorem tentSum_eq {F : WeightedFeet Γ} {R : ℝ} {χ : ℂ → ℝ} {v : F.Axis → ℂ}
    {g : F.Axis → SL(2, ℂ)} {w : F.Axis → ℝ} (hU : IsUnfolded F R χ v g w) {a : F.Axis}
    {Q₁ Q₂ : ℕ} (hQ₁ : 2 ≤ Q₁) (hQ₂ : 2 ≤ Q₂)
    (hsmall : ‖F.period a‖ / Q₁ + 2 * Real.pi / Q₂ ≤ 1 / 16) (x y : ℝ) :
    ∃ h : SL(2, ℂ), tentSum {s | F.axis s = a} F.weight F.foot Q₁ Q₂ x y =
      w a * ∑' b : Γ, footTest R (v a) χ (footBump (F.period a) Q₁ Q₂)
        (recentre R (h⁻¹ * b * h)) := by
  set τ := F.period a
  have hτ : τ.re ≠ 0 := (F.period_re_pos a).ne'
  set t : ℂ := (x : ℂ) * τ + (y : ℂ) * (2 * Real.pi * I) with ht
  refine ⟨g a * axisShift t, ?_⟩
  have hshift : ∀ b : Γ, footTest R (v a) χ (footBump τ Q₁ Q₂)
      (recentre R ((g a * axisShift t)⁻¹ * b * (g a * axisShift t))) =
      footTest R (v a) χ (fun ζ => footBump τ Q₁ Q₂ (exp (-t) * ζ))
        (recentre R ((g a)⁻¹ * b * g a)) := fun b => footTest_recentre_axisShift ..
  simp only [hshift]
  have hT := Real.exp_pos t.re
  rw [← hU a (fun ζ => footBump τ Q₁ Q₂ (exp (-t) * ζ))
    (min (Real.exp t.re / 2) (Real.exp (-t.re) / 2)) (lt_min (by positivity) (by positivity))]
  · refine sum_congr rfl fun s hs => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    have e : ∀ k : ℤ, exp (-t) * exp (F.position s + k * τ) =
        exp (F.position s - t + k * τ) := fun k => by
      rw [← Complex.exp_add]; ring_nf
    simp only [τ] at e
    simp only [e]
    rw [tsum_footBump hτ hQ₁ hQ₂ hsmall, WeightedFeet.foot, hs]
    have hc : coords τ (F.position s - t) = coords τ (F.position s) - (x, y) := by
      rw [eq_sub_iff_add_eq, ← coords_combination hτ x y, ← coords_add, ← ht, sub_add_cancel]
    rw [hc]
    rfl
  · intro z hz
    have h8 := norm_sub_one_le_of_footBump_ne_zero hτ (by omega) (by omega) hsmall hz
    have h1 : 1 / 2 ≤ ‖exp (-t) * z‖ ∧ ‖exp (-t) * z‖ ≤ 2 := by
      have p := norm_le_norm_add_norm_sub' (exp (-t) * z) (1 : ℂ)
      have p' := norm_sub_norm_le (1 : ℂ) (1 - exp (-t) * z)
      rw [sub_sub_cancel, norm_one, norm_sub_rev] at p'
      rw [norm_one] at p
      exact ⟨by linarith, by linarith⟩
    rw [norm_mul, Complex.norm_exp, neg_re, Real.exp_neg] at h1
    rw [inv_mul_eq_div, le_div_iff₀ hT, div_le_iff₀ hT] at h1
    refine ⟨(min_le_left _ _).trans (by linarith), ?_⟩
    refine le_inv_of_le_inv₀ (lt_min (by positivity) (by positivity))
      ((min_le_right _ _).trans ?_)
    rw [Real.exp_neg]
    calc (Real.exp t.re)⁻¹ / 2 = (2 * Real.exp t.re)⁻¹ := by
          rw [_root_.mul_inv_rev, div_eq_mul_inv]
      _ ≤ ‖z‖⁻¹ := inv_anti₀ (by linarith) h1.2

/-- The balanced sets of parameter `5000` have positive volume. -/
theorem measure_balanced_pos [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)]
    (μ : Measure SL(2, ℂ)) [μ.IsHaarMeasure] {R : ℝ} (hR : 10 ≤ R) :
    0 < μ.real (balanced R 5000) := by
  obtain ⟨X, hX, -⟩ :=
    exists_mem_balanced_footCoord_eq_one hR (v := 1) (by norm_num : ‖(1 : ℂ) - 1‖ ≤ 1 / 4)
  have hN := Real.exp_pos (R / 2)
  set O : Set SL(2, ℂ) := {Y | (∀ i j, ‖Y.1 i j‖ < 5000 * Real.exp (R / 2)) ∧
    Real.exp (R / 2) / 5000 < ‖Y.1 1 1‖} with hO
  have hOo : IsOpen O := by
    simp only [hO, Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_lt (continuous_entry i j).norm continuous_const).inter
      (isOpen_lt continuous_const (continuous_entry 1 1).norm)
  have hmem : X ∈ O := ⟨fun i j => (hX.1 i j).trans_lt (by linarith),
    lt_of_lt_of_le (div_lt_div_of_pos_left hN (by norm_num) (by norm_num)) hX.2⟩
  have hsub : O ⊆ balanced R 5000 := fun Y hY => ⟨fun i j => (hY.1 i j).le, hY.2.le⟩
  rw [Measure.real]
  exact ENNReal.toReal_pos
    (((hOo.measure_pos μ ⟨X, hmem⟩).trans_le (measure_mono hsub)).ne')
    (isCompact_balanced R _).measure_lt_top.ne

/-- The quantities that must be small for large `R`. -/
theorem eventually_small {q δ : ℝ} (hδ : 0 < δ) (hδq : 8 * δ ≤ q) (A B : ℝ) {β ε : ℝ}
    (hβ : 0 < β) (hε : 0 < ε) :
    ∀ᶠ R in atTop, A * R * Real.exp ((7 * δ - q) * R) ≤ β ∧
      B * R ^ 2 * Real.exp (-δ * R) ≤ ε ∧ 64 ≤ Real.exp (δ * R) := by
  have h1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (q - 7 * δ) (by linarith)
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 δ hδ
  have h3 : Tendsto (fun R : ℝ => Real.exp (δ * R)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hδ)
  filter_upwards [(h1.const_mul A).eventually_le_const (u := β) (by simpa using hβ),
    (h2.const_mul B).eventually_le_const (u := ε) (by simpa using hε),
    h3.eventually_ge_atTop 64] with R e1 e2 e3
  rw [Real.rpow_one, ← mul_assoc, show -(q - 7 * δ) * R = (7 * δ - q) * R by ring] at e1
  rw [Real.rpow_two, ← mul_assoc] at e2
  exact ⟨e1, e2, e3⟩

/-- A bump supported near one is supported in an annulus. -/
theorem norm_bounds_of_near_one {z : ℂ} (h : ‖z - 1‖ ≤ 1 / 8) : 7 / 8 ≤ ‖z‖ ∧ ‖z‖ ≤ 9 / 8 := by
  have p := norm_le_norm_add_norm_sub' z (1 : ℂ)
  have p' := norm_sub_norm_le (1 : ℂ) (1 - z)
  rw [sub_sub_cancel, norm_one, norm_sub_rev] at p'
  rw [norm_one] at p
  exact ⟨by linarith, by linarith⟩

open Classical in
/-- The count of the unit bump bounds the weight of an axis from below. -/
theorem le_mass_of_count {F : WeightedFeet Γ} {R : ℝ} {χ : ℂ → ℝ} {v : F.Axis → ℂ}
    {g : F.Axis → SL(2, ℂ)} {w : F.Axis → ℝ} (hU : IsUnfolded F R χ v g w) {a : F.Axis}
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hper : c₀ ≤ (F.period a).re) (hw : 0 ≤ w a) {S : ℝ}
    (hS : S ≤ ∑' b : Γ,
      footTest R (v a) χ (plateau (1 / 8)) (recentre R ((g a)⁻¹ * b * g a))) :
    w a * S ≤ (1 / c₀ + 1) * F.mass a := by
  have h8 : (0 : ℝ) < 1 / 8 := by norm_num
  have hUa := hU a (plateau (1 / 8)) (1 / 2) (by norm_num) fun z hz => by
    obtain ⟨h1, h2⟩ := norm_bounds_of_near_one (norm_sub_one_le_of_plateau_ne_zero h8 hz)
    exact ⟨by linarith, by norm_num; linarith⟩
  refine (mul_le_mul_of_nonneg_left hS hw).trans (hUa.symm.trans_le ?_)
  simp only [WeightedFeet.mass, WeightedFeet.massWhere, and_true, mul_sum]
  refine sum_le_sum fun s hs => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [mul_comm (1 / c₀ + 1)]
  exact mul_le_mul_of_nonneg_left (tsum_plateau_le hc₀ (hs ▸ hper) h8 le_rfl _)
    (F.weight_nonneg s)

/-- The Lipschitz constant of the bumps in terms of the grid. -/
theorem lipschitz_bound {c₀ ρ R e Q T : ℝ} (hc₀ : 0 < c₀) (hρ : 0 < ρ) (hR : 1 ≤ R) (he : 1 ≤ e)
    (hQ : Q ≤ 4 * e ^ 2) (hT : T ≤ 4 * R) (hT0 : 0 ≤ T) :
    (16 + 2 / ρ + 2 * (Q / c₀ + Q * (1 + T / c₀))) + 1 ≤
      (17 + 2 / ρ + 10 * (1 / c₀ + 1)) * (R * (4 * e ^ 2)) := by
  have h2 : 1 ≤ R * (4 * e ^ 2) := one_le_mul_of_one_le_of_one_le hR (by nlinarith)
  have h3 : 17 + 2 / ρ ≤ (17 + 2 / ρ) * (R * (4 * e ^ 2)) :=
    le_mul_of_one_le_right (by positivity) h2
  have h4 : 1 / c₀ + 1 + T / c₀ ≤ 5 * (1 / c₀ + 1) * R := by
    have h5 : T * (1 / c₀) ≤ 4 * R * (1 / c₀) := mul_le_mul_of_nonneg_right hT (by positivity)
    have h6 : 1 * (1 / c₀ + 1) ≤ R * (1 / c₀ + 1) := mul_le_mul_of_nonneg_right hR (by positivity)
    rw [div_eq_mul_one_div T c₀]
    linarith
  have h7 : Q * (1 / c₀ + 1 + T / c₀) ≤ 4 * e ^ 2 * (5 * (1 / c₀ + 1) * R) :=
    mul_le_mul hQ h4 (by positivity) (by positivity)
  have h8 : Q / c₀ + Q * (1 + T / c₀) = Q * (1 / c₀ + 1 + T / c₀) := by ring
  rw [h8]
  linarith

open Classical in
/-- Sums against translated tents are within the error of the count of a window. -/
theorem abs_tentSum_sub_count_le {F : WeightedFeet Γ} {R ρ c₀ c J E L : ℝ} {v : F.Axis → ℂ}
    {g : F.Axis → SL(2, ℂ)} {w : F.Axis → ℝ} (hU : IsUnfolded F R (plateau ρ) v g w)
    {a : F.Axis} {Q : ℕ} (hQ : 2 ≤ Q)
    (hsmall : ‖F.period a‖ / Q + 2 * Real.pi / Q ≤ 1 / 16) (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 8)
    (hc₀ : 0 < c₀) (hper : c₀ ≤ (F.period a).re) (hw : 0 ≤ w a)
    (hL : 8 + 2 * ((Q : ℝ) / c₀ + Q * (1 + ‖F.period a‖ / c₀)) ≤ L ∧ 2 / ρ ≤ L)
    (hA : w a ≠ 0 → ∀ h : SL(2, ℂ), ∀ φ : ℂ → ℝ, (∀ z, φ z ≠ 0 → 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10) →
      (∀ z, |φ z| ≤ 1) → (∀ z z', |φ z - φ z'| ≤ L * ‖z - z'‖) →
      (∀ z, plateau ρ z ≠ 0 → ‖z - 1‖ ≤ 1 / 8) → (∀ z, |plateau ρ z| ≤ 1) →
      (∀ z z', |plateau ρ z - plateau ρ z'| ≤ L * ‖z - z'‖) →
      φ = footBump (F.period a) Q Q →
      |(∑' b : Γ, footTest R (v a) (plateau ρ) φ (recentre R (h⁻¹ * b * h))) - c * J| ≤ E)
    (x y : ℝ) :
    |tentSum {s | F.axis s = a} F.weight F.foot Q Q x y - w a * (c * J)| ≤ w a * E := by
  set τ := F.period a
  have hτ : τ.re ≠ 0 := (F.period_re_pos a).ne'
  obtain ⟨h, hh⟩ := tentSum_eq hU hQ hQ hsmall x y
  rw [hh, ← mul_sub, abs_mul, abs_of_nonneg hw]
  rcases eq_or_ne (w a) 0 with h0 | h0
  · simp [h0]
  refine mul_le_mul_of_nonneg_left (hA h0 h _ (fun z hz => ?_) (abs_footBump_le_one _ _ _)
    (fun z z' => ?_) (fun z hz => (norm_sub_one_le_of_plateau_ne_zero hρ hz).trans hρ')
    (abs_plateau_le_one _) (fun z z' => ?_) rfl) hw
  · obtain ⟨h1, h2⟩ := norm_bounds_of_near_one
      (norm_sub_one_le_of_footBump_ne_zero hτ (by omega) (by omega) hsmall hz)
    exact ⟨by linarith, by linarith⟩
  · exact (abs_footBump_sub_le hc₀ hper (by omega) (by omega) hsmall z z').trans
      (mul_le_mul_of_nonneg_right hL.1 (norm_nonneg _))
  · exact (abs_plateau_sub_le hρ z z').trans (mul_le_mul_of_nonneg_right hL.2 (norm_nonneg _))

/-- The error on the fine grid is small against the weight of an axis. -/
theorem key_bound {C M R e q δ β V N Q L : ℝ} (hC : 0 ≤ C) (hL0 : 0 ≤ L + 1)
    (hM : 0 ≤ M) (hR : 0 ≤ R) (hV : 0 ≤ V) (hN' : N + 1 ≤ 4 * e) (hQ0 : 0 ≤ Q)
    (hQ : Q ≤ 4 * e ^ 2) (he : e = Real.exp (δ * R)) (hL : L + 1 ≤ M * (R * (4 * e ^ 2)))
    (hs : C * M * 1024 * R * Real.exp ((7 * δ - q) * R) ≤ β) :
    (N + 1) * (C * (L + 1) * Real.exp (-(q * R)) * V) * (Q * Q) ≤ β * V := by
  have he0 : 0 ≤ e := he ▸ (Real.exp_pos _).le
  calc (N + 1) * (C * (L + 1) * Real.exp (-(q * R)) * V) * (Q * Q)
      ≤ (4 * e) * (C * (M * (R * (4 * e ^ 2))) * Real.exp (-(q * R)) * V) *
          ((4 * e ^ 2) * (4 * e ^ 2)) := by gcongr
    _ = C * M * 256 * R * (e ^ 7 * Real.exp (-(q * R))) * V := by ring
    _ ≤ C * M * 1024 * R * (e ^ 7 * Real.exp (-(q * R))) * V := by gcongr; norm_num
    _ ≤ β * V := by
      refine mul_le_mul_of_nonneg_right ?_ hV
      rwa [he, ← Real.exp_nat_mul, ← Real.exp_add, show ((7 : ℕ) : ℝ) * (δ * R) + -(q * R) =
        (7 * δ - q) * R by push_cast; ring]

variable [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] {μ : Measure SL(2, ℂ)}
  [μ.IsHaarMeasure]

omit [BorelSpace SL(2, ℂ)] in
/-- The balanced sets grow with their parameter. -/
theorem measureReal_balanced_le {R C C' : ℝ} (h : C ≤ C') :
    μ.real (balanced R C) ≤ μ.real (balanced R C') := by
  refine measureReal_mono (fun Y hY => ⟨fun i j => (hY.1 i j).trans ?_, ?_⟩)
    (isCompact_balanced R _).measure_lt_top.ne
  · exact mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
  · rcases le_or_gt C 0 with h' | h'
    · exfalso
      have h2 : ∀ i j, ‖Y.1 i j‖ ≤ 0 := fun i j =>
        (hY.1 i j).trans (mul_nonpos_of_nonpos_of_nonneg h' (Real.exp_pos _).le)
      have h3 := Y.2
      rw [Matrix.det_fin_two, norm_le_zero_iff.1 (h2 0 0), norm_le_zero_iff.1 (h2 0 1)] at h3
      simp at h3
    · exact (div_le_div_of_nonneg_left (Real.exp_pos _).le h' h).trans hY.2

omit [BorelSpace SL(2, ℂ)] [μ.IsHaarMeasure] in
/-- The count of the unit bump is a definite fraction of the volume. -/
theorem le_count_plateau {R ρ c k q C V V' : ℝ} {v : ℂ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 8)
    (hv : ‖v - 1‖ ≤ 1 / 4) {g : SL(2, ℂ)}
    (hA : ∀ (L : ℝ) (χ φ : ℂ → ℝ), ‖v - 1‖ ≤ 1 / 4 → 0 ≤ L →
      (∀ z, φ z ≠ 0 → 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10) → (∀ z, |φ z| ≤ 1) →
      (∀ z z', |φ z - φ z'| ≤ L * ‖z - z'‖) →
      (∀ z, χ z ≠ 0 → ‖z - 1‖ ≤ 1 / 8) → (∀ z, |χ z| ≤ 1) →
      (∀ z z', |χ z - χ z'| ≤ L * ‖z - z'‖) →
      |(∑' b : Γ, footTest R v χ φ (recentre R (g⁻¹ * b * g))) - c * footIntegral μ R v χ φ| ≤
        C * (L + 1) * Real.exp (-(q * R)) * V)
    (hC : ∀ χ φ : ℂ → ℝ, ‖v - 1‖ ≤ 1 / 4 → Measurable χ → Measurable φ → (∀ z, 0 ≤ φ z) →
      (∀ z, 0 ≤ χ z) → (∀ z, φ z ≠ 0 → 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10) → (∀ z, φ z ≤ 1) →
      (∀ z, χ z ≠ 0 → ‖z - 1‖ ≤ 1 / 8) → (∀ z, χ z ≤ 1) →
      (∀ z, ‖z - 1‖ ≤ ρ / 2 → φ z = 1 ∧ χ z = 1) → k * V' ≤ footIntegral μ R v χ φ)
    (hs : max C 0 * (17 + 2 / ρ) * Real.exp (-(q * R)) ≤ c * k / 2) (hV : 0 ≤ V) (hVV : V ≤ V')
    (hc : 0 < c) :
    c * k / 2 * V' ≤
      ∑' b : Γ, footTest R v (plateau ρ) (plateau (1 / 8)) (recentre R (g⁻¹ * b * g)) := by
  have h18 : (0 : ℝ) < 1 / 8 := by norm_num
  have hsupp : ∀ z, plateau (1 / 8) z ≠ 0 → 1 / 10 ≤ ‖z‖ ∧ ‖z‖ ≤ 10 := fun z hz => by
    obtain ⟨h1, h2⟩ := norm_bounds_of_near_one (norm_sub_one_le_of_plateau_ne_zero h18 hz)
    exact ⟨by linarith, by linarith⟩
  have hnear : ∀ z, plateau ρ z ≠ 0 → ‖z - 1‖ ≤ 1 / 8 := fun z hz =>
    (norm_sub_one_le_of_plateau_ne_zero hρ hz).trans hρ'
  have hcount := hA (16 + 2 / ρ) (plateau ρ) (plateau (1 / 8)) hv (by positivity) hsupp
    (abs_plateau_le_one _) (fun z z' => (abs_plateau_sub_le h18 z z').trans
      (mul_le_mul_of_nonneg_right (by norm_num; positivity) (norm_nonneg _))) hnear
    (abs_plateau_le_one _) (fun z z' => (abs_plateau_sub_le hρ z z').trans
      (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))
  have hmeas : ∀ r > 0, Measurable (plateau r) := fun r hr =>
    (LipschitzWith.of_dist_le_mul (K := (2 / r).toNNReal) fun z z' => by
      rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact abs_plateau_sub_le hr z z').continuous.measurable
  have hint := hC (plateau ρ) (plateau (1 / 8)) hv (hmeas ρ hρ) (hmeas _ h18) (plateau_nonneg _)
    (plateau_nonneg _) hsupp (plateau_le_one _) hnear (plateau_le_one _)
    fun z hz => ⟨plateau_eq_one h18 (hz.trans (by linarith)), plateau_eq_one hρ hz⟩
  have herr : C * (16 + 2 / ρ + 1) * Real.exp (-(q * R)) * V ≤ c * k / 2 * V' :=
    calc C * (16 + 2 / ρ + 1) * Real.exp (-(q * R)) * V
        ≤ max C 0 * (17 + 2 / ρ) * Real.exp (-(q * R)) * V := by
          rw [show 16 + 2 / ρ + 1 = 17 + 2 / ρ by ring]
          gcongr
          exact le_max_left _ _
      _ ≤ c * k / 2 * V' := mul_le_mul hs hVV hV (le_trans (by positivity) hs)
  have := (abs_le.1 hcount).1
  have := mul_le_mul_of_nonneg_left hint hc.le
  linarith

open Classical in
/-- **Equidistribution of the feet.** -/
theorem exists_isEquidistributed [DiscreteTopology Γ] [CompactSpace (SL(2, ℂ) ⧸ Γ)]
    (hdec : HasCorrelationDecay μ Γ) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ ≤ 1 / 8) {c₀ : ℝ}
    (hc₀ : 0 < c₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ R₀, ∀ R ≥ R₀, ∀ (F : WeightedFeet Γ) (v : F.Axis → ℂ) (g : F.Axis → SL(2, ℂ))
      (w : F.Axis → ℝ), (∀ a, c₀ ≤ (F.period a).re ∧ ‖F.period a‖ ≤ 4 * R) → (∀ a, 0 ≤ w a) →
      (∀ a, w a ≠ 0 → ‖v a - 1‖ ≤ 1 / 4) → IsUnfolded F R (plateau ρ) v g w →
      ∃ (n m : ℕ) (_ : NeZero n) (_ : NeZero m) (η : ℝ), 0 ≤ η ∧ η ≤ 1 / 3 ∧
        F.IsEquidistributed n m η ∧
        (∀ a, ‖F.period a‖ * (2 / n + 12 * η) + 2 * Real.pi * (2 / m + 12 * η) ≤ ε / R) ∧
        ∀ a, 0 < w a → 0 < F.mass a := by
  obtain ⟨c, hc, q, hq, C, C₁, R₁, hA⟩ := exists_window_count Γ hdec
  set C₂ := max C₁ 5000
  obtain ⟨k, hk, hC⟩ := exists_le_footIntegral μ (ε := ρ / 2) (by positivity) C₂
  set δ := q / 8 with hδdef
  have hδ : 0 < δ := by positivity
  set B₀ := 1 / c₀ + 1 with hB₀def
  have hB₀ : 0 < B₀ := by positivity
  set β := c * k / (2 * B₀) with hβdef
  have hβ : 0 < β := by positivity
  set M := 17 + 2 / ρ + 10 * (1 / c₀ + 1)
  set A := max C 0 * M * 1024
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 ((eventually_small (q := q) (A := A) (B := 8 * (194 + 16)) hδ
    (by rw [hδdef]; linarith) hβ (lt_min hε one_pos)).and
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 q hq).const_mul
      (max C 0 * (17 + 2 / ρ))
      |>.eventually_le_const (u := c * k / 2) (by simpa using (by positivity : 0 < c * k / 2))))
  refine ⟨max (max R₁ 10) R₂, fun R hR F v g w hper hw hv hU => ?_⟩
  simp only [max_le_iff, ge_iff_le] at hR
  obtain ⟨⟨hR₁, hR10⟩, hR₂'⟩ := hR
  obtain ⟨⟨hsA, hsB, hs32⟩, hs0⟩ := hR₂ R hR₂'
  rw [Real.rpow_zero, one_mul, neg_mul] at hs0
  have hR0 : (0 : ℝ) < R := by linarith
  set e := Real.exp (δ * R) with he
  set N := ⌈e⌉₊
  have he1 : e ≤ N := Nat.le_ceil _
  have he2 : (N : ℝ) ≤ 2 * e := by
    have := Nat.ceil_lt_add_one (Real.exp_pos (δ * R)).le
    linarith
  have hN32 : 64 ≤ N := by exact_mod_cast hs32.trans he1
  have : NeZero N := ⟨by omega⟩
  set Q := N * N with hQdef
  have hQ2 : 2 ≤ Q := le_trans (by omega) (Nat.le_mul_of_pos_left N (by omega : 0 < N))
  have hQN : (N : ℝ) ≤ Q := by
    exact_mod_cast Nat.le_mul_of_pos_left N (by omega : 0 < N)
  have hQe : (Q : ℝ) ≤ 4 * e ^ 2 := by
    rw [hQdef]; push_cast
    calc (N : ℝ) * N ≤ (2 * e) * (2 * e) := by gcongr
      _ = _ := by ring
  -- the grid is fine
  have hsmallB : 8 * (194 + 16) * R ^ 2 ≤ min ε 1 * e := by
    rw [show -δ * R = -(δ * R) by ring, Real.exp_neg, ← he, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)] at hsB
    exact hsB
  have hper' : ∀ a, ‖F.period a‖ + 2 * Real.pi ≤ 8 * R := fun a => by
    linarith [(hper a).2, Real.pi_le_four]
  have hfine : ∀ a, ‖F.period a‖ / Q + 2 * Real.pi / Q ≤ 1 / 16 := fun a => by
    rw [← add_div, div_le_iff₀ (by positivity)]
    have h16 : 16 * (8 * R) ≤ Q := by
      calc 16 * (8 * R) ≤ 8 * (194 + 16) * R ^ 2 := by nlinarith
        _ ≤ min ε 1 * e := hsmallB
        _ ≤ e := mul_le_of_le_one_left (Real.exp_pos _).le (min_le_right _ _)
        _ ≤ Q := he1.trans hQN
    linarith [hper' a]
  set V := μ.real (balanced R C₁)
  have hV : 0 ≤ V := measureReal_nonneg
  set V' := μ.real (balanced R C₂)
  have hV0 : 0 < V' :=
    (measure_balanced_pos μ hR10).trans_le (measureReal_balanced_le (le_max_right _ _))
  have hVV : V ≤ V' := measureReal_balanced_le (le_max_left _ _)
  -- the count of the unit bump bounds the weight of an axis from below
  have hlow : ∀ a, w a * (β * V') ≤ F.mass a := fun a => by
    rcases eq_or_ne (w a) 0 with h0 | h0
    · rw [h0, zero_mul]; exact F.massWhere_nonneg _ _
    have hsum := le_count_plateau hρ hρ' (hv a h0) (hA R hR₁ (v a) (g a))
      (hC R hR10 (v a)) hs0 hV hVV hc
    have hle : w a * (c * k / 2 * V') ≤ B₀ * F.mass a :=
      le_mass_of_count hU hc₀ (hper a).1 (hw a) hsum
    rw [show β * V' = c * k / 2 * V' / B₀ by rw [hβdef]; field_simp, ← mul_div_assoc,
      div_le_iff₀ hB₀]
    linarith
  -- tents give cells
  have htent : ∀ a, ∃ P E : ℝ, E * N ≤ P ∧ ∀ x y,
      |tentSum {s | F.axis s = a} F.weight F.foot (N * N) (N * N) x y - P| ≤ E := fun a => by
    set τ := F.period a
    have hτ : τ.re ≠ 0 := (F.period_re_pos a).ne'
    set L := (16 + 2 / ρ) + 2 * ((Q : ℝ) / c₀ + Q * (1 + ‖τ‖ / c₀))
    set α := max C 0 * (L + 1) * Real.exp (-(q * R)) * V'
    set P := w a * (c * footIntegral μ R (v a) (plateau ρ) (footBump τ Q Q))
    have h2ρ : (0 : ℝ) ≤ 2 / ρ := by positivity
    have hQ0 : (0 : ℝ) ≤ 2 * ((Q : ℝ) / c₀ + Q * (1 + ‖τ‖ / c₀)) := by positivity
    have hest : ∀ x y, |tentSum {s | F.axis s = a} F.weight F.foot Q Q x y - P| ≤ w a * α := by
      refine abs_tentSum_sub_count_le hU hQ2 (hfine a) hρ hρ' hc₀ (hper a).1 (hw a) (L := L)
        ⟨by linarith, by linarith⟩ fun h0 h φ hs h1 hl hχ hχ1 hχl hφ => ?_
      subst hφ
      refine (hA R hR₁ (v a) h L _ _ (hv a h0) (by linarith) hs h1 hl hχ hχ1 hχl).trans ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by linarith)) (Real.exp_pos _).le) hVV hV
        (mul_nonneg (mul_nonneg (le_max_right _ _) (by linarith)) (Real.exp_pos _).le)
    refine ⟨P, w a * α, ?_, hest⟩
    have htot := (abs_le.1 (abs_total_sub_le _ F.weight F.foot hQ2 hQ2 hest)).2
    have hmass : ∑ s with F.axis s = a, F.weight s = F.mass a := by
      simp [WeightedFeet.mass, WeightedFeet.massWhere]
    rw [hmass] at htot
    have hQQ : (0 : ℝ) < (Q : ℝ) * Q := by positivity
    have key : ((N : ℝ) + 1) * α * (Q * Q) ≤ β * V' :=
      key_bound (le_max_right _ _) (by linarith) (by positivity) hR0.le hV0.le
        (by linarith) (Nat.cast_nonneg _) hQe he (lipschitz_bound hc₀ hρ (by linarith)
          (Real.one_le_exp (by positivity)) hQe (hper a).2 (norm_nonneg _)) hsA
    have h1 := (mul_le_mul_of_nonneg_left key (hw a)).trans (hlow a)
    refine le_of_mul_le_mul_left ?_ hQQ
    nlinarith
  refine ⟨N, N, inferInstance, inferInstance, 16 / N, by positivity, ?_,
    isEquidistributed_of_tentSum F (by omega) htent, fun a => ?_,
    fun a ha => lt_of_lt_of_le (by positivity) (hlow a)⟩
  · rw [div_le_iff₀ (by positivity)]
    have : (64 : ℝ) ≤ N := by exact_mod_cast hN32
    linarith
    -- the shears are small
  · rw [show ‖F.period a‖ * (2 / (N : ℝ) + 12 * (16 / N)) +
      2 * Real.pi * (2 / N + 12 * (16 / N)) = 194 * (‖F.period a‖ + 2 * Real.pi) / N by ring,
      div_le_div_iff₀ (by positivity) hR0]
    calc 194 * (‖F.period a‖ + 2 * Real.pi) * R ≤ 194 * (8 * R) * R := by gcongr; exact hper' a
      _ ≤ 8 * (194 + 16) * R ^ 2 := by nlinarith
      _ ≤ min ε 1 * e := hsmallB
      _ ≤ ε * N := mul_le_mul (min_le_left _ _) he1 (Real.exp_pos _).le hε.le

omit [MeasurableSpace SL(2, ℂ)] [BorelSpace SL(2, ℂ)] in
/-- An axis of positive weight has a slot of nonzero weight near every position. -/
theorem exists_slot_near (F : WeightedFeet Γ) {n m : ℕ} [NeZero n] [NeZero m] {η : ℝ}
    (hη : η < 1) (hF : F.IsEquidistributed n m η) {a : F.Axis} (ha : 0 < F.mass a) (z : ℂ) :
    ∃ s, F.axis s = a ∧ F.weight s ≠ 0 ∧ ∃ j k : ℤ,
      ‖F.position s + j * F.period a + k * (2 * Real.pi * I) - z‖ ≤
        ‖F.period a‖ / n + 2 * Real.pi / m := by
  classical
  set τ := F.period a
  have hτ : τ.re ≠ 0 := (F.period_re_pos a).ne'
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  set p : ℝ × ℝ := (1 / (2 * n) - (coords τ z).1, 1 / (2 * m) - (coords τ z).2)
  have h := (hF a p (0, 0)).1
  have hpos : 0 < F.mass a / (n * m) * (1 - η) :=
    mul_pos (div_pos ha (mul_pos hn hm)) (by linarith)
  obtain ⟨s, hs, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpos.trans_le h).ne'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  refine ⟨s, hs.1, hne, ?_⟩
  obtain ⟨h1, h2⟩ : ⌊Int.fract ((F.foot s).1 + p.1) * n⌋₊ = 0 ∧
      ⌊Int.fract ((F.foot s).2 + p.2) * m⌋₊ = 0 := by
    simpa [cell, Prod.ext_iff, Fin.ext_iff] using hs.2
  have key : ∀ {N : ℕ} [NeZero N] (u t : ℝ), ⌊Int.fract (u + (1 / (2 * N) - t)) * N⌋₊ = 0 →
      ∃ j : ℤ, |u + j - t| ≤ 1 / N := fun {N} _ u t h => by
    obtain ⟨a1, a2⟩ := (floor_fract_eq_iff (n := N) _ 0).1 h
    refine ⟨-⌊u + (1 / (2 * N) - t)⌋, ?_⟩
    rw [Int.fract] at a1 a2
    simp only [Nat.cast_zero, zero_div, zero_add] at a1 a2
    have e : 1 / (2 * (N : ℝ)) = 1 / N / 2 := by ring
    have h0 : (0 : ℝ) ≤ 1 / N := by positivity
    rw [abs_le]
    push_cast
    constructor <;> linarith
  obtain ⟨j, hj⟩ := key _ _ h1
  obtain ⟨k, hk⟩ := key _ _ h2
  refine ⟨j, k, ?_⟩
  have e : coords τ (F.position s + j * τ + k * (2 * Real.pi * I) - z) =
      ((F.foot s).1 + j - (coords τ z).1, (F.foot s).2 + k - (coords τ z).2) := by
    have hjk := coords_combination hτ (j : ℝ) (k : ℝ)
    push_cast at hjk
    have h3 := coords_add τ (F.position s + j * τ + k * (2 * Real.pi * I) - z) z
    rw [sub_add_cancel, add_assoc, coords_add, hjk] at h3
    rw [WeightedFeet.foot, hs.1]
    have h4 := eq_sub_of_add_eq h3.symm
    rw [add_assoc (F.position s), h4]
    rfl
  refine (norm_le_coords hτ _).trans ?_
  rw [e, div_eq_mul_one_div ‖τ‖, div_eq_mul_one_div (2 * Real.pi), mul_comm ‖τ‖,
    mul_comm (2 * Real.pi) (1 / (m : ℝ))]
  exact add_le_add (mul_le_mul_of_nonneg_right hj (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hk (by positivity))

end Hyperbolic.GoodPants
