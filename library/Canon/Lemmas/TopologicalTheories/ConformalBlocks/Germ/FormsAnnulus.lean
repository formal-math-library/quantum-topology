/-
Double series on an annulus, their columns and their primitives.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Sewing.PuncturedDiscs

/-!
# Forms on the band

A form `∑ a i k w ^ i (z / w) ^ k dw / w` on an annulus with no term of degree zero has the
primitive with the coefficients `a i k / (i - k)`.  Column by column the series is a series in `z`,
and the substitution `w ↦ z / w` transposes the coefficients.

## Main definitions

* `FarTopology.ConformalBlocks.columnSeries`: the coefficient of `z ^ k`.
* `FarTopology.ConformalBlocks.annulusPrimitive`: the coefficients of the primitive.

## Main results

* `FarTopology.ConformalBlocks.hasDerivAt_annulusSeries_primitive`: the primitive.
* `FarTopology.ConformalBlocks.hasSum_columnSeries`: the columns sum to the double series.
-/

noncomputable section

open Filter Metric Set
open scoped Topology

namespace FarTopology.ConformalBlocks

/-- The coefficient of `z ^ k` in the double series in `w` and `z / w`. -/
def columnSeries (a : ℕ → ℕ → ℂ) (k : ℕ) (w : ℂ) : ℂ :=
  ∑' i, a i k * w ^ i / w ^ k

/-- The coefficients of the primitive of `∑ a i k w ^ i (z / w) ^ k dw / w`. -/
def annulusPrimitive (a : ℕ → ℕ → ℂ) (i k : ℕ) : ℂ :=
  a i k / ((i : ℂ) - k)

/-- The coefficients of the primitive are no larger. -/
theorem norm_annulusPrimitive_le (a : ℕ → ℕ → ℂ) (i k : ℕ) :
    ‖annulusPrimitive a i k‖ ≤ ‖a i k‖ := by
  rcases eq_or_ne i k with rfl | h
  · simp [annulusPrimitive]
  · rw [annulusPrimitive, norm_div]
    refine div_le_self (norm_nonneg _) ?_
    have h0 : (i : ℤ) - k ≠ 0 := sub_ne_zero.2 fun e => h (by exact_mod_cast e)
    rw [show (i : ℂ) - k = (((i : ℤ) - k : ℤ) : ℂ) by push_cast; rfl, Complex.norm_intCast,
      ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h0

/-- The substitution `w ↦ z / w` transposes the coefficients. -/
theorem annulusSeries_div (a : ℕ → ℕ → ℂ) {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    annulusSeries a z (z / w) = annulusSeries (fun i k => a k i) z w := by
  rw [annulusSeries, annulusSeries, ← (Equiv.prodComm ℕ ℕ).tsum_eq]
  refine tsum_congr fun p => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
  rw [show z / (z / w) = w by field_simp]
  ring

variable {a : ℕ → ℕ → ℂ} {B ρ S : ℝ}
  (h₁ : ∀ i k, k ≤ i → ‖a i k‖ ≤ B * ρ ^ (i - k) * S ^ k)
  (h₂ : ∀ i k, i ≤ k → ‖a i k‖ ≤ B * ρ ^ (k - i) * S ^ i)
  (hρ : 0 ≤ ρ) (hS : 0 ≤ S)

include h₁ h₂ hρ hS

/-- Near a point of the annulus the terms are below a product of two geometric sequences. -/
theorem exists_nhds_norm_annulus_term_le {z w : ℂ} (hw : w ≠ 0) (hz : S * ‖z‖ < 1)
    (hw₁ : ρ * ‖w‖ < 1) (hw₂ : ρ * ‖z / w‖ < 1) :
    ∃ θ, 0 ≤ θ ∧ θ < 1 ∧ ∃ U, IsOpen U ∧ w ∈ U ∧ (∀ v ∈ U, v ≠ 0) ∧
      ∀ i k, ∀ v ∈ U, ‖a i k * v ^ i * (z / v) ^ k‖ ≤ B * (θ ^ i * θ ^ k) := by
  obtain ⟨q, hq, hq1⟩ := exists_between (max_lt (max_lt hw₁ hw₂) hz)
  have hq0 : 0 ≤ q := (le_trans (by positivity) (le_max_right _ _)).trans hq.le
  simp only [max_lt_iff] at hq
  have hθ : Real.sqrt q < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hq1)
  refine ⟨Real.sqrt q, Real.sqrt_nonneg q, hθ,
    ({v : ℂ | v ≠ 0} ∩ {v | ρ * ‖v‖ < q}) ∩ {v | ρ * ‖z‖ < q * ‖v‖},
    (isOpen_ne.inter (isOpen_lt (by fun_prop) (by fun_prop))).inter
      (isOpen_lt (by fun_prop) (by fun_prop)), ⟨⟨hw, hq.1.1⟩, ?_⟩, fun v hv => hv.1.1,
    fun i k v hv => ?_⟩
  · have := mul_lt_mul_of_pos_right hq.1.2 (norm_pos_iff.2 hw)
    rwa [norm_div, mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)] at this
  · refine norm_annulus_term_le h₁ h₂ hρ hS (Real.sqrt_nonneg q) hθ.le hv.1.1 ?_ ?_ ?_ _ _ <;>
      rw [Real.sq_sqrt hq0]
    · exact hv.1.2.le
    · rw [norm_div, ← mul_div_assoc, div_le_iff₀ (norm_pos_iff.2 hv.1.1)]
      exact hv.2.le
    · exact hq.2.le

/-- **The columns sum to the double series.** -/
theorem hasSum_columnSeries {z w : ℂ} (hw : w ≠ 0) (hz : S * ‖z‖ < 1)
    (hw₁ : ρ * ‖w‖ < 1) (hw₂ : ρ * ‖z / w‖ < 1) :
    HasSum (fun k => z ^ k * columnSeries a k w) (annulusSeries a z w) := by
  have h := (differentiableOn_annulusSeries h₁ h₂ hρ hS hz).2 w hw hw₁ hw₂
  have hswap := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 h
  refine hswap.prod_fiberwise fun k => ?_
  refine (?_ : ∑' i, _ = z ^ k * columnSeries a k w) ▸ (hswap.summable.prod_factor k).hasSum
  rw [columnSeries, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  simp only [Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, div_pow]
  ring

/-- **The primitive of the form on the annulus.** -/
theorem hasDerivAt_annulusSeries_primitive (h0 : ∀ i, a i i = 0) {z w : ℂ} (hw : w ≠ 0)
    (hz : S * ‖z‖ < 1) (hw₁ : ρ * ‖w‖ < 1) (hw₂ : ρ * ‖z / w‖ < 1) :
    HasDerivAt (annulusSeries (annulusPrimitive a) z) (annulusSeries a z w / w) w := by
  obtain ⟨θ, hθ0, hθ1, U, hU, hwU, hne, hle⟩ :=
    exists_nhds_norm_annulus_term_le h₁ h₂ hρ hS hw hz hw₁ hw₂
  set F : ℕ × ℕ → ℂ → ℂ := fun p v => annulusPrimitive a p.1 p.2 * v ^ p.1 * (z / v) ^ p.2
  set u : ℕ × ℕ → ℝ := fun p => B * (θ ^ p.1 * θ ^ p.2)
  have hu : Summable u := ((summable_geometric_of_lt_one hθ0 hθ1).mul_of_nonneg
    (summable_geometric_of_lt_one hθ0 hθ1) (fun _ => by positivity) fun _ => by positivity
      ).mul_left B
  have hF : ∀ p, DifferentiableOn ℂ (F p) U := fun p =>
    ((differentiableOn_id.pow _).const_mul _).mul
      (((differentiableOn_const z).div differentiableOn_id hne).pow _)
  have hFle : ∀ (p : ℕ × ℕ) (v : ℂ), v ∈ U → ‖F p v‖ ≤ u p := fun p v hv => by
    refine le_trans ?_ (hle p.1 p.2 v hv)
    simp only [F, norm_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (norm_annulusPrimitive_le a _ _)
      (norm_nonneg _)) (norm_nonneg _)
  have hsum := Complex.hasSum_deriv_of_summable_norm hu hF hU hFle hwU
  have hd : DifferentiableAt ℂ (fun v => ∑' p, F p v) w :=
    (Complex.differentiableOn_tsum_of_summable_norm hu hF hU hFle).differentiableAt
      (hU.mem_nhds hwU)
  refine hd.hasDerivAt.congr_deriv ?_
  rw [← hsum.tsum_eq, annulusSeries, ← tsum_div_const]
  refine tsum_congr fun p => ?_
  have h1 : HasDerivAt (F p) (annulusPrimitive a p.1 p.2 * z ^ p.2 *
      ((((p.1 : ℤ) - p.2 : ℤ) : ℂ) * w ^ ((p.1 : ℤ) - p.2 - 1))) w := by
    refine (((hasDerivAt_zpow _ w (Or.inl hw)).const_mul _)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with v hv
    simp only [F, div_pow, zpow_sub₀ hv, zpow_natCast]
    ring
  rw [h1.deriv, zpow_sub₀ hw, zpow_sub₀ hw, zpow_one, zpow_natCast, zpow_natCast, annulusPrimitive,
    div_pow]
  rcases eq_or_ne p.1 p.2 with h | h
  · rw [h, h0]
    simp
  · have hne' : ((p.1 : ℂ) - p.2) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
    push_cast
    field_simp

end FarTopology.ConformalBlocks

end
