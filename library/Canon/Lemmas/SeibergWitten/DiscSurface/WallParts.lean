/-
Operators with walls between the edges, and barriers in other coordinates.
-/
import Canon.Lemmas.SeibergWitten.DiscSurface.WallOperator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Operators between the walls

Between the edges an operator with walls is the Cauchy-Riemann operator up to the term of order
zero. We also consider barriers in another scale.

## Main results

* `SeibergWitten.DiscSurface.isWallOperator_page`: operators without walls.
* `SeibergWitten.DiscSurface.IsWallOperator.eq_mul`: the coefficients between the edges.
* `SeibergWitten.DiscSurface.IsBarrier.scale`: barriers in another scale.
-/

open Complex MeasureTheory Set
open scoped ContDiff

noncomputable section

namespace SeibergWitten.DiscSurface

variable {K κ ℓ r τ : ℝ} {p q : ℂ} {V : Set ℂ}

/-- **Operators without walls**, between the edges. -/
theorem isWallOperator_page {S : ℂ → ℂ →L[ℝ] ℂ} (hK : 0 ≤ K) (hτ : |τ| = 1) (hp : ‖p‖ = 1)
    (hq : ‖q‖ = 1) (hS : ContDiffOn ℝ ∞ S V) (h : ∀ z ∈ V, z.re ∈ Icc 0 ℓ ∧ ‖S z‖ ≤ κ) :
    IsWallOperator K κ ℓ r τ p q V ∅ 0 0 (fun _ => .mul ℝ ℂ I) (fun _ => τ • .id ℝ ℂ) S := by
  refine ⟨hτ, fun _ => 1, fun _ => τ, S, contDiffOn_const, contDiffOn_const, hS, ⟨hp, hq, .empty,
    by simp, contDiffOn_const, contDiffOn_const, hS.continuousOn,
    fun z hz _ => ⟨rfl, rfl, (h z hz).2⟩, fun z _ hz => absurd hz (notMem_empty _),
    fun z hz _ h1 => absurd (h z hz).1 h1, fun z hz h1 => absurd (h z hz).1.1 h1.not_ge,
    fun z hz h1 => absurd (h z hz).1.2 h1.not_ge⟩,
    fun z hz => ⟨by norm_num, by norm_num, by simpa using hK, fun _ => ⟨rfl, rfl⟩, fun b => ?_⟩⟩
  simp

/-- The coefficients between the edges. -/
theorem IsWallOperator.eq_mul {B : Set ℝ} {m c : ℂ → ℝ} {A A' C : ℂ → ℂ →L[ℝ] ℂ}
    (h : IsWallOperator K κ ℓ r τ p q V B m c A A' C) {z : ℂ} (hz : z ∈ V) (h' : z.re ∈ Icc 0 ℓ) :
    m z = 0 ∧ c z = 0 ∧ A z = .mul ℝ ℂ I ∧ A' z = τ • .id ℝ ℂ := by
  obtain ⟨M, N, S, -, -, -, hw, h1⟩ := h.exists_factors
  obtain ⟨-, -, -, h2, h3⟩ := h1 z hz
  obtain ⟨hM, hN⟩ := h2 h'
  obtain ⟨hm, hc, -⟩ := hw.page z hz h'
  refine ⟨hm, hc, ?_, ?_⟩ <;> ext1 b
  · simp [(h3 b).1, hM]
  · simp [(h3 b).2.1, hM, hN]

/-- **Barriers in another scale.** -/
theorem IsBarrier.scale {a l x₀ x₁ : ℝ} {V' : Set ℂ} {B B' : Set ℝ} {m m' : ℂ → ℝ}
    (h : IsBarrier a r V B m x₀ x₁) (hr : 0 < r) (hl : 0 < l) (hB : ∀ x ∈ B', x < 0 → l * x ∈ B)
    (hm : ∀ z ∈ V', (∃ z' ∈ V, z'.im = l * z.im) ∧
      ∀ x : ℝ, x ≤ 0 → m' (x + z.im * I) = l * m (l * x + (l * z.im : ℝ) * I)) :
    IsBarrier a (2 * r) V' B' m' (x₀ / l) (x₁ / l) := by
  have h0 : x₀ / l ≤ 0 := div_nonpos_of_nonpos_of_nonneg h.nonpos hl.le
  have h1 : x₁ / l ≤ x₀ / l := div_le_div_of_nonneg_right h.le hl.le
  have h2 (z : ℂ) (hz : z ∈ V') (y : ℝ) (hy : y ≤ 0) (hy1 : x₁ ≤ y) :
      ∫ x in x₁ / l..y / l, m' (x + z.im * I) = ∫ x in x₁..y, m (x + (l * z.im : ℝ) * I) := by
    have h3 : ∀ x ∈ uIcc (x₁ / l) (y / l), m' (x + z.im * I) =
        l * m ((l * x : ℝ) + (l * z.im : ℝ) * I) := fun x hx => by
      rw [uIcc_of_le (div_le_div_of_nonneg_right hy1 hl.le)] at hx
      rw [(hm z hz).2 x (hx.2.trans (div_nonpos_of_nonpos_of_nonneg hy hl.le)), ofReal_mul l x]
    rw [intervalIntegral.integral_congr h3, intervalIntegral.integral_const_mul,
      intervalIntegral.mul_integral_comp_mul_left
        (f := fun x : ℝ => m (x + (l * z.im : ℝ) * I)), mul_div_cancel₀ _ hl.ne',
      mul_div_cancel₀ _ hl.ne']
  refine ⟨h1, h0, disjoint_left.2 fun x hx hx' => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine disjoint_left.1 h.disjoint (hB x hx (hx'.trans_le h0)) ?_
    exact (lt_div_iff₀' hl).1 hx'
  · obtain ⟨⟨z', hz', h3⟩, -⟩ := hm z hz
    rw [h2 z hz _ h.nonpos h.le, ← h3]
    exact h.le_integral z' hz'
  · obtain ⟨⟨z', hz', h3⟩, -⟩ := hm z hz
    have h4 := h2 z hz 0 le_rfl (h.le.trans h.nonpos)
    rw [zero_div] at h4
    rw [h4, ← h3]
    refine le_trans ?_ (h.log_le_integral z' hz')
    exact Real.log_le_log (by positivity) (inv_anti₀ hr (le_mul_of_one_le_left hr.le one_le_two))

end SeibergWitten.DiscSurface
