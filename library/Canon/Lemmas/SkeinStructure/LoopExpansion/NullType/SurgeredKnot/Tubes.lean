/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Clasper.FramedSurgery
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Open tubes in a normed space and turns round their cores

On the side of the new solid tori of a surgery a pass of a knot becomes a turn: a short arc
parallel to a core goes once more, or once less, round the core.

## Main definitions

* `SkeinStructure.NullType.IsOpenTubes μ`: finitely many disjoint embedded open solid tori.
* `SkeinStructure.NullType.IsTurn μ K K'`: the turn.
-/

open Set Metric Real
open scoped ContDiff

noncomputable section

namespace SkeinStructure.NullType

/-- The maps `μ x` are disjoint embedded open solid tori `S¹ × ball 0 1` in a normed space. -/
structure IsOpenTubes {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : ι → ℝ × ℂ → E) : Prop where
  /-- There are finitely many of them. -/
  finite : Finite ι
  /-- Each is smooth. -/
  contDiffOn : ∀ x, ContDiffOn ℝ ∞ (μ x) (univ ×ˢ ball (0 : ℂ) 1)
  /-- Each is an immersion. -/
  fderiv_injective : ∀ x, ∀ p ∈ univ ×ˢ ball (0 : ℂ) 1, Function.Injective (fderiv ℝ (μ x) p)
  /-- Two points have the same image exactly when they are the same point of the same torus. -/
  eq_iff : ∀ x x', ∀ p ∈ univ ×ˢ ball (0 : ℂ) 1, ∀ p' ∈ univ ×ˢ ball (0 : ℂ) 1,
    μ x p = μ x' p' ↔ x = x' ∧ p.2 = p'.2 ∧
      Complex.exp ((p.1 : ℂ) * Complex.I) = Complex.exp ((p'.1 : ℂ) * Complex.I)

/-- A turn: on `[a, b]` the curve `K` runs parallel to the core of the solid torus `μ x` at
distance `r` in the direction `θ`, and `K'` turns meanwhile `ε = ±1` times round the core;
outside they agree and lie in none of the closed tubes of radius `r`. -/
def IsTurn {ι M : Type*} (μ : ι → ℝ × ℂ → M) (K K' : ℝ → M) : Prop :=
  ∃ (x : ι) (θ φ l r a b ε : ℝ), (ε = 1 ∨ ε = -1) ∧ l ≠ 0 ∧ |l| < π ∧ 0 < r ∧ r < 1 ∧
    a < b ∧ b < a + 2 * π ∧
    (∀ t ∈ Icc a b,
      K t = μ x (φ + l * ((t - a) / (b - a)), (r : ℂ) * Circle.exp θ) ∧
      K' t = μ x (φ + l * ((t - a) / (b - a)),
        (r : ℂ) * Circle.exp (θ + ε * (2 * π) * smoothTransition ((t - a) / (b - a))))) ∧
    ∀ t ∈ Ioo b (a + 2 * π), K' t = K t ∧ ∀ y, K t ∉ μ y '' (univ ×ˢ closedBall (0 : ℂ) r)

namespace IsOpenTubes

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ι → ℝ × ℂ → E}

/-- Points off the axis of a solid torus are on no core. -/
theorem notMem_tubeCores (h : IsOpenTubes μ) (x : ι) {s : ℝ} {v : ℂ} (hv : v ≠ 0)
    (hv1 : ‖v‖ < 1) : μ x (s, v) ∉ Clasper.GraphClasper.tubeCores μ := by
  intro hc
  obtain ⟨y, t, ht⟩ := mem_iUnion.1 hc
  exact hv ((h.eq_iff y x (t, 0) ⟨trivial, mem_ball_self one_pos⟩ (s, v)
    ⟨trivial, mem_ball_zero_iff.2 hv1⟩).1 ht).2.1.symm

/-- Points outside the tube of radius `r` of a solid torus are in no closed tube of radius `r`. -/
theorem notMem_image_closedBall (h : IsOpenTubes μ) (x y : ι) {s r : ℝ} {v : ℂ} (hr : r < ‖v‖)
    (hv1 : ‖v‖ < 1) : μ x (s, v) ∉ μ y '' (univ ×ˢ closedBall (0 : ℂ) r) := by
  rintro ⟨⟨t, w⟩, ⟨-, hw⟩, he⟩
  have hw1 : ‖w‖ ≤ r := mem_closedBall_zero_iff.1 hw
  have := ((h.eq_iff y x (t, w) ⟨trivial, mem_ball_zero_iff.2 (by linarith)⟩ (s, v)
    ⟨trivial, mem_ball_zero_iff.2 hv1⟩).1 he).2.1
  simp only at this
  subst this
  exact absurd hw1 hr.not_ge

/-- A compact set off the cores avoids all closed tubes of some radius. -/
theorem exists_pos_forall_notMem_image (h : IsOpenTubes μ) {S : Set E} (hS : IsCompact S)
    (hoff : ∀ p ∈ S, p ∉ Clasper.GraphClasper.tubeCores μ) :
    ∃ ρ > 0, ∀ r ≤ ρ, ∀ y, ∀ p ∈ S, p ∉ μ y '' (univ ×ˢ closedBall (0 : ℂ) r) := by
  have := h.finite
  have hsub : Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) (1 / 2) ⊆ univ ×ˢ ball (0 : ℂ) 1 :=
    prod_mono (subset_univ _) (closedBall_subset_ball (by norm_num))
  have key : ∀ y, ∃ ρ > 0, ρ ≤ 1 / 2 ∧
      ∀ p ∈ Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) (1 / 2), μ y p ∈ S → ρ < ‖p.2‖ := by
    intro y
    set P := (Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) (1 / 2)) ∩ μ y ⁻¹' S
    have hP : IsCompact P :=
      (isCompact_Icc.prod (isCompact_closedBall _ _)).of_isClosed_subset
        (((h.contDiffOn y).continuousOn.mono hsub).preimage_isClosed_of_isClosed
          (isClosed_Icc.prod isClosed_closedBall) hS.isClosed) inter_subset_left
    rcases P.eq_empty_or_nonempty with hP0 | hP0
    · refine ⟨1 / 2, by norm_num, le_rfl, fun p hp hpS => absurd (⟨hp, hpS⟩ : p ∈ P) ?_⟩
      exact fun hmem => (hP0 ▸ hmem : p ∈ (∅ : Set (ℝ × ℂ)))
    · obtain ⟨p₀, hp₀, hmin⟩ := hP.exists_isMinOn hP0 continuous_snd.norm.continuousOn
      have hne : p₀.2 ≠ 0 := fun h0 => hoff _ hp₀.2
        (mem_iUnion.2 ⟨y, p₀.1, congrArg (μ y) (Prod.ext rfl h0.symm)⟩)
      refine ⟨‖p₀.2‖ / 2, by positivity, ?_, fun p hp hpS => ?_⟩
      · linarith [mem_closedBall_zero_iff.1 hp₀.1.2, norm_nonneg p₀.2]
      · have : ‖p₀.2‖ ≤ ‖p.2‖ := hmin ⟨hp, hpS⟩
        linarith [norm_pos_iff.2 hne]
  choose ρ hρ hρ2 hρmin using key
  obtain ⟨m, hm, hle⟩ : ∃ m > 0, ∀ y, m ≤ ρ y := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨1, one_pos, fun y => isEmptyElim y⟩
    · obtain ⟨y₀, hy₀⟩ := Finite.exists_min ρ
      exact ⟨ρ y₀, hρ y₀, hy₀⟩
  refine ⟨m, hm, fun r hr y p hp ⟨⟨t, w⟩, ⟨_, hw⟩, he⟩ => ?_⟩
  have hw' : ‖w‖ ≤ 1 / 2 :=
    (mem_closedBall_zero_iff.1 hw).trans (hr.trans ((hle y).trans (hρ2 y)))
  have ht := toIcoMod_mem_Ico Real.two_pi_pos 0 t
  have hexp : Complex.exp (((toIcoMod Real.two_pi_pos 0 t : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul, Complex.exp_eq_exp_iff_exists_int]
    exact ⟨-toIcoDiv Real.two_pi_pos 0 t, by push_cast; ring⟩
  have hmem : (toIcoMod Real.two_pi_pos 0 t, w) ∈
      Icc 0 (2 * π) ×ˢ closedBall (0 : ℂ) (1 / 2) :=
    ⟨⟨ht.1, by linarith [ht.2]⟩, mem_closedBall_zero_iff.2 hw'⟩
  have hμ : μ y (toIcoMod Real.two_pi_pos 0 t, w) = p :=
    ((h.eq_iff y y _ (hsub hmem) (t, w) ⟨trivial, mem_ball_zero_iff.2 (by linarith)⟩).2
      ⟨rfl, rfl, hexp⟩).trans he
  have := hρmin y _ hmem (hμ ▸ hp)
  linarith [mem_closedBall_zero_iff.1 hw, hle y]

end IsOpenTubes

end SkeinStructure.NullType

end
