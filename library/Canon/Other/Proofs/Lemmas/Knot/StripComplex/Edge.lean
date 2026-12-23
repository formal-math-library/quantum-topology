import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Module

/-!
# Two thin strips over one edge

An edge `d` carries at each end two short spokes, orthogonal to a unit direction that is not
orthogonal to the edge. Each strip has the triangle on the edge and the first spoke and the
triangle on the last spoke and the tip of the first. If the order of the spokes around the edge
is the same at both ends, tested by linear forms that vanish on the edge, the four triangles meet
only in their common vertices. Here this is a statement about the coefficients of a common point.
No bound below on the difference of the spokes is needed, so the strips may touch along spokes.

## Main definitions

* `Canon.StripEdge.IsOrdered`: short spokes in the same order at both ends of an edge.

## Main results

* `Canon.StripEdge.IsOrdered.eq_of_first_first`, `eq_of_first_second`, `eq_of_second_second`: the
  common points of two of the four triangles.
-/

open scoped RealInnerProductSpace

namespace Canon.StripEdge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The spokes `S₀` and `S₁` at the two ends of the edge `d`, of length at most `L` and orthogonal
to the unit directions `v₀` and `v₁`, are short against the distance `q` the edge covers in those
directions, and are in the same order around the edge with margin `μ`. -/
structure IsOrdered (d v₀ v₁ : E) (S₀ S₁ : Bool → E) (μ L q : ℝ) : Prop where
  pos : 0 < q
  norm_dir : ‖v₀‖ = 1 ∧ ‖v₁‖ = 1
  le_abs : q ≤ |⟪v₀, d⟫| ∧ q ≤ |⟪v₁, d⟫|
  orth : ∀ c, ⟪v₀, S₀ c⟫ = 0 ∧ ⟪v₁, S₁ c⟫ = 0
  norm_eq : ‖S₀ false‖ = ‖S₀ true‖ ∧ ‖S₁ false‖ = ‖S₁ true‖
  norm_le : ∀ c, ‖S₀ c‖ ≤ L
  ne_zero : ∀ c, S₀ c ≠ 0 ∧ S₁ c ≠ 0
  small : 2 * L < μ * q ∧ μ ≤ 1
  forward : ∀ b c, ∃ ψ : E, ‖ψ‖ ≤ 1 ∧ ⟪ψ, d⟫ = 0 ∧ ⟪ψ, S₀ b⟫ ≤ ⟪ψ, S₀ c⟫ ∧ 0 ≤ ⟪ψ, S₀ c⟫ ∧
    μ * ‖S₁ c‖ ≤ ⟪ψ, S₁ c⟫
  across : ∃ φ : E, ‖φ‖ ≤ 1 ∧ ⟪φ, d⟫ = 0 ∧
    μ * ‖S₀ false - S₀ true‖ ≤ ⟪φ, S₀ false - S₀ true⟫ ∧
    0 ≤ ⟪φ, S₁ false⟫ ∧ ⟪φ, S₁ true⟫ ≤ 0

/-- Equal non-negative multiples of non-zero vectors of the same length have equal factors and,
unless these vanish, equal vectors. -/
theorem eq_of_smul_eq_smul {B W : E} (hB : B ≠ 0) (hBW : ‖B‖ = ‖W‖) {a c : ℝ} (ha : 0 ≤ a)
    (hc : 0 ≤ c) (h : a • B = c • W) : a = c ∧ (a = 0 ∨ B = W) := by
  have hac : a = c := by
    simpa [norm_smul, ← hBW, hB, abs_of_nonneg ha, abs_of_nonneg hc] using congrArg norm h
  subst hac
  exact ⟨rfl, (eq_or_ne a 0).imp_right fun h0 => smul_right_injective E h0 h⟩

variable {d v₀ v₁ : E} {S₀ S₁ : Bool → E} {μ L q : ℝ}

/-- A common point of the first triangles of two strips. -/
theorem IsOrdered.eq_of_first_first (H : IsOrdered d v₀ v₁ S₀ S₁ μ L q) {b c : Bool}
    {t t' a a' : ℝ} (h : t • d + a • S₀ b = t' • d + a' • S₀ c) :
    t = t' ∧ a • S₀ b = a' • S₀ c := by
  have hd : ⟪v₀, d⟫ ≠ 0 := abs_pos.1 (H.pos.trans_le H.le_abs.1)
  have ht : t = t' := by
    have h' := congrArg (inner ℝ v₀) h
    simp only [inner_add_right, inner_smul_right, (H.orth b).1, (H.orth c).1, mul_zero,
      add_zero] at h'
    exact mul_right_cancel₀ hd h'
  subst ht
  exact ⟨rfl, add_left_cancel h⟩

/-- A common point of the first triangle of one strip and the second triangle of a strip. -/
theorem IsOrdered.eq_of_first_second (H : IsOrdered d v₀ v₁ S₀ S₁ μ L q) {b c : Bool}
    {t a a' a'' : ℝ} (hta : t + a ≤ 1) (ha : 0 ≤ a) (ha'' : 0 ≤ a'')
    (h : t • d + a • S₀ b = d + a' • (S₀ c - d) + a'' • S₁ c) :
    a'' = 0 ∧ t = 1 - a' ∧ a • S₀ b = a' • S₀ c := by
  set e := 1 - a' - t
  have he : a • S₀ b - a' • S₀ c - a'' • S₁ c = e • d := by
    have : a • S₀ b - a' • S₀ c - a'' • S₁ c - e • d =
        (t • d + a • S₀ b) - (d + a' • (S₀ c - d) + a'' • S₁ c) := by
      simp only [e]
      module
    rwa [h, sub_self, sub_eq_zero] at this
  have he0 : |e| * q ≤ a'' * ‖S₁ c‖ := by
    have h' := congrArg (inner ℝ v₀) he
    simp only [inner_smul_right, inner_sub_right, (H.orth b).1, (H.orth c).1, mul_zero, zero_sub,
      sub_self] at h'
    calc |e| * q ≤ |e| * |⟪v₀, d⟫| := mul_le_mul_of_nonneg_left H.le_abs.1 (abs_nonneg _)
      _ = a'' * |⟪v₀, S₁ c⟫| := by
        rw [← abs_mul, ← h', abs_neg, abs_mul, abs_of_nonneg ha'']
      _ ≤ a'' * ‖S₁ c‖ := by
        refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) ha''
        rw [H.norm_dir.1, one_mul]
  obtain ⟨ψ, hψ, hψd, hψ0, hψc, hψ1⟩ := H.forward b c
  have h1 : a'' * (μ * ‖S₁ c‖) ≤ |e| * L := by
    have h' := congrArg (inner ℝ ψ) he
    simp only [inner_smul_right, inner_sub_right, hψd, mul_zero] at h'
    have h2 : (a - a') * ⟪ψ, S₀ c⟫ ≤ |e| * L := by
      refine mul_le_mul (le_trans ?_ (le_abs_self e)) ?_ hψc (abs_nonneg _)
      · simp only [e]; linarith
      · exact ((real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hψ)).trans
          (H.norm_le c)
    nlinarith [mul_le_mul_of_nonneg_left hψ0 ha, mul_le_mul_of_nonneg_left hψ1 ha'']
  have ha''0 : a'' = 0 := by
    refine le_antisymm (not_lt.1 fun hpos => ?_) ha''
    have hpp : 0 < a'' * ‖S₁ c‖ := mul_pos hpos (norm_pos_iff.2 (H.ne_zero c).2)
    have hL : 0 ≤ L := (norm_nonneg (S₀ c)).trans (H.norm_le c)
    nlinarith [mul_le_mul_of_nonneg_right he0 hL, mul_le_mul_of_nonneg_right h1 H.pos.le,
      mul_lt_mul_of_pos_right H.small.1 hpp]
  subst ha''0
  have he' : e = 0 := abs_eq_zero.1 (le_antisymm
    (nonpos_of_mul_nonpos_left (by simpa using he0) H.pos) (abs_nonneg _))
  refine ⟨rfl, by simp only [e] at he'; linarith, ?_⟩
  simpa [he', sub_eq_zero] using he

/-- A common point of the second triangles of the two strips. -/
theorem IsOrdered.eq_of_second_second (H : IsOrdered d v₀ v₁ S₀ S₁ μ L q) {a a' c c' : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (ha' : 0 ≤ a') (hc' : 0 ≤ c')
    (h : a • (S₀ false - d) + a' • S₁ false = c • (S₀ true - d) + c' • S₁ true) :
    a • S₀ false = c • S₀ true ∧ a' • S₁ false = c' • S₁ true := by
  set z₀ := a • S₀ false - c • S₀ true
  set z₁ := a' • S₁ false - c' • S₁ true
  have heq : z₀ + z₁ = (a - c) • d := by
    have : z₀ + z₁ - (a - c) • d = (a • (S₀ false - d) + a' • S₁ false) -
        (c • (S₀ true - d) + c' • S₁ true) := by
      simp only [z₀, z₁]
      module
    rwa [h, sub_self, sub_eq_zero] at this
  have hac : |a - c| * q ≤ ‖z₀‖ := by
    have h1 : ⟪v₁, z₁⟫ = 0 := by
      simp [z₁, inner_sub_right, inner_smul_right, (H.orth false).2, (H.orth true).2]
    have h' := congrArg (inner ℝ v₁) heq
    simp only [inner_add_right, inner_smul_right, h1, add_zero] at h'
    calc |a - c| * q ≤ |a - c| * |⟪v₁, d⟫| := mul_le_mul_of_nonneg_left H.le_abs.2 (abs_nonneg _)
      _ = |⟪v₁, z₀⟫| := by rw [← abs_mul, h']
      _ ≤ ‖z₀‖ := (abs_real_inner_le_norm _ _).trans (by rw [H.norm_dir.2, one_mul])
  set D := S₀ false - S₀ true
  have hz : z₀ = ((a + c) / 2) • D + ((a - c) / 2) • (S₀ false + S₀ true) := by
    simp only [z₀, D]
    module
  have hT : ‖((a - c) / 2) • (S₀ false + S₀ true)‖ ≤ |a - c| * L := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_two, div_mul_eq_mul_div, div_le_iff₀ two_pos,
      mul_assoc]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
    linarith [H.norm_le false, H.norm_le true]
  have hz0 : z₀ = 0 := by
    by_contra hne
    have hpos : 0 < ‖z₀‖ := norm_pos_iff.2 hne
    have hL : 0 ≤ L := (norm_nonneg (S₀ false)).trans (H.norm_le false)
    have hμ : 0 < μ := by nlinarith [H.pos, H.small.1]
    have h1 : ‖z₀‖ ≤ (a + c) / 2 * ‖D‖ + |a - c| * L := by
      conv_lhs => rw [hz]
      refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) hT)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    obtain ⟨φ, hφ, hφd, hφD, hφf, hφt⟩ := H.across
    have h2 : (a + c) / 2 * (μ * ‖D‖) ≤ |a - c| * L := by
      have h' := congrArg (inner ℝ φ) heq
      rw [inner_add_right, inner_smul_right, hφd, mul_zero, hz] at h'
      simp only [z₁, inner_add_right, inner_sub_right, inner_smul_right] at h'
      have h3 : -(|a - c| * L) ≤ (a - c) / 2 * ⟪φ, S₀ false + S₀ true⟫ := by
        rw [← inner_smul_right]
        refine neg_le.1 ((neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_))
        exact (mul_le_of_le_one_left (norm_nonneg _) hφ).trans hT
      rw [inner_add_right] at h3
      have h4 : (a + c) / 2 * (μ * ‖D‖) ≤ (a + c) / 2 * ⟪φ, D⟫ :=
        mul_le_mul_of_nonneg_left hφD (by positivity)
      have := mul_nonneg ha' hφf
      have := mul_nonpos_of_nonneg_of_nonpos hc' hφt
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hac hL, mul_le_mul_of_nonneg_left h1 hμ.le,
      mul_le_mul_of_nonneg_right H.small.2 (mul_nonneg (abs_nonneg (a - c)) hL),
      mul_lt_mul_of_pos_left H.small.1 hpos, H.pos]
  have hac0 : a - c = 0 := abs_eq_zero.1 (le_antisymm
    (nonpos_of_mul_nonpos_left (by simpa [hz0] using hac) H.pos) (abs_nonneg _))
  exact ⟨sub_eq_zero.1 hz0, sub_eq_zero.1 (by simpa [hz0, hac0, z₁] using heq)⟩

end Canon.StripEdge
