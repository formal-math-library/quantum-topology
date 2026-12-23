import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.CutLevel
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.LevelIndex.Rounding.Gap
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Algebra.Order.Field

/-!
# The cornered cut in the collar over the window

Below twice the small height a point of the collar of the cornered cut is `(l, s, t)`: a point
`l` of the rim, the parameter `s` across it and the parameter `t` of the collar. The sheets there
are the walls `|s| = wallAt t`, which are the products of the seams and the lines of the collar
below the small height. So about each of their points the cut is straight.

## Main definitions

* `Canon.Sutured.CutCollar.wallAt`

## Main results

* `Canon.Sutured.CutCollar.Bounds.IsThin.mem_side_window_iff`
* `Canon.Sutured.CutCollar.Bounds.IsThin.exists_wallChart`
-/

noncomputable section

open Set Function Topology Filter Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace Canon

/-- An open arc shrinks into each neighbourhood of one of its points, which it takes at zero. -/
theorem exists_arc_subset {X : Type*} [TopologicalSpace X] {g : ℝ → X} (hg : IsOpenEmbedding g)
    (t₀ : ℝ) {O : Set X} (hO : O ∈ 𝓝 (g t₀)) :
    ∃ ρ : ℝ → X, IsOpenEmbedding ρ ∧ ρ 0 = g t₀ ∧ range ρ ⊆ O ∩ range g := by
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (hg.continuous.continuousAt.preimage_mem_nhds hO)
  refine ⟨fun a => g (t₀ + η * (orderIsoIooNegOneOne ℝ a : ℝ)),
    hg.comp (((Homeomorph.addLeft t₀).isOpenEmbedding.comp
      (Homeomorph.mulLeft₀ η hη.ne').isOpenEmbedding).comp
        (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
          (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)),
    by simp [orderIsoIooNegOneOne, Set.codRestrict], ?_⟩
  rintro _ ⟨a, rfl⟩
  refine ⟨hball ?_, mem_range_self _⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hη]
  exact mul_lt_of_lt_one_right hη (abs_lt.2 (orderIsoIooNegOneOne ℝ a).2)

namespace Sutured.CutCollar

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} (C : CutCollar P φ)

/-- The parameter across the rim of the sheet of the cornered cut at the parameter `t` of the
collar. -/
def wallAt (c ε t : ℝ) : ℝ := C.wall (ε / max (C.depth * t) c)

/-- Below the small height the sheet is over the seam. -/
theorem wallAt_eq {c ε t : ℝ} (h : C.depth * t ≤ c) : C.wallAt c ε t = C.wall (ε / c) := by
  rw [wallAt, max_eq_right h]

namespace Bounds.IsThin

variable {C} {B : C.Bounds} {c ε : ℝ} (hB : B.IsThin c ε)
include hB

/-- The small height is far below the depth of the collar. -/
theorem eight_mul_lt_depth : 8 * c < C.depth := by
  have hw : C.width ^ 2 < 1 := pow_lt_one₀ C.width_pos.le C.width_lt_one two_ne_zero
  nlinarith [hB.height_speed, mul_le_mul_of_nonneg_right B.one_le_speed hB.height_pos.le,
    mul_lt_mul_of_pos_left hw C.depth_pos]

/-- The gauges of the sheets are positive and small. -/
theorem div_max_pos_le (h : ℝ) : 0 < ε / max h c ∧ ε / max h c ≤ C.width ^ 2 / 64 :=
  ⟨div_pos hB.width_pos (lt_max_of_lt_right hB.height_pos),
    (div_le_div_of_nonneg_left hB.width_pos.le hB.height_pos (le_max_right h c)).trans
      hB.div_le_width⟩

/-- The sheet is near the rim, off it. -/
theorem wallAt_pos_le (t : ℝ) : 0 < C.wallAt c ε t ∧ C.wallAt c ε t ≤ 1 / 8 :=
  C.wall_pos_lt (hB.div_max_pos_le _).1 (hB.div_max_pos_le _).2

/-- The sheet depends continuously on the parameter of the collar. -/
theorem continuous_wallAt : Continuous (C.wallAt c ε) := by
  have h : Continuous fun t : ℝ => ε / max (C.depth * t) c :=
    continuous_const.div ((continuous_const.mul continuous_id).max continuous_const)
      fun t => (lt_max_of_lt_right hB.height_pos).ne'
  unfold wallAt wall
  fun_prop

/-- The parts of the cornered cut over the window. -/
theorem mem_side_window_iff (hφ : P.IsSheet φ) (b : Bool) (l : P.rim φ)
    {s t : Ioo (-1 : ℝ) 1} (ht : 0 ≤ t.1) :
    C.collar (C.window (l, s), t) ∈ (P.cornerCut φ c ε b).side ↔
      bif b then |s.1| ≤ C.wallAt c ε t else C.wallAt c ε t ≤ |s.1| := by
  obtain ⟨hp, hle⟩ := hB.div_max_pos_le (C.depth * t.1)
  have hh : 0 ≤ P.height (C.collar (C.window (l, s), t)) := C.height_nonneg _ ht
  have hm : 0 < max (C.depth * t.1) c := lt_max_of_lt_right hB.height_pos
  have hg : cutGauge φ (C.collar (C.window (l, s), t)) = cutGauge φ (C.window (l, s)).1 := by
    simp only [cutGauge, C.apply_collar l s t ht]
  cases b
  · rw [mem_cornerCut_side_false, and_iff_right hh, hg, C.height_collar, ← div_le_iff₀ hm,
      ← not_lt, C.gauge_window_lt_iff hp hle hφ, not_lt]
    rfl
  · rw [mem_cornerCut_side_true, and_iff_right hh, hg, C.height_collar, ← le_div_iff₀ hm,
      C.gauge_window_le_iff hp hle hφ]
    rfl

/-- The sheets of the cornered cut over the window. -/
theorem mem_sheet_window_iff (hφ : P.IsSheet φ) (l : P.rim φ) {s t : Ioo (-1 : ℝ) 1}
    (ht : 0 ≤ t.1) :
    C.collar (C.window (l, s), t) ∈ Sutured.sheet (P.cornerCut φ c ε) ↔ |s.1| = C.wallAt c ε t := by
  rw [Sutured.sheet, mem_inter_iff, hB.mem_side_window_iff hφ false l ht,
    hB.mem_side_window_iff hφ true l ht]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- Below twice the small height a point of the sheets is a point of a wall. -/
theorem exists_eq_wall (hφ : P.IsSheet φ) {y : N} (hy : y ∈ Sutured.sheet (P.cornerCut φ c ε))
    (hc : P.height y < 2 * c) :
    ∃ l s t, 0 ≤ t.1 ∧ |s.1| = C.wallAt c ε t.1 ∧ C.collar (C.window (l, s), t) = y := by
  obtain ⟨l, s, t, ht, rfl, -⟩ := hB.exists_eq_window hy.2 hc
  exact ⟨l, s, t, ht, (hB.mem_sheet_window_iff hφ l ht).1 hy, rfl⟩

/-- The seams are the two walls in the window. -/
theorem mem_seam_iff (hφ : P.IsSheet φ) {y : N} :
    y ∈ seam P.pattern (P.cornerCut φ c ε) ↔
      ∃ l s, |s.1| = C.wall (ε / c) ∧ (C.window (l, s)).1 = y := by
  have h0 : C.depth * ((0 : ℝ)) ≤ c := by simpa using hB.height_pos.le
  constructor
  · rintro ⟨hy0, hy⟩
    have hy0' : P.height y = 0 := hy0
    obtain ⟨l, s, t, ht, hs, rfl⟩ := hB.exists_eq_wall hφ hy (by linarith [hB.height_pos])
    rw [C.height_collar, mul_eq_zero, or_iff_right C.depth_pos.ne'] at hy0'
    obtain rfl : t = ⟨0, by norm_num⟩ := Subtype.ext hy0'
    exact ⟨l, s, hs.trans (C.wallAt_eq h0), (C.collar_zero _).symm⟩
  · rintro ⟨l, s, hs, rfl⟩
    refine ⟨(C.window (l, s)).2, ?_⟩
    rw [← C.collar_zero (C.window (l, s)), hB.mem_sheet_window_iff hφ l (le_refl (0 : ℝ))]
    exact hs.trans (C.wallAt_eq h0).symm

open scoped Classical in
/-- **The cut near a wall.** In coordinates about a point of a sheet below twice the small height
the sheet is `u = 0`, the collar of the cut is `u ≤ 0`, the first coordinate runs along the rim and
the last along the collar. -/
theorem exists_wallChart (hφ : P.IsSheet φ) {ρ : ℝ → P.rim φ} (hρ : IsOpenEmbedding ρ) {δ : ℝ}
    (hδ : δ = 1 ∨ δ = -1) {s₀ t₀ : Ioo (-1 : ℝ) 1} (ht₀ : 0 ≤ t₀.1)
    (htc : C.depth * t₀ < 2 * c) (hs₀ : s₀.1 = δ * C.wallAt c ε t₀) :
    ∃ Ψ : ℝ × ℝ × ℝ → N, IsOpenEmbedding Ψ ∧ Ψ 0 = C.collar (C.window (ρ 0, s₀), t₀) ∧
      ∀ a u v : ℝ, ∃ s t : Ioo (-1 : ℝ) 1, Ψ (a, u, v) = C.collar (C.window (ρ a, s), t) ∧
        0 < δ * s.1 ∧ C.depth * t.1 < 2 * c ∧
        (0 < t₀.1 → 0 < t.1) ∧ (t₀.1 = 0 → (0 ≤ t.1 ↔ 0 ≤ v) ∧ (t.1 = 0 ↔ v = 0)) ∧
        (0 ≤ t.1 → ∀ b, C.collar (C.window (ρ a, s), t) ∈ (P.cornerCut φ c ε b).side ↔
          bif b then u ≤ 0 else 0 ≤ u) := by
  have hd := C.depth_pos
  have hd8 := hB.eight_mul_lt_depth
  set W := C.wallAt c ε
  have hW : Continuous W := hB.continuous_wallAt
  obtain ⟨hW0, -⟩ := hB.wallAt_pos_le t₀
  obtain ⟨η₁, hη₁, hnear⟩ := Metric.eventually_nhds_iff.1
    ((hW.tendsto t₀.1).eventually_const_lt (half_lt_self hW0))
  have ht1 : t₀.1 < 1 / 4 := by nlinarith [hB.height_pos]
  have hroom : 0 < 2 * c / C.depth - t₀.1 := by
    rw [sub_pos, lt_div_iff₀ hd]
    linarith
  set η := min (min η₁ (W t₀ / 2))
    (min (if t₀.1 = 0 then 1 / 4 else t₀.1) (min (2 * c / C.depth - t₀.1) (1 / 4))) with hηdef
  have hη : 0 < η := by
    refine lt_min (lt_min hη₁ (half_pos hW0)) (lt_min ?_ (lt_min hroom (by norm_num)))
    split_ifs with h
    · norm_num
    · exact lt_of_le_of_ne ht₀ (Ne.symm h)
  have hle : η ≤ η₁ ∧ η ≤ W t₀ / 2 ∧ η ≤ 2 * c / C.depth - t₀.1 ∧ η ≤ 1 / 4 ∧
      (0 < t₀.1 → η ≤ t₀.1) := by
    refine ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), fun h => ?_⟩
    exact (min_le_right _ _).trans ((min_le_left _ _).trans (le_of_eq (if_neg h.ne')))
  let q : ℝ → ℝ := fun x => η * (orderIsoIooNegOneOne ℝ x : ℝ)
  have hq : IsOpenEmbedding q := (Homeomorph.mulLeft₀ η hη.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding)
  have hqb : ∀ x, |q x| < η := fun x => by
    rw [abs_mul, abs_of_pos hη]
    exact mul_lt_of_lt_one_right hη (abs_lt.2 (orderIsoIooNegOneOne ℝ x).2)
  have hqs : ∀ x, (0 ≤ q x ↔ 0 ≤ x) ∧ (q x ≤ 0 ↔ x ≤ 0) ∧ (q x = 0 ↔ x = 0) := fun x => by
    have hmono : StrictMono q := fun a b hab =>
      mul_lt_mul_of_pos_left ((orderIsoIooNegOneOne ℝ).strictMono hab) hη
    have h0 : q 0 = 0 := by simp [q, orderIsoIooNegOneOne, Set.codRestrict]
    exact ⟨by rw [← h0, hmono.le_iff_le, h0], by rw [← h0, hmono.le_iff_le, h0],
      by rw [← h0, hmono.injective.eq_iff, h0]⟩
  have hδ2 : δ * δ = 1 := by rcases hδ with rfl | rfl <;> norm_num
  let K : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun p => (δ * (W (t₀ + p.2) + p.1), t₀ + p.2)
      invFun := fun p => (δ * p.1 - W p.2, p.2 - t₀)
      left_inv := fun p => by simp [← mul_assoc, hδ2]
      right_inv := fun p => by simp [← mul_assoc, hδ2]
      continuous_toFun := (continuous_const.mul ((hW.comp (continuous_const.add continuous_snd)).add
        continuous_fst)).prodMk (continuous_const.add continuous_snd)
      continuous_invFun := ((continuous_const.mul continuous_fst).sub
        (hW.comp continuous_snd)).prodMk (continuous_snd.sub continuous_const) }
  have hbd : ∀ u v, 0 < W (t₀ + q v) + q u ∧ W (t₀ + q v) + q u < 1 ∧
      |t₀.1 + q v| < 1 ∧ C.depth * (t₀ + q v) < 2 * c := fun u v => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hle
    obtain ⟨hu1, hu2⟩ := abs_lt.1 (hqb u)
    obtain ⟨hv1, hv2⟩ := abs_lt.1 (hqb v)
    have hlow := hnear (y := t₀ + q v)
      (by rw [Real.dist_eq, add_sub_cancel_left]; exact (hqb v).trans_le h1)
    obtain ⟨-, hup⟩ := hB.wallAt_pos_le (t₀ + q v)
    refine ⟨by linarith, by linarith, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [← lt_div_iff₀' hd]
    linarith
  have hmem : ∀ p : ℝ × ℝ, (K (q p.1, q p.2)).1 ∈ Ioo (-1 : ℝ) 1 ∧
      (K (q p.1, q p.2)).2 ∈ Ioo (-1 : ℝ) 1 := fun p => by
    obtain ⟨h1, h2, h3, -⟩ := hbd p.1 p.2
    refine ⟨abs_lt.1 ?_, abs_lt.1 h3⟩
    show |δ * (W (t₀ + q p.2) + q p.1)| < 1
    rw [abs_mul, abs_of_pos h1]
    rcases hδ with rfl | rfl <;> simpa using h2
  let G : ℝ × ℝ → Ioo (-1 : ℝ) 1 × Ioo (-1 : ℝ) 1 := fun p =>
    (⟨_, (hmem p).1⟩, ⟨_, (hmem p).2⟩)
  have hG : IsOpenEmbedding G := IsOpenEmbedding.of_comp
    (f := G) (g := Prod.map Subtype.val Subtype.val)
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal)
    (K.isOpenEmbedding.comp (hq.prodMap hq))
  refine ⟨fun p => C.collar (C.window (ρ p.1, (G p.2).1), (G p.2).2), ?_, ?_, fun a u v => ?_⟩
  · exact C.isOpenEmbedding_collar.comp ((C.isOpenEmbedding_window.prodMap IsOpenEmbedding.id).comp
      ((Homeomorph.prodAssoc (P.rim φ) (Ioo (-1 : ℝ) 1) (Ioo (-1 : ℝ) 1)).symm.isOpenEmbedding.comp
        (hρ.prodMap hG)))
  · have h1 : (G (0, 0)).1 = s₀ := Subtype.ext (by
      show δ * (W (t₀ + q 0) + q 0) = s₀
      rw [(hqs 0).2.2.2 rfl, add_zero, add_zero, hs₀])
    have h2 : (G (0, 0)).2 = t₀ := Subtype.ext (by
      show t₀.1 + q 0 = t₀
      rw [(hqs 0).2.2.2 rfl, add_zero])
    show C.collar (C.window (ρ 0, (G (0, 0)).1), (G (0, 0)).2) = _
    rw [h1, h2]
  obtain ⟨hs1, -, -, hs4⟩ := hbd u v
  have hts : (G (u, v)).2.1 = t₀ + q v := rfl
  have hss : (G (u, v)).1.1 = δ * (W (t₀ + q v) + q u) := rfl
  refine ⟨(G (u, v)).1, (G (u, v)).2, rfl, ?_, hs4, fun h => ?_, fun h => ?_, fun ht b => ?_⟩
  · rw [hss, ← mul_assoc, hδ2, one_mul]
    exact hs1
  · rw [hts]
    linarith [(abs_lt.1 (hqb v)).1, hle.2.2.2.2 h]
  · rw [hts, h, zero_add]
    exact ⟨(hqs v).1, (hqs v).2.2⟩
  · have habs : |(G (u, v)).1.1| = W (t₀ + q v) + q u := by
      rw [hss, abs_mul, abs_of_pos hs1]
      rcases hδ with rfl | rfl <;> simp
    rw [hB.mem_side_window_iff hφ b (ρ a) ht, habs, hts]
    cases b <;> simp [W, (hqs u).1, (hqs u).2.1]

end Bounds.IsThin

end Sutured.CutCollar

end Canon

end
