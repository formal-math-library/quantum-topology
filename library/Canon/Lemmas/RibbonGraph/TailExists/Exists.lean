/-
Existence of systems of tails of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.TailExists.Width

/-!
# Existence of systems of tails

Every ribbon diagram has a system of descending tails with level rows that is clear for all
narrower bands, whose feet lie in a prescribed interval of the centre line of the bottom face that
contains no point of the bottom of the diagram, in the order of the coupons, and whose bands meet
no square of a coupon below their bases: `RibbonGraphB.Diagram.exists_tailSystem`.

The tails are thin bands (`RibbonGraphB.Diagram.tailOfWidth`) around cores in general position
(`RibbonGraphB.Diagram.exists_cores`).
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

open TailExists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {A B : Boundary C} (D : Diagram A B)

/-- The tail of the coupon `c` of an admissible half width `w`: the band of half width `w` around
the core of the coupon at the scale `m`, along a path of positions that follows the column of the
square near its base and ends at the foot of the coupon in the interval `(a, b)`. -/
def tailOfWidth {a b m : ℝ} {Q : Fin D.graph.coupons → ℝ → ℝ × ℝ}
    {v : Fin D.graph.coupons → ℝ × ℝ} {δ : ℝ} {c : Fin D.graph.coupons} {w : ℝ} (h0 : 0 < a)
    (hab : a < b) (h1 : b < 1) (hZ : IsZone (D.plaque c) (D.tailColumn c) m)
    (hQc : ContDiff ℝ ∞ (Q c))
    (hQ : ∀ t, -(5 / 2 * m) ≤ t → Q c t = colPos (D.plaque c) (D.tailColumn c) t)
    (hQf : ∀ t, t ≤ m - D.tailDepth m c → Q c t = D.tailFoot a b c)
    (hw : D.IsTailWidth a b m Q v δ c w) : D.Tail c where
  chart := D.tailMap m Q v c
  column := D.tailColumn c
  halfWidth := w
  depth := D.tailDepth m c
  shift := (D.tailFoot a b c).2 - D.tailColumn c
  margin := m
  chart_contDiff := contDiff_tailMap m v hQc
  margin_pos := hZ.pos
  margin_lt := lt_of_lt_of_le (by linarith [hZ.pos]) hZ.depth
  halfWidth_pos := hw.pos
  column_pos := by linarith [hw.lt_tailGap, (D.tailColumn_spec c).2.1]
  lt_column x hx := by linarith [(D.tailColumn_spec c).2.2.2 x hx, hw.lt_tailGap]
  column_lt := by linarith [(D.tailColumn_spec c).2.2.1, hw.lt_tailGap]
  chart_eq q hq := tailMap_of_ge hZ.pos Q v c hq.le
  chart_foot q hq := tailChart_foot hZ.pos hZ.depth _ hq.le (hQf q.2 hq.le)
  foot_pos := by linarith [(tailFoot_mem (D := D) hab c).1, hw.lt_footGap, hw.pos]
  foot_lt := by linarith [(tailFoot_mem (D := D) hab c).2, hw.lt_footGap, hw.pos]
  chart_immersion := by
    rintro q (hq | hq)
    · rw [fderiv_tailMap_of_gt hZ.pos Q v c (by linarith [hq.2.1, hZ.pos])]
      exact D.plaque_immersion c q hq
    · exact hw.injective_fderiv q hq
  chart_mem_openCube := by
    intro q hq hlt
    have hm := hZ.pos
    have hΛ : 7 * m ≤ D.tailDepth m c := hZ.depth
    rcases le_or_gt q.2 (m - D.tailDepth m c) with h | h
    · -- the scale is less than `1`, since the core passes the height `m` inside the cube
      have hmem := hw.mem_openCube (D.tailColumn c, m - D.tailDepth m c)
        ⟨⟨by linarith [hw.pos], by linarith [hw.pos]⟩, by simp only; linarith,
          by simp only; linarith⟩
      rw [tailMap_core hm v hQ] at hmem
      have hdep : D.tailDepth m c = coreDepth (D.plaque c) (D.tailColumn c) m := rfl
      have hm1 : m < 1 := by
        have h2 := hmem.2.2
        rw [tailCore, core_height, coreHeight_of_le hm (by linarith)] at h2
        linarith
      have hf := tailFoot_mem (D := D) hab c
      have hfg := hw.lt_footGap
      rw [tailMap, tailChart_foot hm hZ.depth _ h (hQf q.2 h)]
      have hq1 := hq.1
      exact ⟨⟨⟨by norm_num [tailFoot], by norm_num [tailFoot]⟩,
        by simp only; linarith [hq1.1, hw.pos], by simp only; linarith [hq1.2, hw.pos]⟩,
        by simp only; linarith, by simp only; linarith⟩
    · exact hw.mem_openCube q ⟨hq.1, by linarith, hq.2.2⟩

/-- **Existence of tails.** Let `(a, b)` be an interval of the centre line of the bottom face of
the cube that contains no point of the bottom of a ribbon diagram. The diagram has a system of
tails that is clear for all narrower bands, on the columns `tailColumn`, with pairwise disjoint
bands, whose tails descend and have level rows below twice their margins, whose feet lie in the
interval `(a, b)`, the feet of the coupons in the order of the coupons, and whose bands meet no
square of a coupon below their bases. -/
theorem exists_tailSystem {a b : ℝ} (h0 : 0 < a) (hab : a < b) (h1 : b < 1)
    (hA : ∀ p ∈ A.pts, ∀ y ∈ Icc a b, p.1 ≠ (1 / 2, y)) :
    ∃ τ : D.TailSystem, τ.IsFanClear ∧ (∀ c, (τ c).column = D.tailColumn c) ∧
      (∀ c c', c ≠ c' → Disjoint ((τ c).chart '' (τ c).band) ((τ c').chart '' (τ c').band)) ∧
      (∀ c, (τ c).IsMonotone) ∧
      (∀ c, ∀ q : ℝ × ℝ, q.2 ≤ -(2 * (τ c).margin) →
        (fderiv ℝ (τ c).chart q (1, 0)).2.2 = 0) ∧
      (∀ c, a < (τ c).shift + (τ c).column - (τ c).halfWidth ∧
        (τ c).shift + (τ c).column + (τ c).halfWidth < b) ∧
      (∀ c c', c < c' → (τ c).shift + (τ c).column + (τ c).halfWidth <
        (τ c').shift + (τ c').column - (τ c').halfWidth) ∧
      ∀ c c', ∀ q ∈ (τ c).band, q.2 < 0 → (τ c).chart q ∉ D.plaque c' '' unitSquare := by
  obtain ⟨m, Q, v, hZ, hQc, hQ, hQf, hstr, hsq, hleg, hdisj, hcube, hcollar⟩ :=
    D.exists_cores h0 hab h1 hA
  -- the cores, the images of the skeletons, and what the band of a coupon has to avoid
  set E : Fin D.graph.coupons → Set (ℝ × ℝ × ℝ) :=
    fun c => D.tailCore m Q v c '' Icc (-(D.tailDepth m c)) 0 with hE
  set L : Fin D.graph.coupons → Set (ℝ × ℝ × ℝ) :=
    fun c => D.plaque c '' D.skeleton c (D.tailColumn c) with hL
  have hEc : ∀ c, IsCompact (E c) := fun c =>
    isCompact_Icc.image (contDiff_core (D.plaque_contDiff c) (hQc c) _).continuous
  have hLc : ∀ c, IsCompact (L c) := fun c =>
    (D.isCompact_skeleton c _).image (D.plaque_contDiff c).continuous
  have hEL : ∀ c c', c ≠ c' → Disjoint (E c) (L c' ∪ E c') := by
    intro c c' hne
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ (⟨q, hq, heq⟩ | ⟨t', ht', heq⟩)
    · obtain ⟨ℓ, hq⟩ := mem_iUnion.1 hq
      obtain ⟨rfl, s, hs, rfl⟩ := mem_iUnion.1 hq
      exact hleg c ℓ t ht s hs (Or.inl hne.symm) heq.symm
    · exact hdisj c c' hne t ht t' ht' heq.symm
  obtain ⟨δ, hδ, hδd⟩ := exists_pos_forall_finite
    (P := fun (c : Fin D.graph.coupons) δ => ∀ c', c ≠ c' →
      Disjoint (Metric.thickening δ (E c)) (Metric.thickening δ (L c' ∪ E c')))
    (fun c => by
      obtain ⟨δ, hδ, h⟩ := exists_pos_forall_finite
        (P := fun (c' : Fin D.graph.coupons) δ => c ≠ c' →
          Disjoint (Metric.thickening δ (E c)) (Metric.thickening δ (L c' ∪ E c')))
        (fun c' => by
          by_cases hne : c = c'
          · exact ⟨1, one_pos, fun _ _ _ h => absurd hne h⟩
          · obtain ⟨δ, hδ, h⟩ := (hEL c c' hne).exists_thickenings (hEc c)
              ((hLc c').union (hEc c')).isClosed
            exact ⟨δ, hδ, fun δ' _ hle _ =>
              h.mono (Metric.thickening_mono hle _) (Metric.thickening_mono hle _)⟩)
      exact ⟨δ, hδ, fun δ' h0 hle c' hne => h c' δ' h0 hle hne⟩)
  -- a half width that is admissible for all coupons
  obtain ⟨w, hw, hW⟩ := exists_pos_forall_finite
    (P := fun (c : Fin D.graph.coupons) w => D.IsTailWidth a b m Q v δ c w)
    (fun c => exists_isTailWidth hab hδ c (hZ c) (hQc c) (hQ c) (hstr c)
      (fun c' => hsq c c') (hcube c) (hcollar c))
  have hW' : ∀ c, D.IsTailWidth a b m Q v δ c w := fun c => hW c w hw le_rfl
  let τ : D.TailSystem := fun c =>
    D.tailOfWidth h0 hab h1 (hZ c) (hQc c) (hQ c) (hQf c) (hW' c)
  have hfoot : ∀ c, (τ c).shift + (τ c).column = (D.tailFoot a b c).2 := fun c =>
    sub_add_cancel _ _
  refine ⟨τ, ⟨?_, ?_, ?_⟩, fun c => rfl, ?_, fun c q hq => (hW' c).height_pos q hq,
    fun c q hq => fderiv_tailChart_fst_height (hZ c).pos (D.plaque_contDiff c) (hQc c) _ hq,
    fun c => ?_, fun c c' hcc => ?_, fun c c' q hq hq0 => (hW' c).off_squares q hq hq0 c'⟩
  · rintro c r s hs ⟨q, hq, heq⟩
    exact (hW' c).strand_notMem q hq r s hs heq
  · intro c c' hne
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', heq⟩
    have h1 : (τ c).chart q ∈ Metric.thickening δ (E c) := (hW' c).band_subset q hq
    have h2 : (τ c).chart q ∈ Metric.thickening δ (L c' ∪ E c') := by
      rw [← heq]
      rcases τ.fan_subset c' hq' with ⟨hsq', hq'⟩ | hq'
      · have hK : (τ c').chart q' = D.plaque c' q' :=
          tailMap_of_ge (hZ c').pos Q v c' (by linarith [hsq'.2.1, (hZ c').pos])
        rw [hK]
        exact Metric.thickening_subset_of_subset δ subset_union_left
          ((hW' c').skeleton_subset q' hq')
      · exact Metric.thickening_subset_of_subset δ subset_union_right
          ((hW' c').band_subset q' hq')
    exact Set.disjoint_left.1 (hδd c δ hδ le_rfl c' hne) h1 h2
  · intro c
    refine (hW' c).injOn.mono (union_subset ?_ subset_union_right)
    exact (τ.fan_subset c).trans (union_subset_union_left _ inter_subset_right)
  · intro c c' hne
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, rfl⟩ ⟨q', hq', heq⟩
    have h2 : (τ c).chart q ∈ Metric.thickening δ (L c' ∪ E c') := by
      rw [← heq]
      exact Metric.thickening_subset_of_subset δ subset_union_right
        ((hW' c').band_subset q' hq')
    exact Set.disjoint_left.1 (hδd c δ hδ le_rfl c' hne) ((hW' c).band_subset q hq) h2
  · have hf := tailFoot_mem (D := D) hab c
    rw [hfoot c]
    have : (τ c).halfWidth = w := rfl
    constructor <;> linarith [(hW' c).lt_footGap, footGap_pos (D := D) hab]
  · rw [hfoot c, hfoot c']
    have hw1 : (τ c).halfWidth = w := rfl
    have hw2 : (τ c').halfWidth = w := rfl
    have hgap := footGap_le_abs_sub (D := D) hab hcc.ne
    rw [tailFoot_snd, tailFoot_snd] at hgap ⊢
    have hcc' : ((c : ℕ) : ℝ) + 1 ≤ ((c' : ℕ) : ℝ) := by exact_mod_cast hcc
    have hg := footGap_pos (D := D) hab
    nlinarith [(hW' c).lt_footGap]

end Diagram

end RibbonGraphB

end
