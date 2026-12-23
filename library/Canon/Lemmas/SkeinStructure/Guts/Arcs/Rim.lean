/-
The rim of a block: gaps between the arcs and the marked part.
-/
import Canon.Lemmas.SkeinStructure.Guts.Arcs.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Convex

/-!
# The rim of a block

Next to each arc there are angles off all the arcs, so every marked point has a marked point off
the arcs near it, and when the ends of all arcs of a block are marked and some point is, the
whole free rim is.

## Main results

* `SkeinStructure.Guts.Blocks.eventually_notMem_right`: angles just after an arc.
* `SkeinStructure.Guts.Blocks.exists_gap`: marked angles off the arcs.
* `SkeinStructure.Guts.Blocks.freeRim_subset_marked`: marked ends mark all the free rim.
-/

open Set Topology Metric Filter
open scoped unitInterval Real

noncomputable section

namespace SkeinStructure.Guts

/-- The interior of the disc with any part of the rim is preconnected. -/
theorem isPreconnected_compl_of_subset_rim {S : Set (closedBall (0 : ℂ) 1)}
    (hS : ∀ z ∈ S, ‖(z : ℂ)‖ = 1) : IsPreconnected Sᶜ := by
  have hb : IsPreconnected {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1} := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have : (Subtype.val '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1}) = ball (0 : ℂ) 1 := by
      ext w
      simp only [mem_image, mem_ofPred_eq, mem_ball_zero_iff, Subtype.exists,
        mem_closedBall_zero_iff, exists_and_left, exists_prop]
      exact ⟨fun ⟨_, h, _, e⟩ => e ▸ h, fun h => ⟨w, h, h.le, rfl⟩⟩
    rw [this]
    exact (convex_ball (0 : ℂ) 1).isPreconnected
  refine hb.subset_closure (fun z hz h => (ne_of_lt hz) (hS z h)) fun z _ => ?_
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  have : (Subtype.val '' {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ < 1}) = ball (0 : ℂ) 1 := by
    ext w
    simp only [mem_image, mem_ofPred_eq, mem_ball_zero_iff, Subtype.exists,
      mem_closedBall_zero_iff, exists_and_left, exists_prop]
    exact ⟨fun ⟨_, h, _, e⟩ => e ▸ h, fun h => ⟨w, h, h.le, rfl⟩⟩
  rw [mem_preimage, this, closure_ball (0 : ℂ) one_ne_zero]
  exact z.2

/-- Shifting an interval of angles by whole turns gives the same points. -/
theorem image_anglePoint_add_int (a b : ℝ) (n : ℤ) :
    anglePoint '' uIcc (a + n * (2 * π)) (b + n * (2 * π)) = anglePoint '' uIcc a b := by
  rw [← range_rimArc, ← range_rimArc, rimArc_add_int]

/-- Of two disjoint intervals of the line, one is before the other. -/
theorem uIcc_lt_of_disjoint {a b c d : ℝ} (h : Disjoint (uIcc a b) (uIcc c d))
    (hac : a < c) : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc c d, x < y := by
  intro x hx y hy
  by_contra hxy
  have hxy' := not_lt.1 hxy
  by_cases hyc : y ≤ a
  · exact disjoint_left.1 h left_mem_uIcc
      (uIcc_subset_uIcc_left hy (mem_uIcc.2 (Or.inr ⟨hyc, hac.le⟩)))
  · refine disjoint_left.1 h (uIcc_subset_uIcc_left hx ?_) hy
    exact mem_uIcc.2 (Or.inl ⟨(not_le.1 hyc).le, hxy'⟩)

namespace Blocks

variable {X : Type*} [TopologicalSpace X] {P W : Set X} {b k : ℕ} (B : Blocks P W b k)

/-- The points of an arc are the points of its angles, lifted anyhow. -/
theorem range_arc (j : Fin k × Bool) (n : ℤ) :
    range (B.arc j) =
      anglePoint '' uIcc (B.first j + n * (2 * π)) (B.last j + n * (2 * π)) := by
  rw [image_anglePoint_add_int]
  exact range_rimArc _ _

/-- An angle off the arcs lifts every arc into the turn after it. -/
theorem exists_lift {r : Fin b} {φ : ℝ}
    (hφ : ∀ i, B.owner i = r → anglePoint φ ∉ range (B.arc i)) {j : Fin k × Bool}
    (hj : B.owner j = r) :
    ∃ n : ℤ, uIcc (B.first j + n * (2 * π)) (B.last j + n * (2 * π)) ⊆ Ioo φ (φ + 2 * π) :=
  exists_shift (le_refl φ) (by
    rw [← range_rimArc, Icc_self, image_singleton, disjoint_singleton_right]
    exact hφ j hj)

/-- An arc is closed. -/
theorem isClosed_range_arc (j : Fin k × Bool) : IsClosed (range (B.arc j)) :=
  (isCompact_range (B.continuous_arc j)).isClosed

/-- Near an angle off all arcs but one, only that arc is met. -/
theorem eventually_notMem_other {j : Fin k × Bool} {θ : ℝ} (hθ : anglePoint θ ∈ range (B.arc j)) :
    ∀ᶠ g in 𝓝 θ, ∀ i, B.owner i = B.owner j → i ≠ j → anglePoint g ∉ range (B.arc i) := by
  refine eventually_all.2 fun i => ?_
  by_cases hi : B.owner i = B.owner j ∧ i ≠ j
  · have hθi : anglePoint θ ∉ range (B.arc i) := fun h =>
      disjoint_left.1 (B.disjoint_arcs hi.2 hi.1) h hθ
    filter_upwards [(continuous_anglePoint.tendsto θ).eventually
      ((B.isClosed_range_arc i).isOpen_compl.mem_nhds hθi)] with g hg _ _ using hg
  · exact Eventually.of_forall fun g h h' => absurd ⟨h, h'⟩ hi

/-- Angles just after the end of an arc are off all arcs. -/
theorem eventually_notMem_right {j : Fin k × Bool} {u v : ℝ} (huv : u ≤ v)
    (hv : v < u + 2 * π) (h : range (B.arc j) = anglePoint '' Icc u v) :
    ∀ᶠ g in 𝓝[>] v, ∀ i, B.owner i = B.owner j → anglePoint g ∉ range (B.arc i) := by
  filter_upwards [nhdsWithin_le_nhds (B.eventually_notMem_other (θ := v)
    (h ▸ mem_image_of_mem _ (right_mem_Icc.2 huv))), Ioo_mem_nhdsGT hv] with g hg hg' i hi
  by_cases hij : i = j
  · subst hij
    rw [h]
    rintro ⟨α, hα, he⟩
    have := injOn_anglePoint u (Icc_subset_Ico_right hv hα)
      ⟨by linarith [hg'.1], hg'.2⟩ he
    linarith [hα.2, hg'.1]
  · exact hg i hi hij

/-- Angles just before the start of an arc are off all arcs. -/
theorem eventually_notMem_left {j : Fin k × Bool} {u v : ℝ} (huv : u ≤ v)
    (hv : v < u + 2 * π) (h : range (B.arc j) = anglePoint '' Icc u v) :
    ∀ᶠ g in 𝓝[<] u, ∀ i, B.owner i = B.owner j → anglePoint g ∉ range (B.arc i) := by
  filter_upwards [nhdsWithin_le_nhds (B.eventually_notMem_other (θ := u)
    (h ▸ mem_image_of_mem _ (left_mem_Icc.2 huv))),
    Ioo_mem_nhdsLT (show v - 2 * π < u by linarith)] with g hg hg' i hi
  by_cases hij : i = j
  · subst hij
    rw [h]
    rintro ⟨α, hα, he⟩
    rw [← anglePoint_add_two_pi g] at he
    have := injOn_anglePoint u (Icc_subset_Ico_right hv hα)
      ⟨by linarith [hg'.1], by linarith [hg'.2]⟩ he
    linarith [hα.2, hg'.1]
  · exact hg i hi hij

/-- Every marked point has marked angles off the arcs near it. -/
theorem exists_gap {r : Fin b} {z : closedBall (0 : ℂ) 1} (hz : z ∈ B.marked r) :
    ∃ φ δ : ℝ, 0 < δ ∧ ∀ α ∈ Icc (φ - δ) (φ + δ),
      anglePoint α ∈ B.marked r ∧ ∀ i, B.owner i = r → anglePoint α ∉ range (B.arc i) := by
  obtain ⟨hn, hfree⟩ := B.marked_subset r hz
  -- an angle off the arcs and near enough
  obtain ⟨θ, -, hθ⟩ := exists_anglePoint_eq hn 0
  have hev : ∀ᶠ g in 𝓝 θ, (∀ i, B.owner i = r → anglePoint g ∉ range (B.arc i)) →
      anglePoint g ∈ B.marked r := by
    filter_upwards [(continuous_anglePoint.tendsto θ).eventually
      (hθ.symm ▸ B.eventually_marked hz)] with g hg hoff
    exact hg ⟨norm_anglePoint _, fun i hi t ht => absurd ⟨t, ht⟩ (hoff i hi)⟩
  obtain ⟨g, hgm, hgoff⟩ : ∃ g, anglePoint g ∈ B.marked r ∧
      ∀ i, B.owner i = r → anglePoint g ∉ range (B.arc i) := by
    by_cases h : ∀ i, B.owner i = r → anglePoint θ ∉ range (B.arc i)
    · exact ⟨θ, hθ ▸ hz, h⟩
    · simp only [not_forall, not_not, exists_prop] at h
      obtain ⟨i, hi, t, ht⟩ := h
      have hlt := abs_lt.1 (B.abs_sub_lt i)
      rw [hθ] at ht
      obtain ⟨n, hn'⟩ : ∃ n : ℤ, B.first i + (t : ℝ) * (B.last i - B.first i) =
          θ + n * (2 * π) := anglePoint_eq_iff.1 (ht.trans hθ.symm)
      have hrange := B.range_arc i (-n)
      have hpick : ∀ (l : Filter ℝ) [l.NeBot], l ≤ 𝓝 θ →
          (∀ᶠ g in l, ∀ j, B.owner j = B.owner i → anglePoint g ∉ range (B.arc j)) →
          ∃ g, anglePoint g ∈ B.marked r ∧
            ∀ j, B.owner j = r → anglePoint g ∉ range (B.arc j) := by
        intro l _ hl hoff
        obtain ⟨g, hg, hg'⟩ := ((hev.filter_mono hl).and hoff).exists
        have hg'' := fun j (hj : B.owner j = r) => hg' j (hj.trans hi.symm)
        exact ⟨g, hg hg'', hg''⟩
      rcases hfree i hi t ht with rfl | rfl
      · simp only [Icc.coe_zero, zero_mul, add_zero] at hn'
        rcases lt_or_gt_of_ne (B.first_ne_last i) with hl | hl
        · rw [uIcc_of_le (by linarith)] at hrange
          have := B.eventually_notMem_left (by linarith) (by linarith) hrange
          rw [show B.first i + ((-n : ℤ) : ℝ) * (2 * π) = θ by push_cast; linarith] at this
          exact hpick _ nhdsWithin_le_nhds this
        · rw [uIcc_of_ge (by linarith)] at hrange
          have := B.eventually_notMem_right (by linarith) (by linarith) hrange
          rw [show B.first i + ((-n : ℤ) : ℝ) * (2 * π) = θ by push_cast; linarith] at this
          exact hpick _ nhdsWithin_le_nhds this
      · simp only [Icc.coe_one, one_mul] at hn'
        rcases lt_or_gt_of_ne (B.first_ne_last i) with hl | hl
        · rw [uIcc_of_le (by linarith)] at hrange
          have := B.eventually_notMem_right (by linarith) (by linarith) hrange
          rw [show B.last i + ((-n : ℤ) : ℝ) * (2 * π) = θ by push_cast; linarith] at this
          exact hpick _ nhdsWithin_le_nhds this
        · rw [uIcc_of_ge (by linarith)] at hrange
          have := B.eventually_notMem_left (by linarith) (by linarith) hrange
          rw [show B.last i + ((-n : ℤ) : ℝ) * (2 * π) = θ by push_cast; linarith] at this
          exact hpick _ nhdsWithin_le_nhds this
  have hnb : ∀ᶠ α in 𝓝 g, anglePoint α ∈ B.marked r ∧
      ∀ i, B.owner i = r → anglePoint α ∉ range (B.arc i) := by
    have h1 : ∀ᶠ α in 𝓝 g, ∀ i, B.owner i = r → anglePoint α ∉ range (B.arc i) :=
      eventually_all.2 fun i => by
        by_cases hi : B.owner i = r
        · filter_upwards [(continuous_anglePoint.tendsto g).eventually
            ((B.isClosed_range_arc i).isOpen_compl.mem_nhds (hgoff i hi))] with α hα _ using hα
        · exact Eventually.of_forall fun α h => absurd h hi
    filter_upwards [h1, (continuous_anglePoint.tendsto g).eventually
      (B.eventually_marked hgm)] with α hα hm
    exact ⟨hm ⟨norm_anglePoint _, fun i hi t ht => absurd ⟨t, ht⟩ (hα i hi)⟩, hα⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnb
  refine ⟨g, δ / 2, half_pos hδ, fun α hα => hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hα.1, hα.2]

/-- An angle inside an arc has lower angles in the arc. -/
theorem eventually_mem_arc {j : Fin k × Bool} {t : I} (h0 : t ≠ 0) (h1 : t ≠ 1) {θ : ℝ}
    (h : B.arc j t = anglePoint θ) : ∀ᶠ g in 𝓝 θ, anglePoint g ∈ range (B.arc j) := by
  obtain ⟨n, hn⟩ := anglePoint_eq_iff.1 h
  have hd : B.last j - B.first j ≠ 0 := sub_ne_zero.2 (B.first_ne_last j).symm
  have hc : Continuous fun g : ℝ => (g + n * (2 * π) - B.first j) / (B.last j - B.first j) := by
    fun_prop
  have hmem : (θ + n * (2 * π) - B.first j) / (B.last j - B.first j) ∈ Ioo (0 : ℝ) 1 := by
    rw [← hn, add_sub_cancel_left, mul_div_assoc, div_self hd, mul_one]
    exact ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
  filter_upwards [(hc.tendsto θ).eventually (Ioo_mem_nhds hmem.1 hmem.2)] with g hg
  refine ⟨⟨_, Ioo_subset_Icc_self hg⟩, ?_⟩
  refine anglePoint_eq_iff.2 ⟨n, ?_⟩
  simp only
  field_simp
  ring

/-- When the ends of the arcs of a block are marked, and some point is, the free rim is. -/
theorem freeRim_subset_marked {r : Fin b} (hne : (B.marked r).Nonempty)
    (hends : ∀ j, B.owner j = r → ∀ t : I, (t = 0 ∨ t = 1) → B.arc j t ∈ B.marked r) :
    B.freeRim r ⊆ B.marked r := by
  intro z hz
  obtain ⟨θ, -, rfl⟩ := exists_anglePoint_eq hz.1 0
  let T : Set (closedBall (0 : ℂ) 1) :=
    B.marked r ∪ ⋃ j ∈ {j | B.owner j = r}, range (B.arc j)
  have hT : IsClosed T := (B.isClosed_marked r).union
    ((toFinite _).isClosed_biUnion fun j _ => B.isClosed_range_arc j)
  obtain ⟨w, hw⟩ := hne
  obtain ⟨α₀, hα₀, hα₀w⟩ := exists_anglePoint_eq (B.marked_subset r hw).1 θ
  let S : Set ℝ := Icc θ α₀ ∩ anglePoint ⁻¹' T
  have hS : IsCompact S := isCompact_Icc.inter_right (hT.preimage continuous_anglePoint)
  have hSne : S.Nonempty := ⟨α₀, right_mem_Icc.2 hα₀.1, Or.inl (hα₀w.symm ▸ hw)⟩
  obtain ⟨⟨hs1, hs2⟩, hsT⟩ := hS.sInf_mem hSne
  have hbefore : ∀ α ∈ Ico θ (sInf S), anglePoint α ∉ T := fun α hα hαT =>
    (notMem_of_lt_csInf hα.2 hS.bddBelow) ⟨⟨hα.1, hα.2.le.trans hs2⟩, hαT⟩
  have hsm : anglePoint (sInf S) ∈ B.marked r := by
    rcases hsT with h | h
    · exact h
    · simp only [mem_iUnion, mem_ofPred_eq] at h
      obtain ⟨j, hj, t, ht⟩ := h
      by_cases he : t = 0 ∨ t = 1
      · exact ht ▸ hends j hj t he
      · rw [not_or] at he
        rcases eq_or_lt_of_le hs1 with h' | h'
        · exact absurd (hz.2 j hj t (ht.trans (by rw [h']))) (not_or.2 he)
        · have he' : ∀ᶠ g in 𝓝[<] sInf S, g ∈ Ioo θ (sInf S) := Ioo_mem_nhdsLT h'
          obtain ⟨g, hg, hgm⟩ := (he'.and
            ((B.eventually_mem_arc he.1 he.2 ht).filter_mono nhdsWithin_le_nhds)).exists
          exact absurd (Or.inr (mem_iUnion₂.2 ⟨j, hj, hgm⟩))
            (hbefore g ⟨hg.1.le, hg.2⟩)
  rcases eq_or_lt_of_le hs1 with h' | h'
  · rw [h']; exact hsm
  · have he' : ∀ᶠ g in 𝓝[<] sInf S, g ∈ Ioo θ (sInf S) := Ioo_mem_nhdsLT h'
    obtain ⟨g, hg, hgm⟩ := (he'.and
      (((continuous_anglePoint.tendsto _).eventually (B.eventually_marked hsm)).filter_mono
        nhdsWithin_le_nhds)).exists
    refine absurd (Or.inl (hgm ⟨norm_anglePoint _, fun j hj t ht => ?_⟩))
      (hbefore g ⟨hg.1.le, hg.2⟩)
    exact (hbefore g ⟨hg.1.le, hg.2⟩ (Or.inr (mem_iUnion₂.2 ⟨j, hj, t, ht⟩))).elim

end Blocks

end SkeinStructure.Guts

end
