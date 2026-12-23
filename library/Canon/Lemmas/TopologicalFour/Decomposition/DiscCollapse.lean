/-
A body with a flat spanning disc is recursively starlike-equivalent.
-/
import Canon.TopologicalFour.Decomposition.Shapes
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Topology.Algebra.Module.Equiv

/-!
# A body around a flat spanning disc

In a product `E × F` of normed spaces let `D` be the flat disc `‖z.1‖ ≤ 1`, `z.2 = 0`, and let `C`
be a closed set of pairs radius × second coordinate, star-convex at `(1, 0)`, in which the radius
runs from `1` to `3` and the second coordinate has norm at most `1`.  Turned about the axis, `C`
gives a body `{z | (‖z.1‖, z.2) ∈ C}` (for two planes: a thickened circle, spanned by `D`).

* `TopologicalFour.exists_discCollapse`: a map of `E × F`, the identity outside a box, collapses
  `D` and nothing else, and carries the body with `D` to a set that is star-convex at the origin.
* `TopologicalFour.isRecursivelyStarlikeEquivalent_body_disc`: in a compact Hausdorff space with a
  chart that covers the box, what lies over the body with `D` is recursively starlike-equivalent
  in `E × F`.
* `TopologicalFour.isRecursivelyStarlikeEquivalent_congr_model`: change of the model by a linear
  homeomorphism.
-/

open Metric Set Topology TopologicalFour.Decomposition

namespace TopologicalFour

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The amount by which a radius is pulled in: the radius up to `1`, then `1` up to `3`, then
linearly down to zero at `4`.  It grows no faster than the radius. -/
theorem discProfile_sub_le {a b : ℝ} (hab : a ≤ b) :
    max 0 (min b (min 1 (4 - b))) - max 0 (min a (min 1 (4 - a))) ≤ b - a := by
  simp only [max_def, min_def]
  split_ifs <;> linarith

/-- There is a continuous surjection of `E × F`, the identity outside the box of radii `4` and
`1`, which collapses the flat disc `‖z.1‖ ≤ 1`, `z.2 = 0` and nothing else, and carries the
body over `C` together with this disc to a set star-convex at the origin. -/
theorem exists_discCollapse {C : Set (ℝ × F)}
    (hC : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 ≤ 3 ∧ ‖p.2‖ ≤ 1) (hstar : StarConvex ℝ ((1 : ℝ), (0 : F)) C) :
    ∃ q : E × F → E × F, Continuous q ∧ Function.Surjective q ∧
      (∀ z w, q z = q w ↔
        z = w ∨ ((‖z.1‖ ≤ 1 ∧ z.2 = 0) ∧ (‖w.1‖ ≤ 1 ∧ w.2 = 0))) ∧
      (∀ z, ¬ (‖z.1‖ ≤ 4 ∧ ‖z.2‖ ≤ 1) → q z = z) ∧
      (∀ z, ‖z.1‖ ≤ 4 ∧ ‖z.2‖ ≤ 1 → ‖(q z).1‖ ≤ 4 ∧ ‖(q z).2‖ ≤ 1) ∧
      (0 : E × F) ∈ q '' ({z | (‖z.1‖, z.2) ∈ C} ∪ {z | ‖z.1‖ ≤ 1 ∧ z.2 = 0}) ∧
      StarConvex ℝ (0 : E × F)
        (q '' ({z | (‖z.1‖, z.2) ∈ C} ∪ {z | ‖z.1‖ ≤ 1 ∧ z.2 = 0})) := by
  set c : ℝ → ℝ := fun r => max 0 (min r (min 1 (4 - r)))
  set k : ℝ → ℝ := fun r => max 0 (min 1 (4 - r)) / max r 1
  set s : ℝ → ℝ := fun t => max 0 (1 - t)
  set q : E × F → E × F := fun z => ((1 - s ‖z.2‖ * k ‖z.1‖) • z.1, z.2)
  have hkc : ∀ r, 0 ≤ r → k r * r = c r := fun r hr => by
    rcases le_total r 1 with h | h
    · simp [k, c, max_eq_right h, min_eq_left (show (1 : ℝ) ≤ 4 - r by linarith), min_eq_left h,
        max_eq_right hr]
    · simp [k, c, max_eq_left h, min_eq_right (le_trans (min_le_left 1 (4 - r)) h),
        (show r ≠ 0 by linarith)]
  have hs0 : ∀ t, 0 ≤ s t := fun t => le_max_left _ _
  have hs1 : ∀ t, 0 ≤ t → s t ≤ 1 := fun t ht => max_le zero_le_one (by linarith)
  have hk0 : ∀ r, 0 ≤ k r := fun r =>
    div_nonneg (le_max_left _ _) (le_trans zero_le_one (le_max_right _ _))
  have hk1 : ∀ r, k r ≤ 1 := fun r => div_le_one_of_le₀
    (max_le (le_trans zero_le_one (le_max_right _ _)) (le_trans (min_le_left _ _) (le_max_right _ _)))
    (le_trans zero_le_one (le_max_right _ _))
  have hlam : ∀ r t, 0 ≤ t → 0 ≤ 1 - s t * k r := fun r t ht => by
    nlinarith [hs0 t, hs1 t ht, hk0 r, hk1 r]
  -- the radius of the image
  have hnorm : ∀ z : E × F, ‖(q z).1‖ = ‖z.1‖ - s ‖z.2‖ * c ‖z.1‖ := fun z => by
    simp only [q]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hlam _ _ (norm_nonneg _)), sub_mul, one_mul,
      mul_assoc, hkc _ (norm_nonneg _)]
  have hc4 : ∀ r, 4 ≤ r → c r = 0 := fun r h =>
    max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (by linarith)))
  have hc13 : ∀ r, 1 ≤ r → r ≤ 3 → c r = 1 := fun r h h' => by
    simp [c, min_eq_left (show (1 : ℝ) ≤ 4 - r by linarith), min_eq_right h]
  have hc0 : ∀ r, 0 ≤ r → r ≤ 1 → c r = r := fun r h h' => by
    simp [c, min_eq_left (show (1 : ℝ) ≤ 4 - r by linarith), min_eq_left h', max_eq_right h]
  -- for a fixed second coordinate the radius moves monotonically
  have hmono : ∀ t, 0 < t → ∀ a b : ℝ, a < b → a - s t * c a < b - s t * c b := fun t ht a b h => by
    have h1 : s t < 1 := max_lt zero_lt_one (by linarith)
    have h2 : c b - c a ≤ b - a := discProfile_sub_le h.le
    rcases le_total (c b) (c a) with h3 | h3
    · nlinarith [hs0 t]
    · nlinarith [hs0 t]
  have hflat : ∀ a b : ℝ, 0 ≤ a → a < b → 1 < b → a - c a < b - c b := fun a b ha h hb => by
    rcases le_total a 1 with ha1 | ha1
    · have : c b ≤ 1 := max_le zero_le_one (le_trans (min_le_right _ _) (min_le_left _ _))
      rw [hc0 a ha ha1]; linarith
    · have : c b ≤ c a := by
        simp only [c, min_eq_right (le_trans (min_le_left 1 (4 - a)) ha1),
          min_eq_right (le_trans (min_le_left 1 (4 - b)) hb.le)]
        exact max_le_max le_rfl (min_le_min le_rfl (by linarith))
      linarith
  have hqd : ∀ z : E × F, ‖z.1‖ ≤ 1 → z.2 = 0 → q z = 0 := fun z h h' => by
    refine Prod.ext (norm_eq_zero.1 ?_) (by simp [q, h'])
    rw [hnorm, h', hc0 _ (norm_nonneg _) h]
    simp [s]
  refine ⟨q, by fun_prop (disch := intros; positivity), fun z => ?_, fun z w => ⟨fun h => ?_, ?_⟩,
    fun z hz => ?_, fun z hz => ?_, ?_, ?_⟩
  · -- onto
    rcases eq_or_ne z.1 0 with h0 | h0
    · exact ⟨z, Prod.ext (by simp [q, h0]) rfl⟩
    have hpos : 0 < ‖z.1‖ := norm_pos_iff.2 h0
    obtain ⟨r, hr, hrv⟩ : ∃ r ∈ Icc 0 (max 4 ‖z.1‖),
        r - s ‖z.2‖ * c r = ‖z.1‖ := by
      refine intermediate_value_Icc (le_trans (by norm_num) (le_max_left _ _))
        (by fun_prop) ⟨?_, ?_⟩
      · simp [c, hpos.le]
      · rw [hc4 _ (le_max_left _ _), mul_zero, sub_zero]
        exact le_max_right _ _
    have hn : ‖(r / ‖z.1‖) • z.1‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr.1 hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    refine ⟨((r / ‖z.1‖) • z.1, z.2), Prod.ext ?_ rfl⟩
    simp only [q, hn]
    rw [smul_smul, show (1 - s ‖z.2‖ * k r) * (r / ‖z.1‖) = 1 from ?_, one_smul]
    rw [← mul_div_assoc, sub_mul, one_mul, mul_assoc, hkc r hr.1, hrv, div_self hpos.ne']
  · -- the fibres
    have h2 : z.2 = w.2 := (congrArg Prod.snd h :)
    have hn : ‖z.1‖ - s ‖z.2‖ * c ‖z.1‖ = ‖w.1‖ - s ‖w.2‖ * c ‖w.1‖ := by
      rw [← hnorm, ← hnorm, h]
    rw [← h2] at hn
    have key : ‖z.1‖ = ‖w.1‖ ∨ (z.2 = 0 ∧ ‖z.1‖ ≤ 1 ∧ ‖w.1‖ ≤ 1) := by
      rcases eq_or_ne z.2 0 with ht | ht
      · rw [ht, norm_zero] at hn
        simp only [s, sub_zero, max_eq_right zero_le_one, one_mul] at hn
        rcases lt_trichotomy ‖z.1‖ ‖w.1‖ with hl | hl | hl
        · refine Or.inr ⟨ht, le_trans hl.le ?_, ?_⟩ <;>
            exact le_of_not_gt fun hb => (hflat _ _ (norm_nonneg _) hl hb).ne hn
        · exact Or.inl hl
        · refine Or.inr ⟨ht, ?_, le_trans hl.le ?_⟩ <;>
            exact le_of_not_gt fun hb => (hflat _ _ (norm_nonneg _) hl hb).ne' hn
      · refine Or.inl ?_
        rcases lt_trichotomy ‖z.1‖ ‖w.1‖ with hl | hl | hl
        · exact absurd hn (hmono _ (norm_pos_iff.2 ht) _ _ hl).ne
        · exact hl
        · exact absurd hn (hmono _ (norm_pos_iff.2 ht) _ _ hl).ne'
    rcases key with key | ⟨ht, hz, hw⟩
    · have h1 : (1 - s ‖z.2‖ * k ‖z.1‖) • z.1 = (1 - s ‖z.2‖ * k ‖z.1‖) • w.1 := by
        have := congrArg Prod.fst h
        simp only [q] at this
        rwa [← key, ← h2] at this
      rcases eq_or_ne (1 - s ‖z.2‖ * k ‖z.1‖) 0 with h0 | h0
      · have hk : s ‖z.2‖ = 1 ∧ k ‖z.1‖ = 1 := by
          constructor <;> nlinarith [hs0 ‖z.2‖, hs1 _ (norm_nonneg z.2), hk0 ‖z.1‖, hk1 ‖z.1‖]
        refine Or.inr ⟨⟨le_of_not_gt fun hlt => ?_, ?_⟩, key ▸ le_of_not_gt fun hlt => ?_, ?_⟩
        · have : max 0 (min 1 (4 - ‖z.1‖)) / max ‖z.1‖ 1 = 1 := hk.2
          rw [max_eq_left hlt.le, div_eq_one_iff_eq (by linarith)] at this
          have : max 0 (min 1 (4 - ‖z.1‖)) ≤ (1 : ℝ) := max_le zero_le_one (min_le_left _ _)
          linarith
        · refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
          by_contra hlt
          have : s ‖z.2‖ < 1 := max_lt zero_lt_one (by linarith)
          linarith [hk.1]
        · have : max 0 (min 1 (4 - ‖z.1‖)) / max ‖z.1‖ 1 = 1 := hk.2
          rw [max_eq_left hlt.le, div_eq_one_iff_eq (by linarith)] at this
          have : max 0 (min 1 (4 - ‖z.1‖)) ≤ (1 : ℝ) := max_le zero_le_one (min_le_left _ _)
          linarith
        · rw [← h2]
          refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))
          by_contra hlt
          have : s ‖z.2‖ < 1 := max_lt zero_lt_one (by linarith)
          linarith [hk.1]
      · exact Or.inl (Prod.ext (smul_right_injective E h0 h1) h2)
    · exact Or.inr ⟨⟨hz, ht⟩, hw, h2 ▸ ht⟩
  · rintro (rfl | ⟨⟨hz, hz'⟩, hw, hw'⟩)
    · rfl
    · rw [hqd z hz hz', hqd w hw hw']
  · -- outside the box
    have : s ‖z.2‖ * k ‖z.1‖ = 0 := by
      rcases not_and_or.1 hz with h | h <;> simp only [not_le] at h
      · simp [k, max_eq_left (show min 1 (4 - ‖z.1‖) ≤ 0 from le_trans (min_le_right _ _)
          (by linarith))]
      · simp [s, max_eq_left (show 1 - ‖z.2‖ ≤ 0 by linarith)]
    exact Prod.ext (by simp [q, this]) rfl
  · refine ⟨(hnorm z).le.trans ?_, hz.2⟩
    nlinarith [hs0 ‖z.2‖, le_max_left (0 : ℝ) (min ‖z.1‖ (min 1 (4 - ‖z.1‖))), hz.1]
  · exact ⟨0, Or.inr ⟨by simp, rfl⟩, hqd 0 (by simp) rfl⟩
  · -- the image is the sheared body
    have himg : q '' ({z | (‖z.1‖, z.2) ∈ C} ∪ {z | ‖z.1‖ ≤ 1 ∧ z.2 = 0}) =
        insert (0 : E × F) {p | (‖p.1‖ + 1 - ‖p.2‖, p.2) ∈ C} := by
      ext p
      constructor
      · rintro ⟨z, hz | ⟨hz, hz'⟩, rfl⟩
        · obtain ⟨h1, h3, ht⟩ := hC _ hz
          refine Or.inr ?_
          simp only [mem_ofPred_eq] at hz h1 h3 ht ⊢
          rw [hnorm, hc13 _ h1 h3, show s ‖z.2‖ = 1 - ‖z.2‖ from max_eq_right (by linarith),
            mul_one, show (q z).2 = z.2 from rfl,
            show ‖z.1‖ - (1 - ‖z.2‖) + 1 - ‖z.2‖ = ‖z.1‖ by ring]
          exact hz
        · exact Or.inl (hqd z hz hz')
      · rintro (rfl | hp)
        · exact ⟨0, Or.inr ⟨by simp, rfl⟩, hqd 0 (by simp) rfl⟩
        obtain ⟨h1, h3, ht⟩ := hC _ hp
        simp only [mem_ofPred_eq] at hp h1 h3 ht
        rcases eq_or_ne p.1 0 with h0 | h0
        · have hp2 : p.2 = 0 := norm_le_zero_iff.1 (by rw [h0, norm_zero] at h1; linarith)
          exact ⟨0, Or.inr ⟨by simp, rfl⟩, (hqd 0 (by simp) rfl).trans (Prod.ext h0.symm hp2.symm)⟩
        set r := ‖p.1‖ + 1 - ‖p.2‖ with hr
        have hpos : 0 < ‖p.1‖ := norm_pos_iff.2 h0
        have hn : ‖(r / ‖p.1‖) • p.1‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith) hpos.le),
            div_mul_cancel₀ _ hpos.ne']
        refine ⟨((r / ‖p.1‖) • p.1, p.2), Or.inl ?_, Prod.ext ?_ rfl⟩
        · simpa only [mem_ofPred_eq, hn] using hp
        · simp only [q, hn]
          rw [smul_smul, show (1 - s ‖p.2‖ * k r) * (r / ‖p.1‖) = 1 from ?_, one_smul]
          rw [← mul_div_assoc, sub_mul, one_mul, mul_assoc, hkc r (by linarith),
            hc13 r (by linarith) (by linarith), show s ‖p.2‖ = 1 - ‖p.2‖ from
              max_eq_right (by linarith), show r - (1 - ‖p.2‖) * 1 = ‖p.1‖ by rw [hr]; ring,
            div_self hpos.ne']
    rw [himg, starConvex_zero_iff]
    rintro p (rfl | hp) a ha ha'
    · exact Or.inl (smul_zero a)
    refine Or.inr ?_
    have := hstar hp (sub_nonneg.2 ha') ha (sub_add_cancel 1 a)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, smul_zero, zero_add] at this
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ha]
    convert this using 3
    ring

variable {X : Type*} [TopologicalSpace X]

/-- A collapse of a single point: the identity. -/
theorem isCollapse_id_singleton (x : X) : IsCollapse {x} (id : X → X) :=
  ⟨.id, fun _ _ => ⟨Or.inl, fun h => h.elim id fun h => h.1.trans h.2.symm⟩⟩

variable [CompactSpace X] [T2Space X] [ProperSpace E] [ProperSpace F]

/-- In a compact Hausdorff space with a chart that covers the box of radii `4` and `1`, what lies
over the body of a closed star-convex cross-section with its spanning disc is recursively
starlike-equivalent. -/
theorem isRecursivelyStarlikeEquivalent_body_disc {C : Set (ℝ × F)} (hCc : IsClosed C)
    (hC : ∀ p ∈ C, 1 ≤ p.1 ∧ p.1 ≤ 3 ∧ ‖p.2‖ ≤ 1) (hstar : StarConvex ℝ ((1 : ℝ), (0 : F)) C)
    (e : OpenPartialHomeomorph X (E × F))
    (hbox : closedBall (0 : E) 4 ×ˢ closedBall (0 : F) 1 ⊆ e.target) :
    IsRecursivelyStarlikeEquivalent (E × F)
      (e.symm '' ({z | (‖z.1‖, z.2) ∈ C} ∪ {z | ‖z.1‖ ≤ 1 ∧ z.2 = 0})) := by
  classical
  set T : Set (E × F) := {z | (‖z.1‖, z.2) ∈ C}
  set D : Set (E × F) := {z | ‖z.1‖ ≤ 1 ∧ z.2 = 0}
  set B : Set (E × F) := closedBall (0 : E) 4 ×ˢ closedBall (0 : F) 1
  have hB : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hDB : D ⊆ B := fun z hz => by
    refine ⟨mem_closedBall_zero_iff.2 (hz.1.trans (by norm_num)), ?_⟩
    simp [hz.2]
  have hTB : T ⊆ B := fun z hz => by
    obtain ⟨-, h3, h1⟩ := hC _ hz
    exact ⟨mem_closedBall_zero_iff.2 (h3.trans (by norm_num)), mem_closedBall_zero_iff.2 h1⟩
  have hDcl : IsClosed D :=
    (isClosed_le (show Continuous fun z : E × F => ‖z.1‖ by fun_prop) continuous_const).inter
      (isClosed_eq continuous_snd continuous_const)
  have hTcl : IsClosed T :=
    hCc.preimage (show Continuous fun z : E × F => (‖z.1‖, z.2) by fun_prop)
  have hD : IsCompact D := hB.of_isClosed_subset hDcl hDB
  have hTD : IsCompact (T ∪ D) := hB.of_isClosed_subset (hTcl.union hDcl) (union_subset hTB hDB)
  obtain ⟨q, hq, hqs, hfib, hout, hmap, h0, hstar⟩ := exists_discCollapse (E := E) hC hstar
  have hmemB : ∀ z : E × F, z ∈ B ↔ ‖z.1‖ ≤ 4 ∧ ‖z.2‖ ≤ 1 := fun z => by simp [B]
  have hqt : ∀ z ∈ e.target, q z ∈ e.target := fun z hz => by
    by_cases hzB : z ∈ B
    · exact hbox ((hmemB _).2 (hmap z ((hmemB z).1 hzB)))
    · rwa [hout z fun h => hzB ((hmemB z).2 h)]
  set g : X → X := fun x => if x ∈ e.source then e.symm (q (e x)) else x
  have hg1 : ∀ x ∈ e.source, g x = e.symm (q (e x)) := fun x hx => if_pos hx
  have hg2 : ∀ x, x ∉ e.symm '' B → g x = x := fun x hx => by
    by_cases hxs : x ∈ e.source
    · rw [hg1 x hxs, hout _ fun h => hx ⟨e x, (hmemB _).2 h, e.left_inv hxs⟩, e.left_inv hxs]
    · exact if_neg hxs
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hxs : x ∈ e.source
    · refine ContinuousAt.congr ?_ (Filter.eventuallyEq_of_mem
        (e.open_source.mem_nhds hxs) fun y hy => (hg1 y hy).symm)
      exact ((e.symm.continuousAt (hqt _ (e.map_source hxs))).comp
        hq.continuousAt).comp (e.continuousAt hxs)
    · have hcl : IsClosed (e.symm '' B) :=
        (hB.image_of_continuousOn (e.continuousOn_symm.mono hbox)).isClosed
      have hx : x ∉ e.symm '' B := fun ⟨z, hz, h⟩ => hxs (h ▸ e.map_target (hbox hz))
      exact continuousAt_id.congr (Filter.eventuallyEq_of_mem
        (hcl.isOpen_compl.mem_nhds hx) fun y hy => (hg2 y hy).symm)
  have hgs : ∀ x, g x ∈ e.source ↔ x ∈ e.source := fun x => by
    by_cases hx : x ∈ e.source
    · simp [hx, hg1 x hx, e.map_target (hqt _ (e.map_source hx))]
    · simp [g, hx]
  have hgsurj : Function.Surjective g := fun y => by
    by_cases hy : y ∈ e.source
    · obtain ⟨z, hz⟩ := hqs (e y)
      have hzt : z ∈ e.target := by
        by_contra h
        rw [hout z fun h' => h (hbox ((hmemB z).2 h'))] at hz
        exact h (hz ▸ e.map_source hy)
      exact ⟨e.symm z, by rw [hg1 _ (e.map_target hzt), e.right_inv hzt, hz, e.left_inv hy]⟩
    · exact ⟨y, if_neg hy⟩
  have hgq : IsCollapse (e.symm '' D) g := by
    refine ⟨IsQuotientMap.of_surjective_continuous hgsurj hgc, fun x x' => ⟨fun h => ?_, ?_⟩⟩
    · by_cases hx : x ∈ e.source
      · have hx' : x' ∈ e.source := (hgs x').1 (h ▸ (hgs x).2 hx)
        rw [hg1 x hx, hg1 x' hx'] at h
        rcases (hfib _ _).1 (e.symm.injOn (hqt _ (e.map_source hx)) (hqt _ (e.map_source hx')) h)
          with h | ⟨h1, h2⟩
        · exact Or.inl (e.injOn hx hx' h)
        · exact Or.inr ⟨⟨e x, h1, e.left_inv hx⟩, ⟨e x', h2, e.left_inv hx'⟩⟩
      · refine Or.inl ?_
        have hx' : x' ∉ e.source := fun h' => hx ((hgs x).1 (h ▸ (hgs x').2 h'))
        rwa [show g x = x from if_neg hx, show g x' = x' from if_neg hx'] at h
    · rintro (rfl | ⟨⟨z, hz, rfl⟩, ⟨w, hw, rfl⟩⟩)
      · rfl
      rw [hg1 _ (e.map_target (hbox (hDB hz))), hg1 _ (e.map_target (hbox (hDB hw))),
        e.right_inv (hbox (hDB hz)), e.right_inv (hbox (hDB hw)),
        (hfib z w).2 (Or.inr ⟨hz, hw⟩)]
  have hsrc : ∀ {S : Set (E × F)}, S ⊆ B → e.symm '' S ⊆ e.source := fun hS =>
    image_subset_iff.2 fun z hz => e.map_target (hbox (hS hz))
  have hback : ∀ {S : Set (E × F)}, S ⊆ B → e '' (e.symm '' S) = S := fun hS => by
    rw [← image_comp]
    exact (image_congr fun z hz => e.right_inv (hbox (hS hz))).trans (image_id _)
  refine ⟨2, fun i => match i with
    | 0 => {e.symm 0}
    | 1 => e.symm '' D
    | _ => e.symm '' (T ∪ D), ⟨_, rfl⟩, rfl, fun i hi => ?_, fun i hi => ?_⟩
  · match i with
    | 0 => exact isClosed_singleton
    | 1 => exact (hD.image_of_continuousOn (e.continuousOn_symm.mono (hDB.trans hbox))).isClosed
    | 2 => exact (hTD.image_of_continuousOn
        (e.continuousOn_symm.mono ((union_subset hTB hDB).trans hbox))).isClosed
  match i with
  | 0 =>
    have h0D : (0 : E × F) ∈ D := ⟨by simp, rfl⟩
    refine ⟨singleton_subset_iff.2 (mem_image_of_mem _ h0D), X, inferInstance, id,
      isCollapse_id_singleton _, e, by rw [image_id]; exact hsrc hDB, ?_⟩
    show IsStarlike (e '' (id '' (e.symm '' D)))
    rw [image_id, hback hDB]
    exact ⟨hD, 0, h0D, starConvex_zero_iff.2 fun z hz a ha ha' => ⟨by
      rw [Prod.smul_fst, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
      exact le_trans (mul_le_of_le_one_left (norm_nonneg _) ha') hz.1, by simp [hz.2]⟩⟩
  | 1 =>
    refine ⟨image_mono subset_union_right, X, inferInstance, g, hgq, e, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact (hgs x).2 (hsrc (union_subset hTB hDB) hx)
    · have himg : e '' (g '' (e.symm '' (T ∪ D))) = q '' (T ∪ D) := by
        rw [← image_comp, ← image_comp]
        refine image_congr fun z hz => ?_
        have hzt := hbox (union_subset hTB hDB hz)
        simp only [Function.comp_apply]
        rw [hg1 _ (e.map_target hzt), e.right_inv hzt, e.right_inv (hqt z hzt)]
      show IsStarlike (e '' (g '' (e.symm '' (T ∪ D))))
      rw [himg]
      exact ⟨hTD.image hq, 0, h0, hstar⟩

omit [CompactSpace X] [T2Space X] [ProperSpace E] [ProperSpace F] in
/-- A linear homeomorphism of models carries recursively starlike-equivalent sets in the one to
such sets in the other. -/
theorem isRecursivelyStarlikeEquivalent_congr_model (L : E ≃L[ℝ] F) {K : Set X}
    (hK : IsRecursivelyStarlikeEquivalent E K) : IsRecursivelyStarlikeEquivalent F K := by
  obtain ⟨k, G, h0, hk, hcl, hstep⟩ := hK
  refine ⟨k, G, h0, hk, hcl, fun i hi => ?_⟩
  obtain ⟨hsub, Y, hY, q, hq, e, he, hcpt, c, hc, hstar⟩ := hstep i hi
  refine ⟨hsub, Y, hY, q, hq, e.transHomeomorph L.toHomeomorph, by simpa using he, ?_⟩
  have : (e.transHomeomorph L.toHomeomorph : Y → F) '' (q '' G (i + 1)) =
      L '' (e '' (q '' G (i + 1))) := by
    simp only [← image_comp]
    rfl
  rw [this]
  exact ⟨hcpt.image L.continuous, L c, mem_image_of_mem _ hc,
    hstar.linear_image L.toLinearEquiv.toLinearMap⟩

end TopologicalFour
