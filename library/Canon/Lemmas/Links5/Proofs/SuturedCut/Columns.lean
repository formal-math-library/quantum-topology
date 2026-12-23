/-
The rounded cut of a sutured piece and the cut with corners.
-/
import Canon.KnotFloer.Proofs.Fibred.CutLevelFlows
import Canon.KnotFloer.Proofs.Fibred.SlabFlows
import Canon.Lemmas.Links5.Proofs.SuturedCut.Picture

/-!
# Rounding the corners of a cut

In a collar of the edge that is adapted to the sheet and to the sutures, the rounded cut and the cut
with corners meet every column in an end of it.  So a map that moves points within their columns
carries one onto the other.

## Main definitions

* `Links5.SuturedCut.Crossing`: the times where a cut begins in the columns of a collar.
* `Links5.SuturedCut.Crossing.IsSlide`: a map that moves one cut onto another one within columns.

## Main results

* `Links5.SuturedCut.exists_columnMap`
-/

open scoped Manifold ContDiff
open Set Function Filter Topology Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

/-- **The time of crossing.**  If functions of a time `t ∈ [0, T]` stay above the level `ε` once
they have reached it, the time when they do depends continuously on the function; it is `T` if they
do not. -/
theorem exists_crossing {X : Type*} [TopologicalSpace X] {G : X → ℝ → ℝ} {T ε : ℝ} (hT : 0 ≤ T)
    (hG : ∀ t ∈ Icc 0 T, Continuous fun x => G x t)
    (hcross : ∀ x, ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, t < t' → ε ≤ G x t → ε < G x t') :
    ∃ τ : X → ℝ, Continuous τ ∧ (∀ x, τ x ∈ Icc 0 T) ∧
      ∀ x, ∀ t ∈ Icc 0 T, (t < τ x → G x t < ε) ∧ (τ x < t → ε < G x t) := by
  set S : X → Set ℝ := fun x => insert T {t ∈ Icc 0 T | ε ≤ G x t} with hS
  have hb : ∀ x, S x ⊆ Icc 0 T := fun x => insert_subset ⟨hT, le_rfl⟩ fun t ht => ht.1
  have hbd : ∀ x, BddBelow (S x) := fun x => bddBelow_Icc.mono (hb x)
  have hmem : ∀ x, sInf (S x) ∈ Icc 0 T := fun x =>
    ⟨le_csInf ⟨T, mem_insert _ _⟩ fun t ht => (hb x ht).1, csInf_le (hbd x) (mem_insert _ _)⟩
  have hlt : ∀ x, ∀ t ∈ Icc 0 T, t < sInf (S x) → G x t < ε := fun x t ht h => by
    by_contra hc
    exact (csInf_le (hbd x) (mem_insert_of_mem _ ⟨ht, not_lt.1 hc⟩)).not_gt h
  have hgt : ∀ x, ∀ t ∈ Icc 0 T, sInf (S x) < t → ε < G x t := fun x t ht h => by
    obtain ⟨s, hs, hst⟩ := exists_lt_of_csInf_lt ⟨T, mem_insert _ _⟩ h
    rcases hs with rfl | hs
    · exact absurd ht.2 hst.not_ge
    · exact hcross x s hs.1 t ht hst hs.2
  refine ⟨fun x => sInf (S x), continuous_iff_continuousAt.2 fun x => tendsto_order.2
    ⟨fun c hc => ?_, fun c hc => ?_⟩, hmem, fun x t ht => ⟨hlt x t ht, hgt x t ht⟩⟩
  · rcases lt_or_ge c 0 with h0 | h0
    · exact .of_forall fun z => h0.trans_le (hmem z).1
    obtain ⟨t, hct, htx⟩ := exists_between hc
    have ht : t ∈ Icc 0 T := ⟨h0.trans hct.le, htx.le.trans (hmem x).2⟩
    filter_upwards [(hG t ht).continuousAt.eventually_lt continuousAt_const (hlt x t ht htx)]
      with z hz
    exact hct.trans_le (not_lt.1 fun h => (hgt z t ht h).not_gt hz)
  · rcases lt_or_ge T c with h0 | h0
    · exact .of_forall fun z => (hmem z).2.trans_lt h0
    obtain ⟨t, hxt, htc⟩ := exists_between hc
    have ht : t ∈ Icc 0 T := ⟨(hmem x).1.trans hxt.le, htc.le.trans h0⟩
    filter_upwards [continuousAt_const.eventually_lt (hG t ht).continuousAt (hgt x t ht hxt)]
      with z hz
    exact (not_lt.1 fun h => (hlt z t ht h).not_gt hz).trans_lt htc

/-- The map of times that carries `[a, 2 * T]` linearly onto `[b, 2 * T]` and rests after. -/
def slide (T a b t : ℝ) : ℝ :=
  b + (min (max t a) (2 * T) - a) * ((2 * T - b) / (2 * T - a)) + (max t (2 * T) - 2 * T)

section Slide

variable {T a b t : ℝ}

/-- After `2 * T` nothing moves. -/
theorem slide_of_ge (ha : a < 2 * T) (ht : 2 * T ≤ t) : slide T a b t = t := by
  rw [slide, max_eq_left (ha.le.trans ht), min_eq_right ht, max_eq_left ht,
    mul_div_cancel₀ _ (sub_pos.2 ha).ne']
  ring

theorem slide_of_le (ht : a ≤ t) (ht' : t ≤ 2 * T) :
    slide T a b t = b + (t - a) * ((2 * T - b) / (2 * T - a)) := by
  rw [slide, max_eq_left ht, min_eq_left ht', max_eq_right ht', sub_self, add_zero]

theorem slide_left (ha : a < 2 * T) : slide T a b a = b := by
  rw [slide_of_le le_rfl ha.le, sub_self, zero_mul, add_zero]

/-- The times that the map takes. -/
theorem slide_mem (ha : a < 2 * T) (hb : b < 2 * T) : slide T a b t ∈ Icc b (max t (2 * T)) := by
  have hr : 0 ≤ (2 * T - b) / (2 * T - a) := div_nonneg (sub_pos.2 hb).le (sub_pos.2 ha).le
  have h0 : 0 ≤ min (max t a) (2 * T) - a := sub_nonneg.2 (le_min (le_max_right _ _) ha.le)
  have h1 := mul_le_mul_of_nonneg_right (sub_le_sub_right (min_le_right (max t a) (2 * T)) a) hr
  rw [mul_div_cancel₀ _ (sub_pos.2 ha).ne'] at h1
  have h2 := mul_nonneg h0 hr
  have h3 := le_max_right t (2 * T)
  constructor <;> rw [slide] <;> linarith

/-- Exchanging the two times gives the inverse. -/
theorem slide_slide (ha : a < 2 * T) (hb : b < 2 * T) (ht : a ≤ t) :
    slide T b a (slide T a b t) = t := by
  rcases le_total t (2 * T) with h | h
  · have hs := slide_mem (t := t) ha hb
    rw [max_eq_right h] at hs
    rw [slide_of_le hs.1 hs.2, slide_of_le ht h, add_sub_cancel_left, mul_assoc,
      div_mul_div_cancel₀ (sub_pos.2 ha).ne', div_self (sub_pos.2 hb).ne', mul_one]
    ring
  · rw [slide_of_ge ha h, slide_of_ge hb h]

theorem slide_self (ha : a < 2 * T) (ht : a ≤ t) : slide T a a t = t := by
  rcases le_total t (2 * T) with h | h
  · rw [slide_of_le ht h, div_self (sub_pos.2 ha).ne']
    ring
  · exact slide_of_ge ha h

end Slide

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- The function whose level sets bound a cut: the gauge times a function of the height. -/
def level (P : Piece N) (φ : N → ℂ) (μ : ℝ → ℝ) (z : N) : ℝ :=
  Piece.cutGauge φ z * μ (P.height z)

/-- A function of the height whose cut meets each column of a collar in an end of it, with the time
where this end begins, or `T` if that is later. -/
structure Crossing (C : CutCollar P φ) (T ε : ℝ) (μ : ℝ → ℝ) where
  /-- The time where the cut begins, or `T` if that is later. -/
  time : P.edge → ℝ
  continuous_time : Continuous time
  time_mem : ∀ x, time x ∈ Icc 0 T
  mem_Ioc : T ∈ Ioc 0 (1 / 4)
  continuous_level : Continuous (level P φ μ)
  apply_of_le : ∀ t, C.depth * T ≤ t → μ t = t
  lt_of_lt : ∀ x (t t' : Ioo (-1 : ℝ) 1), 0 ≤ t.1 → t < t' → ε ≤ level P φ μ (C.collar (x, t)) →
    ε < level P φ μ (C.collar (x, t'))
  lt_of_lt_time : ∀ x (t : Ioo (-1 : ℝ) 1), 0 ≤ t.1 → t.1 < time x →
    level P φ μ (C.collar (x, t)) < ε
  lt_of_time_lt : ∀ x (t : Ioo (-1 : ℝ) 1), time x < t.1 → t.1 ≤ T →
    ε < level P φ μ (C.collar (x, t))

namespace Crossing

variable {C : CutCollar P φ} {T ε : ℝ} {μ ν : ℝ → ℝ}

/-- The times exist if the level is crossed at most once. -/
theorem nonempty (hT : T ∈ Ioc 0 (1 / 4)) (hμ : Continuous (level P φ μ))
    (hμT : ∀ t, C.depth * T ≤ t → μ t = t)
    (hcross : ∀ x (t t' : Ioo (-1 : ℝ) 1), 0 ≤ t.1 → t < t' →
      ε ≤ level P φ μ (C.collar (x, t)) → ε < level P φ μ (C.collar (x, t'))) :
    Nonempty (Crossing C T ε μ) := by
  have hI : ∀ t ∈ Icc 0 T, t ∈ Ioo (-1 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2, hT.2]⟩
  obtain ⟨τ, hτ, hτm, h⟩ := exists_crossing (X := P.edge) (ε := ε) (G := fun x t =>
    if h : t ∈ Ioo (-1 : ℝ) 1 then level P φ μ (C.collar (x, ⟨t, h⟩)) else 0) hT.1.le
    (fun t ht => by
      simp only [dif_pos (hI t ht)]
      exact hμ.comp (C.isOpenEmbedding_collar.continuous.comp (by fun_prop)))
    (fun x t ht t' ht' htt' => by
      simp only [dif_pos (hI t ht), dif_pos (hI t' ht')]
      exact hcross x _ _ ht.1 htt')
  refine ⟨⟨τ, hτ, hτm, hT, hμ, hμT, hcross, fun x t ht htx => ?_, fun x t htx ht => ?_⟩⟩
  · have := (h x t ⟨ht, htx.le.trans (hτm x).2⟩).1 htx
    rwa [dif_pos t.2] at this
  · have := (h x t ⟨(hτm x).1.trans htx.le, ht⟩).2 htx
    rwa [dif_pos t.2] at this

variable (K : Crossing C T ε μ) (L : Crossing C T ε ν) {x : P.edge} {t : Ioo (-1 : ℝ) 1}

section Column

include K

theorem time_lt : K.time x < 2 * T := by
  linarith [(K.time_mem x).2, K.mem_Ioc.1]

theorem time_le (ht : 0 ≤ t.1) (h : ε ≤ level P φ μ (C.collar (x, t))) : K.time x ≤ t :=
  not_lt.1 fun hc => (K.lt_of_lt_time x t ht hc).not_ge h

theorem lt_height {z : N} (hz : C.depth ≤ P.height z) : 2 * (C.depth * T) < P.height z := by
  nlinarith [C.depth_pos, K.mem_Ioc.2]

theorem continuous_column : Continuous fun t => level P φ μ (C.collar (x, t)) :=
  K.continuous_level.comp (C.isOpenEmbedding_collar.continuous.comp (by fun_prop))

section Reached

variable {b : Ioo (-1 : ℝ) 1} (hb : b.1 = T) (hx : ε ≤ level P φ μ (C.collar (x, b)))
include hb hx

/-- If the cut begins before `T`, it contains what comes later. -/
theorem le_level (ht : K.time x ≤ t) : ε ≤ level P φ μ (C.collar (x, t)) := by
  rcases lt_trichotomy b t with h | rfl | h
  · exact (K.lt_of_lt x b t (hb ▸ K.mem_Ioc.1.le) h hx).le
  · exact hx
  · by_contra hc
    obtain ⟨s, ⟨hs, hsb⟩, hts⟩ := ((((K.continuous_column (x := x)).continuousAt.eventually_lt
      continuousAt_const (not_le.1 hc)).and (gt_mem_nhds h)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi t)) |>.and self_mem_nhdsWithin).exists
    exact (K.lt_of_time_lt x s (ht.trans_lt hts) (hb ▸ hsb.le)).not_gt hs

/-- If the cut begins before `T`, its edge is where it begins. -/
theorem eq_time_iff (ht : 0 ≤ t.1) (h : ε ≤ level P φ μ (C.collar (x, t))) :
    t.1 = 0 ∨ level P φ μ (C.collar (x, t)) = ε ↔ t.1 = K.time x := by
  refine ⟨fun h2 => (K.time_le ht h).antisymm' (not_lt.1 fun hc => ?_),
    fun h2 => or_iff_not_imp_left.2 fun h3 => (not_lt.1 fun hc => ?_).antisymm h⟩
  · rcases h2 with h2 | h2
    · exact hc.not_ge (h2 ▸ (K.time_mem x).1)
    rcases le_or_gt t b with h4 | h4
    · exact (K.lt_of_time_lt x t hc (hb ▸ h4)).ne' h2
    · exact (K.lt_of_lt x b t (hb ▸ K.mem_Ioc.1.le) h4 hx).ne' h2
  · have h5 : (⟨0, by norm_num⟩ : Ioo (-1 : ℝ) 1) < t := ht.lt_of_ne' h3
    obtain ⟨s, ⟨hs, hsb⟩, hts⟩ := ((((continuousAt_const.eventually_lt
      (K.continuous_column (x := x)).continuousAt hc)).and (lt_mem_nhds h5)).filter_mono
        (nhdsWithin_le_nhds (s := Iio t)) |>.and self_mem_nhdsWithin).exists
    exact (K.lt_of_lt_time x s (le_of_lt hsb) (h2 ▸ hts)).not_gt hs

end Reached

include L

theorem level_eq (ht : T ≤ t) :
    level P φ μ (C.collar (x, t)) = level P φ ν (C.collar (x, t)) := by
  have h : C.depth * T ≤ P.height (C.collar (x, t)) := by
    rw [C.height_collar]
    exact mul_le_mul_of_nonneg_left ht C.depth_pos.le
  rw [level, level, K.apply_of_le _ h, L.apply_of_le _ h]

/-- Sliding a column from one time to the other carries cut to cut and edge to edge. -/
theorem le_level_slide (ht : 0 ≤ t.1) (h : ε ≤ level P φ μ (C.collar (x, t)))
    {t' : Ioo (-1 : ℝ) 1} (ht' : t'.1 = slide T (K.time x) (L.time x) t) :
    ε ≤ level P φ ν (C.collar (x, t')) ∧
      (t.1 = 0 ∨ level P φ μ (C.collar (x, t)) = ε →
        t'.1 = 0 ∨ level P φ ν (C.collar (x, t')) = ε) := by
  set b : Ioo (-1 : ℝ) 1 := ⟨T, by linarith [K.mem_Ioc.1], by linarith [K.mem_Ioc.2]⟩
  have hb := K.level_eq L (x := x) (t := b) le_rfl
  rcases le_or_gt ε (level P φ μ (C.collar (x, b))) with hx | hx
  · have h1 : L.time x ≤ t' := ht' ▸ (slide_mem K.time_lt L.time_lt).1
    have h2 := L.le_level rfl (hb ▸ hx) h1
    refine ⟨h2, fun h3 => (L.eq_time_iff rfl (hb ▸ hx) ((L.time_mem x).1.trans h1) h2).2 ?_⟩
    rw [ht', (K.eq_time_iff rfl hx ht h).1 h3, slide_left K.time_lt]
  · have h1 : b < t := by
      refine lt_of_le_of_ne (not_lt.1 fun hc => ?_) fun hc => ?_
      · exact (K.lt_of_lt x t b ht hc h).not_gt hx
      · exact (hc ▸ hx).not_ge h
    have h2 : K.time x = T := (K.time_mem x).2.antisymm
      (not_lt.1 fun hc => (K.lt_of_time_lt x b hc le_rfl).not_gt hx)
    have h3 : L.time x = T := (L.time_mem x).2.antisymm
      (not_lt.1 fun hc => (L.lt_of_time_lt x b hc le_rfl).not_gt (hb ▸ hx))
    have h4 : t' = t := Subtype.ext <| by
      rw [ht', h2, h3, slide_self (by linarith [K.mem_Ioc.1]) (le_of_lt h1)]
    rw [h4, ← K.level_eq L (le_of_lt h1)]
    exact ⟨h, id⟩

end Column

/-- A map that slides the columns of a collar from the times of one cut to those of another one. -/
structure IsSlide (K : Crossing C T ε μ) (L : Crossing C T ε ν) (F : N → N) : Prop where
  continuousOn : ContinuousOn F {x | 0 ≤ P.height x}
  apply_of_le : ∀ x, 2 * (C.depth * T) ≤ P.height x → F x = x
  apply_collar : ∀ x (t : Ioo (-1 : ℝ) 1), ∃ t' : Ioo (-1 : ℝ) 1,
    t'.1 = slide T (K.time x) (L.time x) t ∧ F (C.collar (x, t)) = C.collar (x, t')

/-- The slide exists. -/
theorem exists_isSlide : ∃ F, K.IsSlide L F := by
  have hmem : ∀ q : P.edge × Ioo (-1 : ℝ) 1,
      slide T (K.time q.1) (L.time q.1) q.2 ∈ Ioo (-1 : ℝ) 1 := fun q => by
    have h := slide_mem (t := q.2) (K.time_lt (x := q.1)) (L.time_lt (x := q.1))
    exact ⟨by linarith [h.1, (L.time_mem q.1).1],
      h.2.trans_lt (max_lt q.2.2.2 (by linarith [K.mem_Ioc.2]))⟩
  set Φ : P.edge × Ioo (-1 : ℝ) 1 → P.edge × Ioo (-1 : ℝ) 1 := fun q => (q.1, ⟨_, hmem q⟩)
  have hΦ : Continuous Φ := by
    refine continuous_fst.prodMk (Continuous.subtype_mk ?_ _)
    have h : ∀ q : P.edge × Ioo (-1 : ℝ) 1, 2 * T - K.time q.1 ≠ 0 := fun q =>
      (sub_pos.2 K.time_lt).ne'
    have hK := K.continuous_time
    have hL := L.continuous_time
    unfold slide
    fun_prop (disch := assumption)
  have hF : ∀ q, extend C.collar (C.collar ∘ Φ) id (C.collar q) = C.collar (Φ q) := fun q =>
    C.isOpenEmbedding_collar.injective.extend_apply _ _ _
  have hrest : ∀ x, 2 * (C.depth * T) ≤ P.height x → extend C.collar (C.collar ∘ Φ) id x = x := by
    intro x hx
    by_cases h : x ∈ range C.collar
    · obtain ⟨q, rfl⟩ := h
      rw [C.height_collar, mul_left_comm, mul_le_mul_iff_right₀ C.depth_pos] at hx
      rw [hF]
      exact congrArg C.collar (Prod.ext rfl (Subtype.ext (slide_of_ge K.time_lt hx)))
    · rw [extend_apply' _ _ _ (by simpa using h), id]
  refine ⟨_, fun z hz => ContinuousAt.continuousWithinAt ?_, hrest, fun x t => ⟨_, rfl, hF (x, t)⟩⟩
  rcases lt_or_ge (P.height z) C.depth with h | h
  · obtain ⟨q, rfl⟩ := C.mem_range_collar z hz h
    rw [← C.isOpenEmbedding_collar.continuousAt_iff]
    refine ContinuousAt.congr (f := C.collar ∘ Φ) ?_ (.of_forall fun q => (hF q).symm)
    exact (C.isOpenEmbedding_collar.continuous.comp hΦ).continuousAt
  · refine continuousAt_id.congr ?_
    filter_upwards [P.continuous_height.continuousAt.eventually (lt_mem_nhds (K.lt_height h))]
      with x hx
    exact (hrest x hx.le).symm

namespace IsSlide

variable {K : Crossing C T ε μ} {L : Crossing C T ε ν} {F F' : N → N} {z : N}

/-- A point that a slide moves, and its image, lie in one column. -/
theorem eq_or (h : K.IsSlide L F) (hz : 0 ≤ P.height z) :
    (∃ x, ∃ t t' : Ioo (-1 : ℝ) 1, 0 ≤ t.1 ∧ 0 ≤ t'.1 ∧
      t'.1 = slide T (K.time x) (L.time x) t ∧ z = C.collar (x, t) ∧ F z = C.collar (x, t')) ∨
    C.depth ≤ P.height z ∧ F z = z := by
  rcases lt_or_ge (P.height z) C.depth with hd | hd
  · obtain ⟨⟨x, t⟩, rfl⟩ := C.mem_range_collar z hz hd
    obtain ⟨t', ht', hF⟩ := h.apply_collar x t
    rw [C.height_collar] at hz
    refine .inl ⟨x, t, t', nonneg_of_mul_nonneg_right hz C.depth_pos, ?_, ht', rfl, hF⟩
    exact ht' ▸ (L.time_mem x).1.trans (slide_mem K.time_lt L.time_lt).1
  · exact .inr ⟨hd, h.apply_of_le z (K.lt_height hd).le⟩

/-- A slide carries cut to cut and edge to edge. -/
theorem apply_mem (h : K.IsSlide L F) (hz : z ∈ cornerCut P.height (Piece.cutGauge φ) μ ε) :
    F z ∈ cornerCut P.height (Piece.cutGauge φ) ν ε ∧
      (z ∈ cornerEdge P.height (Piece.cutGauge φ) μ ε →
        F z ∈ cornerEdge P.height (Piece.cutGauge φ) ν ε) := by
  rcases h.eq_or hz.1 with ⟨x, t, t', ht, ht0, ht', rfl, hF⟩ | ⟨hd, hF⟩
  · have h1 := K.le_level_slide L ht hz.2 ht'
    have h2 : 0 ≤ P.height (C.collar (x, t')) := by
      rw [C.height_collar]
      exact mul_nonneg C.depth_pos.le ht0
    rw [hF]
    refine ⟨⟨h2, h1.1⟩, fun h3 => ⟨⟨h2, h1.1⟩, (h1.2 (h3.2.imp_left fun h4 => ?_)).imp_left
      fun h4 => by rw [C.height_collar, h4, mul_zero]⟩⟩
    rw [C.height_collar] at h4
    exact (mul_eq_zero.1 h4).resolve_left C.depth_pos.ne'
  · have h1 : C.depth * T ≤ P.height z := by
      linarith [K.lt_height hd, mul_pos C.depth_pos K.mem_Ioc.1]
    have h2 : μ (P.height z) = ν (P.height z) := by rw [K.apply_of_le _ h1, L.apply_of_le _ h1]
    have h3 : z ∈ cornerCut P.height (Piece.cutGauge φ) ν ε := ⟨hz.1, h2 ▸ hz.2⟩
    rw [hF]
    exact ⟨h3, fun h4 => ⟨h3, h2 ▸ h4.2⟩⟩

/-- The slide back is the inverse. -/
theorem leftInvOn (h : K.IsSlide L F) (h' : L.IsSlide K F') :
    LeftInvOn F' F (cornerCut P.height (Piece.cutGauge φ) μ ε) := by
  intro z hz
  rcases h.eq_or hz.1 with ⟨x, t, t', ht, -, ht', rfl, hF⟩ | ⟨hd, hF⟩
  · obtain ⟨s, hs, hF'⟩ := h'.apply_collar x t'
    rw [hF, hF']
    refine congrArg C.collar (Prod.ext rfl (Subtype.ext ?_))
    rw [hs, ht', slide_slide K.time_lt L.time_lt (K.time_le ht hz.2)]
  · rw [hF, h'.apply_of_le z (K.lt_height hd).le]

end IsSlide

end Crossing

section Existence

variable (C : CutCollar P φ) {ε : ℝ} {μ : ℝ → ℝ} {x : P.edge} {t t' : Ioo (-1 : ℝ) 1}

/-- In the window the gauge does not change along a column, so the cut is crossed once. -/
theorem lt_level_of_mem (hμ : StrictMono μ) (hε : 0 < ε) (hx : x ∈ range C.window) (ht : 0 ≤ t.1)
    (htt' : t < t') (h : ε ≤ level P φ μ (C.collar (x, t))) :
    ε < level P φ μ (C.collar (x, t')) := by
  obtain ⟨⟨l, s⟩, rfl⟩ := hx
  rw [level, C.height_collar, Piece.cutGauge, C.apply_collar l s t ht] at h
  rw [level, C.height_collar, Piece.cutGauge, C.apply_collar l s t' (ht.trans (le_of_lt htt'))]
  refine h.trans_lt (mul_lt_mul_of_pos_left (hμ (mul_lt_mul_of_pos_left htt' C.depth_pos)) ?_)
  refine (Complex.normSq_nonneg _).lt_of_ne' fun h0 => ?_
  rw [h0, zero_mul] at h
  exact h.not_gt hε

/-- Outside the window the gauge is bounded below, so the cut contains what is high enough. -/
theorem lt_level_of_notMem {a : ℝ} (ha : 0 ≤ a) (hε : ε < C.width ^ 2 / 2 * a)
    (hx : x ∉ range C.window) (ht : 0 ≤ t.1) (h : a < μ (C.depth * t)) :
    ε < level P φ μ (C.collar (x, t)) := by
  have h1 := C.gauge_collar x t hx ht
  rw [level, C.height_collar]
  exact hε.trans (mul_lt_mul' h1 h ha (by linarith [pow_pos C.width_pos 2]))

/-- For a function of the height that is positive at zero, and for the height itself, thin cuts are
crossed once. -/
theorem exists_nonempty_crossing (hφ : Continuous φ) {c : ℝ}
    (hc : ∀ x t t', |Piece.cutGauge φ (C.collar (x, t)) - Piece.cutGauge φ (C.collar (x, t'))| ≤
      c * |(t : ℝ) - t'|) :
    ∃ T > 0, ∀ m : ℝ → ℝ, Continuous m → StrictMono m → 0 < m 0 →
      (∀ t, C.depth * T ≤ t → m t = t) → ∀ ε ∈ Ioo 0 (C.width ^ 2 / 2 * m 0),
        Nonempty (Crossing C T ε id) ∧ Nonempty (Crossing C T ε m) := by
  have hg : Continuous (Piece.cutGauge φ) :=
    Complex.continuous_normSq.comp (hφ.sub continuous_const)
  have hw := C.width_pos
  have hd := C.depth_pos
  obtain ⟨T, hT, hTc⟩ : ∃ T ∈ Ioc (0 : ℝ) (1 / 4), c * T < C.width ^ 2 / 2 := by
    refine ⟨min (1 / 4) (C.width ^ 2 / (4 * (|c| + 1))), ⟨by positivity, min_le_left _ _⟩, ?_⟩
    refine (mul_le_mul_of_nonneg_right ((le_abs_self c).trans (lt_add_one _).le)
      (by positivity)).trans_lt ((mul_le_mul_of_nonneg_left (min_le_right _ _)
        (by positivity)).trans_lt ?_)
    rw [show (|c| + 1) * (C.width ^ 2 / (4 * (|c| + 1))) = C.width ^ 2 / 4 by field_simp]
    linarith [pow_pos hw 2]
  refine ⟨T, hT.1, fun m hm hmono hm0 hmT ε hε => ⟨?_, ?_⟩⟩
  · refine Crossing.nonempty hT (hg.mul P.continuous_height) (fun _ _ => rfl)
      fun x t t' ht htt' h => ?_
    by_cases hx : x ∈ range C.window
    · exact lt_level_of_mem C strictMono_id hε.1 hx ht htt' h
    rcases le_total T t' with h1 | h1
    · refine lt_level_of_notMem C hm0.le hε.2 hx (ht.trans (le_of_lt htt')) ?_
      rw [id, ← hmT _ (mul_le_mul_of_nonneg_left h1 hd.le)]
      exact hmono (mul_pos hd (ht.trans_lt htt'))
    · refine h.trans_lt ?_
      have h2 := hc x t' t
      have h3 := C.gauge_collar x t' hx (ht.trans (le_of_lt htt'))
      have h4 : 0 < t'.1 - t := sub_pos.2 htt'
      rw [abs_of_pos h4] at h2
      have h5 : c * t < Piece.cutGauge φ (C.collar (x, t')) := by
        have : 0 ≤ c := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans h2) h4
        linarith [mul_le_mul_of_nonneg_left ((sub_pos.1 h4).le.trans h1) this]
      have h6 := mul_le_mul_of_nonneg_right (neg_le_of_abs_le h2) ht
      simp only [level, C.height_collar, id]
      nlinarith [mul_pos hd (mul_pos h4 (sub_pos.2 h5)), mul_le_mul_of_nonneg_left h6 hd.le]
  · refine Crossing.nonempty hT (hg.mul (hm.comp P.continuous_height)) hmT
      fun x t t' ht htt' h => ?_
    by_cases hx : x ∈ range C.window
    · exact lt_level_of_mem C hmono hε.1 hx ht htt' h
    · exact lt_level_of_notMem C hm0.le hε.2 hx (ht.trans (le_of_lt htt'))
        (hmono (mul_pos hd (ht.trans_lt htt')))

end Existence

section Column

variable (C : CutCollar P φ) {κ : ℝ} (x : P.edge) {t t' : Ioo (-1 : ℝ) 1}

/-- Near the sheet its map is constant along the columns. -/
theorem apply_collar_eq (hκ : κ ≤ C.width ^ 2 / 2) (ht : 0 ≤ t.1) (ht' : 0 ≤ t'.1)
    (h : Piece.cutGauge φ (C.collar (x, t)) < κ ∨ Piece.cutGauge φ (C.collar (x, t')) < κ) :
    φ (C.collar (x, t')) = φ (C.collar (x, t)) := by
  by_cases hx : x ∈ range C.window
  · obtain ⟨⟨l, s⟩, rfl⟩ := hx
    rw [C.apply_collar l s t ht, C.apply_collar l s t' ht']
  · rcases h with h | h
    · exact absurd (h.trans_le hκ) (C.gauge_collar x t hx ht).not_gt
    · exact absurd (h.trans_le hκ) (C.gauge_collar x t' hx ht').not_gt

/-- A column does not change sides of a small level of the suture function. -/
theorem sign_collar_iff (hκ : κ ≤ C.margin / 2) {r : ℝ} (hr : r ∈ Ioo (-κ) κ) :
    (r < P.sign (C.collar (x, t')) ↔ r < P.sign (C.collar (x, t))) ∧
      (P.sign (C.collar (x, t')) < r ↔ P.sign (C.collar (x, t)) < r) := by
  rcases lt_or_ge |P.sign x.1| C.margin with h | h
  · rw [C.sign_collar_eq x t h, C.sign_collar_eq x t' h]
    exact ⟨Iff.rfl, Iff.rfl⟩
  rcases le_abs'.1 h with h | h
  · have h1 := C.sign_collar_le x t h
    have h2 := C.sign_collar_le x t' h
    constructor <;> constructor <;> intro <;> linarith [hr.1]
  · have h1 := C.margin_le_sign_collar x t h
    have h2 := C.margin_le_sign_collar x t' h
    constructor <;> constructor <;> intro <;> linarith [hr.2]

end Column

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- **Rounding the corners.**  A map that rests away from the edge carries the rounded cut onto the
cut with corners.  It does not change the value of the sheet map near the sheet, nor the side of a
point of any level of the suture function near zero.  Every component of the rounded cut reaches
the region where the map rests. -/
theorem exists_columnMap (hφ : P.IsSheet φ) : ∃ κ > 0, ∃ y > 0, ∀ m : ℝ → ℝ, Continuous m →
    StrictMono m → 0 < m 0 → (∀ t, y ≤ t → m t = t) → ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      (∀ x, 0 < P.cutHeight φ ε x →
        ∃ z ∈ connectedComponentIn {x | 0 < P.cutHeight φ ε x} x, 2 * y < P.height z) ∧
      ∃ F : N → N, ContinuousOn F {x | 0 ≤ P.cutHeight φ ε x} ∧
        InjOn F {x | 0 ≤ P.cutHeight φ ε x} ∧
        F '' {x | 0 ≤ P.cutHeight φ ε x} = cornerCut P.height (Piece.cutGauge φ) m ε ∧
        F '' {x | P.cutHeight φ ε x = 0} = cornerEdge P.height (Piece.cutGauge φ) m ε ∧
        (∀ x, 2 * y ≤ P.height x → F x = x) ∧
        ∀ x, 0 ≤ P.cutHeight φ ε x →
          (Piece.cutGauge φ x < κ ∨ Piece.cutGauge φ (F x) < κ → φ (F x) = φ x) ∧
          ∀ r ∈ Ioo (-κ) κ,
            (r < P.sign (F x) ↔ r < P.sign x) ∧ (P.sign (F x) < r ↔ P.sign x < r) := by
  obtain ⟨C⟩ := hφ.nonempty_cutCollar
  obtain ⟨c, hc, -⟩ := C.exists_speed _ (Piece.contMDiff_cutGauge hφ.contMDiff)
  obtain ⟨T, hT, hcross⟩ := exists_nonempty_crossing C hφ.contMDiff.continuous hc
  have hd := C.depth_pos
  have hw := C.width_pos
  refine ⟨min (C.width ^ 2 / 2) (C.margin / 2), lt_min (by positivity) (half_pos C.margin_pos),
    C.depth * T, mul_pos hd hT, fun m hm hmono hm0 hmT => ⟨C.width ^ 2 / 2 * m 0, by positivity,
    fun ε hε => ?_⟩⟩
  obtain ⟨⟨K⟩, ⟨L⟩⟩ := hcross m hm hmono hm0 hmT ε hε
  obtain ⟨F, hF⟩ := K.exists_isSlide L
  obtain ⟨F', hF'⟩ := L.exists_isSlide K
  have hcut : {x | 0 ≤ P.cutHeight φ ε x} = cornerCut P.height (Piece.cutGauge φ) id ε := by
    ext x
    refine ⟨fun h => ⟨?_, sub_nonneg.1 h⟩, fun h => sub_nonneg.2 h.2⟩
    exact (pos_of_mul_pos_right (hε.1.trans_le (sub_nonneg.1 h)) (Complex.normSq_nonneg _)).le
  have hedge : {x | P.cutHeight φ ε x = 0} = cornerEdge P.height (Piece.cutGauge φ) id ε := by
    ext x
    refine ⟨fun h => ⟨hcut ▸ le_of_eq (Eq.symm h), .inr (sub_eq_zero.1 h)⟩, fun h => ?_⟩
    refine sub_eq_zero.2 (h.2.resolve_left fun h0 => hε.1.not_ge ?_)
    simpa [h0] using h.1.2
  rw [hcut, hedge]
  refine ⟨fun x hx => ?_, F, hF.continuousOn.mono fun x hx => hx.1, (hF.leftInvOn hF').injOn,
    Subset.antisymm (image_subset_iff.2 fun x hx => (hF.apply_mem hx).1) fun x hx =>
      ⟨F' x, (hF'.apply_mem hx).1, hF'.leftInvOn hF hx⟩,
    Subset.antisymm (image_subset_iff.2 fun x hx => (hF.apply_mem hx.1).2 hx) fun x hx =>
      ⟨F' x, (hF'.apply_mem hx.1).2 hx, hF'.leftInvOn hF hx.1⟩, hF.apply_of_le, fun x hx => ?_⟩
  · rcases hF.eq_or (hcut.subset hx.le).1 with ⟨e, t, -, ht, -, -, rfl, -⟩ | ⟨h, -⟩
    · have hpre : IsPreconnected (Ici t) := by
        rw [← IsInducing.subtypeVal.isPreconnected_image]
        convert isPreconnected_Ico (a := t.1) (b := 1)
        ext s
        exact ⟨fun ⟨s', h, h'⟩ => h' ▸ ⟨h, s'.2.2⟩,
          fun h => ⟨⟨s, t.2.1.trans_le h.1, h.2⟩, h.1, rfl⟩⟩
      have hcol : Continuous fun s => C.collar (e, s) :=
        C.isOpenEmbedding_collar.continuous.comp (by fun_prop)
      refine ⟨C.collar (e, max t ⟨3 / 4, by norm_num⟩),
        (hpre.image _ hcol.continuousOn).subset_connectedComponentIn ⟨t, self_mem_Ici, rfl⟩ ?_
          ⟨_, mem_Ici.2 (le_max_left t _), rfl⟩, ?_⟩
      · rintro _ ⟨s, hs, rfl⟩
        rcases (mem_Ici.1 hs).eq_or_lt with rfl | hs
        · exact hx
        · exact sub_pos.2 (K.lt_of_lt e t s ht hs (sub_pos.1 hx).le)
      · rw [C.height_collar, mul_left_comm]
        refine mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ (le_max_right t.1 (3 / 4))) hd
        linarith [K.mem_Ioc.2]
    · exact ⟨x, mem_connectedComponentIn hx, K.lt_height h⟩
  · rcases hF.eq_or (hcut.subset hx).1 with ⟨e, t, t', ht, ht', -, rfl, h⟩ | ⟨-, h⟩
    · rw [h]
      exact ⟨apply_collar_eq C e (min_le_left _ _) ht ht',
        fun r hr => sign_collar_iff C e (min_le_right _ _) hr⟩
    · rw [h]
      exact ⟨fun _ => rfl, fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩

end Links5.SuturedCut

end
