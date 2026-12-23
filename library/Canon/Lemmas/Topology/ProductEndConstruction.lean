/-
Product ends from products and by reversal.
-/
import Canon.Lemmas.Topology.ProductEnd
import Mathlib.Topology.Constructions
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Making product ends

A product of a compact space and `[0, 1)` is a product end about its zero level.  In a compact
Hausdorff space, a product end on an open part becomes, read backwards, a product end about the
complement of that part, on the complement of its core.

## Main results

* `Topology.ProductEnd.ofProd`;
* `Topology.ProductEnd.reverse`, `Topology.ProductEnd.core_reverse`;
* `Topology.ProductEnd.map`, `Topology.ProductEnd.core_map`.
-/

noncomputable section

open Set Function

universe u v

namespace Topology.ProductEnd

variable {Y : Type u} [TopologicalSpace Y] {D : Type v} [TopologicalSpace D] [CompactSpace D]

open Classical in
/-- The slide along the second factor. -/
private def slide (e : Y ≃ₜ D × Ico (0 : ℝ) 1) (y : Y) (s : ℝ) : Y :=
  if h : 1 - s ∈ Ico (0 : ℝ) 1 then e.symm ((e y).1, ⟨1 - s, h⟩) else y

private theorem apply_slide (e : Y ≃ₜ D × Ico (0 : ℝ) 1) (y : Y) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (e (slide e y s)).1 = (e y).1 ∧ ((e (slide e y s)).2 : ℝ) = 1 - s := by
  have h : 1 - s ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [slide, dif_pos h, e.apply_symm_apply]
  exact ⟨rfl, rfl⟩

private theorem eq_of_apply_eq (e : Y ≃ₜ D × Ico (0 : ℝ) 1) {y z : Y} (h₁ : (e y).1 = (e z).1)
    (h₂ : ((e y).2 : ℝ) = (e z).2) : y = z :=
  e.injective (Prod.ext h₁ (Subtype.ext h₂))

/-- The product of a compact space and a half open interval, about its zero level. -/
def ofProd (e : Y ≃ₜ D × Ico (0 : ℝ) 1) : ProductEnd Y where
  level y := 1 - ((e y).2 : ℝ)
  ray := slide e
  continuous_level := by fun_prop
  level_mem y := ⟨by linarith [(e y).2.2.2], by linarith [(e y).2.2.1]⟩
  level_ray y s _ hs := by rw [(apply_slide e y hs).2, sub_sub_cancel]
  ray_ray y s t _ hs ht := eq_of_apply_eq e
    (((apply_slide e _ ht).1.trans (apply_slide e y hs).1).trans (apply_slide e y ht).1.symm)
    ((apply_slide e _ ht).2.trans (apply_slide e y ht).2.symm)
  ray_level y hy := by
    have h : 1 - ((e y).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [(e y).2.2.2], hy⟩
    exact eq_of_apply_eq e (apply_slide e y h).1 ((apply_slide e y h).2.trans (sub_sub_cancel _ _))
  continuousOn_ray := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (f := fun p : ↥({x | 1 - ((e x).2 : ℝ) < 1} ×ˢ Ioo (0 : ℝ) 1) =>
      e.symm ((e p.1.1).1, ⟨1 - p.1.2, ⟨by linarith [p.2.2.2], by linarith [p.2.2.1]⟩⟩))
      (by fun_prop) fun p => ?_
    show _ = slide e p.1.1 p.1.2
    rw [slide, dif_pos (show 1 - p.1.2 ∈ Ico (0 : ℝ) 1 from
      ⟨by linarith [p.2.2.2], by linarith [p.2.2.1]⟩)]
  isCompact_ge a ha := by
    have hemb : IsEmbedding fun q : D × Ico (0 : ℝ) 1 => (q.1, (q.2 : ℝ)) :=
      IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    rw [(hemb.comp e.isEmbedding).isInducing.isCompact_iff]
    convert (isCompact_univ (X := D)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1 - a)) using 1
    ext ⟨d, t⟩
    constructor
    · rintro ⟨y, hy, h⟩
      rw [← h]
      exact ⟨trivial, (e y).2.2.1, by
        show ((e y).2 : ℝ) ≤ 1 - a
        linarith [show a ≤ 1 - ((e y).2 : ℝ) from hy]⟩
    · rintro ⟨-, h0, h1⟩
      refine ⟨e.symm (d, ⟨t, h0, by linarith⟩), ?_, by simp⟩
      show a ≤ 1 - ((e (e.symm _)).2 : ℝ)
      rw [e.apply_symm_apply]
      linarith

theorem core_ofProd (e : Y ≃ₜ D × Ico (0 : ℝ) 1) :
    (ofProd e).core = {y | ((e y).2 : ℝ) = 0} := by
  ext y
  show 1 - ((e y).2 : ℝ) = 1 ↔ ((e y).2 : ℝ) = 0
  constructor <;> intro h <;> linarith

variable {W : Type u} [TopologicalSpace W] {X : Type v} [TopologicalSpace X]
  (P : ProductEnd W) {ψ : W → X} (hψ : IsOpenEmbedding ψ)

open Classical in
/-- The level read backwards. -/
private def backLevel (ψ : W → X) (y : X) : ℝ :=
  if h : y ∈ range ψ then 1 - P.level h.choose else 1

private theorem backLevel_apply (hψ : IsOpenEmbedding ψ) (w : W) :
    P.backLevel ψ (ψ w) = 1 - P.level w := by
  have h : ψ w ∈ range ψ := mem_range_self w
  rw [backLevel, dif_pos h, hψ.injective h.choose_spec]

open Classical in
/-- The slide read backwards. -/
private def backRay (y : ↥(ψ '' P.core)ᶜ) (t : ℝ) : ↥(ψ '' P.core)ᶜ :=
  if h : (y : X) ∈ range ψ then
    if h' : ψ (P.ray h.choose (1 - t)) ∉ ψ '' P.core then ⟨ψ (P.ray h.choose (1 - t)), h'⟩ else y
  else y

private theorem backRay_eq (hψ : IsOpenEmbedding ψ) {y : ↥(ψ '' P.core)ᶜ} {t : ℝ}
    (hy : P.backLevel ψ y < 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ w, (P.level w < 1 ∧ (y : X) = ψ w) ∧ (P.backRay y t : X) = ψ (P.ray w (1 - t)) := by
  have hy' : (y : X) ∈ range ψ := by
    by_contra h
    exact hy.ne (dif_neg h)
  have hw : P.level hy'.choose < 1 :=
    P.level_lt_one fun h1 => y.2 ⟨_, h1, hy'.choose_spec⟩
  refine ⟨hy'.choose, ⟨hw, hy'.choose_spec.symm⟩, ?_⟩
  have h : ψ (P.ray hy'.choose (1 - t)) ∉ ψ '' P.core := fun ⟨v, hv, he⟩ => by
    have h1 := P.level_ray _ (1 - t) hw ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [← hψ.injective he, show P.level v = 1 from hv] at h1
    linarith [ht.1]
  rw [backRay, dif_pos hy', dif_pos h]

private theorem continuous_backLevel [T2Space W] [T2Space X] (hψ : IsOpenEmbedding ψ) :
    Continuous (P.backLevel ψ) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases h : y ∈ range ψ
  · obtain ⟨w, rfl⟩ := h
    rw [ContinuousAt, ← hψ.map_nhds_eq w, Filter.tendsto_map'_iff]
    exact ((continuous_const.sub P.continuous_level).congr
      fun w => (P.backLevel_apply hψ w).symm).continuousAt
  · -- near the complement of the part the level below is small
    have hy1 : P.backLevel ψ y = 1 := dif_neg h
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hK := ((P.isCompact_ge ε hε).image hψ.continuous).isClosed
    filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨w, _, hw⟩ => h ⟨w, hw⟩] with z hz
    rw [hy1, Real.dist_eq]
    by_cases hzr : z ∈ range ψ
    · obtain ⟨w, rfl⟩ := hzr
      rw [P.backLevel_apply hψ, abs_lt]
      have : P.level w < ε := lt_of_not_ge fun hw => hz ⟨w, hw, rfl⟩
      constructor <;> linarith [(P.level_mem w).1]
    · rw [show P.backLevel ψ z = 1 from dif_neg hzr, sub_self, abs_zero]
      exact hε

/-- Read backwards, a product end on an open part of a compact space is one about the
complement of that part. -/
def reverse [T2Space W] [CompactSpace X] [T2Space X] : ProductEnd ↥(ψ '' P.core)ᶜ where
  level y := P.backLevel ψ y
  ray := P.backRay
  continuous_level := (P.continuous_backLevel hψ).comp continuous_subtype_val
  level_mem := by
    rintro ⟨y, hy⟩
    by_cases h : y ∈ range ψ
    · obtain ⟨w, rfl⟩ := h
      rw [P.backLevel_apply hψ]
      have hw : P.level w < 1 := P.level_lt_one fun h1 => hy ⟨w, h1, rfl⟩
      exact ⟨by linarith, by linarith [(P.level_mem w).1]⟩
    · rw [show P.backLevel ψ y = 1 from dif_neg h]
      exact ⟨one_pos, le_rfl⟩
  level_ray y t hy ht := by
    obtain ⟨w, hw, he⟩ := P.backRay_eq hψ hy ht
    rw [he, P.backLevel_apply hψ, P.level_ray _ _ hw.1 ⟨by linarith [ht.2], by linarith [ht.1]⟩]
    ring
  ray_ray y s t hy hs ht := by
    obtain ⟨w, hw, he⟩ := P.backRay_eq hψ hy hs
    obtain ⟨w', hw', he'⟩ := P.backRay_eq hψ hy ht
    obtain rfl : w = w' := hψ.injective (hw.2.symm.trans hw'.2)
    have hm : (1 - s) ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have hys : P.backLevel ψ (P.backRay y s : X) < 1 := by
      rw [he, P.backLevel_apply hψ, P.level_ray _ _ hw.1 hm]; linarith [hs.2]
    obtain ⟨v, hv, he''⟩ := P.backRay_eq hψ hys ht
    obtain rfl : v = P.ray w (1 - s) := hψ.injective (hv.2.symm.trans he)
    refine Subtype.ext (he''.trans (Eq.trans ?_ he'.symm))
    rw [P.ray_ray _ _ _ hw.1 hm ⟨by linarith [ht.2], by linarith [ht.1]⟩]
  ray_level y hy := by
    have hy' : y.1 ∈ range ψ := by
      by_contra h
      exact hy.ne (dif_neg h)
    obtain ⟨w, hw⟩ := hy'
    have hw1 : P.level w < 1 := P.level_lt_one fun h1 => y.2 ⟨w, h1, hw⟩
    have ht : P.backLevel ψ y ∈ Ioo (0 : ℝ) 1 := by
      rw [← hw, P.backLevel_apply hψ]
      exact ⟨by linarith, by linarith [(P.level_mem w).1]⟩
    obtain ⟨v, hv, he⟩ := P.backRay_eq hψ hy ht
    obtain rfl : v = w := hψ.injective (hv.2.symm.trans hw.symm)
    refine Subtype.ext (he.trans ?_)
    rw [← hw, P.backLevel_apply hψ, sub_sub_cancel, P.ray_level _ hw1]
  continuousOn_ray := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    intro p hp
    have : Nonempty W := (P.backRay_eq hψ hp.1 hp.2).nonempty
    let φ := hψ.toOpenPartialHomeomorph ψ
    have hr : ∀ q ∈ {z : ↥(ψ '' P.core)ᶜ | P.backLevel ψ z < 1} ×ˢ Ioo (0 : ℝ) 1,
        P.level (φ.symm q.1) < 1 ∧ (q.1 : X) ∈ range ψ ∧
          (P.backRay q.1 q.2 : X) = ψ (P.ray (φ.symm q.1) (1 - q.2)) := fun q hq => by
      obtain ⟨w, hw, he⟩ := P.backRay_eq hψ hq.1 hq.2
      have hs : φ.symm (q.1 : X) = w := by
        rw [hw.2]
        exact φ.left_inv (mem_univ w)
      rw [hs]
      exact ⟨hw.1, ⟨w, hw.2.symm⟩, he⟩
    refine (ContinuousOn.congr ?_ fun q hq => (hr q hq).2.2) p hp
    refine hψ.continuous.comp_continuousOn ?_
    refine P.continuousOn_ray.comp (f := fun q : ↥(ψ '' P.core)ᶜ × ℝ => (φ.symm q.1, 1 - q.2))
      (ContinuousOn.prodMk ?_ (by fun_prop)) fun q hq => ⟨(hr q hq).1, ?_⟩
    · refine φ.continuousOn_symm.comp (by fun_prop) fun q hq => ?_
      rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact (hr q hq).2.1
    · exact ⟨by linarith [hq.2.2], by linarith [hq.2.1]⟩
  isCompact_ge a ha := by
    rw [IsInducing.subtypeVal.isCompact_iff]
    have h : Subtype.val '' {y : ↥(ψ '' P.core)ᶜ | a ≤ P.backLevel ψ y} =
        {y | a ≤ P.backLevel ψ y} := by
      refine Subset.antisymm (by rintro _ ⟨y, hy, rfl⟩; exact hy) fun y hy => ?_
      refine ⟨⟨y, ?_⟩, hy, rfl⟩
      rintro ⟨w, hw, rfl⟩
      have : a ≤ P.backLevel ψ (ψ w) := hy
      rw [P.backLevel_apply hψ, show P.level w = 1 from hw] at this
      linarith
    exact h ▸ (isClosed_le continuous_const (P.continuous_backLevel hψ)).isCompact

/-- Read backwards, the core is the complement of the part. -/
theorem core_reverse [T2Space W] [CompactSpace X] [T2Space X] :
    (P.reverse hψ).core = Subtype.val ⁻¹' (range ψ)ᶜ := by
  ext y
  show P.backLevel ψ y = 1 ↔ (y : X) ∉ range ψ
  refine ⟨fun h ⟨w, hw⟩ => ?_, fun h => dif_neg h⟩
  rw [← hw, P.backLevel_apply hψ] at h
  linarith [(P.level_mem w).1]

/-- A product end carried along a homeomorphism. -/
def map {W' : Type v} [TopologicalSpace W'] (e : W ≃ₜ W') : ProductEnd W' where
  level y := P.level (e.symm y)
  ray y t := e (P.ray (e.symm y) t)
  continuous_level := P.continuous_level.comp e.symm.continuous
  level_mem y := P.level_mem _
  level_ray y t hy ht := by rw [e.symm_apply_apply, P.level_ray _ t hy ht]
  ray_ray y s t hy hs ht := by rw [e.symm_apply_apply, P.ray_ray _ s t hy hs ht]
  ray_level y hy := by rw [P.ray_level _ hy, e.apply_symm_apply]
  continuousOn_ray := e.continuous.comp_continuousOn (P.continuousOn_ray.comp
    ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn fun _ hq => hq)
  isCompact_ge a ha := by
    have h : {y | a ≤ P.level (e.symm y)} = e '' {x | a ≤ P.level x} := by
      rw [e.image_eq_preimage_symm]
      rfl
    exact h ▸ (P.isCompact_ge a ha).image e.continuous

/-- The core goes along. -/
theorem core_map {W' : Type v} [TopologicalSpace W'] (e : W ≃ₜ W') :
    (P.map e).core = e '' P.core := by
  rw [e.image_eq_preimage_symm]
  rfl

end Topology.ProductEnd

end
