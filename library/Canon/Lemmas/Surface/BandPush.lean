/-
Moving the edge of a set along a bicollar, by an isotopy.
-/
import Canon.Lemmas.Surface.Intersection
import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Basic

/-!
# Pushing edges along bicollars

Let `c : C × ℝ → B` be an open embedding into a Hausdorff space with `C` compact.  A subset of `B`
whose trace on `C × [α, β]` is the part below the height `p` is isotopic, with compact support, to
the set whose trace is the part below the height `q`: the heights are moved by an isotopy.

## Main results

* `Surface.isotopicWithCompactSupport_push`
-/

open Set Topology
open scoped unitInterval

namespace Surface

/-- The function of a height that moves the height `p` to `q` and keeps those outside the interval
from `α` to `β`. -/
private noncomputable def pushHeight (α β p q s : ℝ) : ℝ :=
  s + (q - p) * max 0 (min ((s - α) / (p - α)) ((β - s) / (β - p)))

section pushHeight

variable {α β p q s : ℝ}

private theorem pushHeight_of_le (hp : p ∈ Ioo α β) (hs : s ∈ Icc α p) :
    pushHeight α β p q s = α + (q - α) * ((s - α) / (p - α)) := by
  have h1 := sub_pos.2 hp.1
  have h2 := sub_pos.2 hp.2
  have h3 : (s - α) / (p - α) ≤ 1 := (div_le_one h1).2 (by linarith [hs.2])
  have h4 : 1 ≤ (β - s) / (β - p) := (one_le_div h2).2 (by linarith [hs.2])
  have h5 : 0 ≤ (s - α) / (p - α) := div_nonneg (sub_nonneg.2 hs.1) h1.le
  rw [pushHeight, min_eq_left (h3.trans h4), max_eq_right h5]
  field_simp
  ring

private theorem pushHeight_of_ge (hp : p ∈ Ioo α β) (hs : s ∈ Icc p β) :
    pushHeight α β p q s = β - (β - q) * ((β - s) / (β - p)) := by
  have h1 := sub_pos.2 hp.1
  have h2 := sub_pos.2 hp.2
  have h3 : (β - s) / (β - p) ≤ 1 := (div_le_one h2).2 (by linarith [hs.1])
  have h4 : 1 ≤ (s - α) / (p - α) := (one_le_div h1).2 (by linarith [hs.1])
  have h5 : 0 ≤ (β - s) / (β - p) := div_nonneg (sub_nonneg.2 hs.2) h2.le
  rw [pushHeight, min_eq_right (h3.trans h4), max_eq_right h5]
  field_simp
  ring

private theorem pushHeight_of_notMem (hp : p ∈ Ioo α β) (hs : s ∉ Ioo α β) :
    pushHeight α β p q s = s := by
  have h1 := sub_pos.2 hp.1
  have h2 := sub_pos.2 hp.2
  have : min ((s - α) / (p - α)) ((β - s) / (β - p)) ≤ 0 := by
    by_cases hα : s ≤ α
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h1.le)
    · have : β ≤ s := not_lt.1 fun h => hs ⟨not_le.1 hα, h⟩
      exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h2.le)
  simp [pushHeight, max_eq_left this]

private theorem pushHeight_mem_lower (hp : p ∈ Ioo α β) (hq : q ∈ Ioo α β) (hs : s ∈ Icc α p) :
    pushHeight α β p q s ∈ Icc α q ∧ (s < p → pushHeight α β p q s < q) := by
  have h1 := sub_pos.2 hp.1
  have h2 := sub_pos.2 hq.1
  have h3 : (s - α) / (p - α) ≤ 1 := (div_le_one h1).2 (by linarith [hs.2])
  have h5 : 0 ≤ (s - α) / (p - α) := div_nonneg (sub_nonneg.2 hs.1) h1.le
  rw [pushHeight_of_le hp hs]
  refine ⟨⟨by nlinarith, by nlinarith⟩, fun h => ?_⟩
  have h6 : (s - α) / (p - α) < 1 := (div_lt_one h1).2 (by linarith)
  nlinarith

private theorem pushHeight_mem_upper (hp : p ∈ Ioo α β) (hq : q ∈ Ioo α β) (hs : s ∈ Icc p β) :
    pushHeight α β p q s ∈ Icc q β := by
  have h1 := sub_pos.2 hp.2
  have h2 := sub_pos.2 hq.2
  have h3 : (β - s) / (β - p) ≤ 1 := (div_le_one h1).2 (by linarith [hs.1])
  have h5 : 0 ≤ (β - s) / (β - p) := div_nonneg (sub_nonneg.2 hs.2) h1.le
  rw [pushHeight_of_ge hp hs]
  exact ⟨by nlinarith, by nlinarith⟩

/-- The heights are moved back by the function with `p` and `q` exchanged. -/
private theorem pushHeight_pushHeight (hp : p ∈ Ioo α β) (hq : q ∈ Ioo α β) :
    pushHeight α β q p (pushHeight α β p q s) = s := by
  have h1 := (sub_pos.2 hp.1).ne'
  have h2 := (sub_pos.2 hp.2).ne'
  have h3 := (sub_pos.2 hq.1).ne'
  have h4 := (sub_pos.2 hq.2).ne'
  by_cases hs : s ∈ Ioo α β
  · rcases le_total s p with h | h
    · have hs' : s ∈ Icc α p := ⟨hs.1.le, h⟩
      rw [pushHeight_of_le hq (pushHeight_mem_lower hp hq hs').1, pushHeight_of_le hp hs']
      field_simp
      ring
    · have hs' : s ∈ Icc p β := ⟨h, hs.2.le⟩
      rw [pushHeight_of_ge hq (pushHeight_mem_upper hp hq hs'), pushHeight_of_ge hp hs']
      field_simp
      ring
  · rw [pushHeight_of_notMem hp hs, pushHeight_of_notMem hq hs]

private theorem continuous_pushHeight (α β p : ℝ) :
    Continuous fun a : ℝ × ℝ => pushHeight α β p a.1 a.2 := by
  unfold pushHeight
  fun_prop

end pushHeight

section pushMap

variable {B C : Type*} {c : C × ℝ → B} {α β p q : ℝ}

open Classical in
/-- The map of `B` that moves the heights of the bicollar `c`. -/
private noncomputable def pushMap (c : C × ℝ → B) (α β p q : ℝ) (b : B) : B :=
  if h : ∃ a, c a = b then c (h.choose.1, pushHeight α β p q h.choose.2) else b

private theorem pushMap_apply (hc : Function.Injective c) (a : C × ℝ) :
    pushMap c α β p q (c a) = c (a.1, pushHeight α β p q a.2) := by
  have h : ∃ a', c a' = c a := ⟨a, rfl⟩
  rw [pushMap, dif_pos h, hc h.choose_spec]

private theorem pushMap_of_notMem (hc : Function.Injective c) (hp : p ∈ Ioo α β) {b : B}
    (hb : b ∉ c '' (univ ×ˢ Icc α β)) : pushMap c α β p q b = b := by
  by_cases h : b ∈ range c
  · obtain ⟨a, rfl⟩ := h
    rw [pushMap_apply hc, pushHeight_of_notMem hp fun ha =>
      hb ⟨a, ⟨trivial, Ioo_subset_Icc_self ha⟩, rfl⟩]
  · exact dif_neg h

private theorem pushMap_pushMap (hc : Function.Injective c) (hp : p ∈ Ioo α β) (hq : q ∈ Ioo α β)
    (b : B) : pushMap c α β q p (pushMap c α β p q b) = b := by
  by_cases h : b ∈ range c
  · obtain ⟨a, rfl⟩ := h
    rw [pushMap_apply hc, pushMap_apply hc]
    exact congrArg c (Prod.ext rfl (pushHeight_pushHeight hp hq))
  · have h1 : pushMap c α β p q b = b := dif_neg h
    rw [h1]
    exact dif_neg h

variable [TopologicalSpace B] [T2Space B] [TopologicalSpace C] [CompactSpace C]

private theorem continuous_pushMap (hc : IsOpenEmbedding c) (hp : p ∈ Ioo α β) :
    Continuous fun x : ℝ × B => pushMap c α β p x.1 x.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨q, b⟩ => ?_
  by_cases h : b ∈ range c
  · obtain ⟨a, rfl⟩ := h
    refine ((IsOpenEmbedding.id.prodMap hc).continuousAt_iff (x := (q, a))).1 ?_
    have h1 : (fun x : ℝ × B => pushMap c α β p x.1 x.2) ∘ Prod.map id c =
        fun x => c (x.2.1, pushHeight α β p x.1 x.2.2) :=
      funext fun x => pushMap_apply hc.injective x.2
    rw [h1]
    exact (hc.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_pushHeight α β p).comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))))).continuousAt
  · have hK : IsClosed (c '' (univ ×ˢ Icc α β)) :=
      ((isCompact_univ.prod isCompact_Icc).image hc.continuous).isClosed
    refine continuousAt_snd.congr ?_
    filter_upwards [(hK.isOpen_compl.preimage (continuous_snd (X := ℝ))).mem_nhds
      (show b ∉ _ from fun hb => h (image_subset_range _ _ hb))] with x hx
    exact (pushMap_of_notMem hc.injective hp hx).symm

/-- **Pushing an edge along a bicollar.**  Two sets that agree off the part of a bicollar between
the heights `α` and `β`, and there are the parts below the heights `p` and `q`, are isotopic with
compact support. -/
theorem isotopicWithCompactSupport_push (hc : IsOpenEmbedding c) (hp : p ∈ Ioo α β)
    (hq : q ∈ Ioo α β) {N N' : Set B} (hN : ∀ x, ∀ s ∈ Icc α β, c (x, s) ∈ N ↔ s < p)
    (hN' : ∀ x, ∀ s ∈ Icc α β, c (x, s) ∈ N' ↔ s < q)
    (hoff : ∀ b ∉ c '' (univ ×ˢ Icc α β), b ∈ N ↔ b ∈ N') :
    IsotopicWithCompactSupport N N' := by
  have hi := hc.injective
  let r : I → ℝ := fun t => p + t * (q - p)
  have hr : ∀ t, r t ∈ Ioo α β := fun t => by
    have h := (convex_Ioo α β).add_smul_sub_mem hp hq t.2
    rwa [smul_eq_mul] at h
  have hrc : Continuous r := by fun_prop
  have hcont : ∀ {p : ℝ}, p ∈ Ioo α β → ∀ q, Continuous (pushMap c α β p q) := fun hp q =>
    (continuous_pushMap hc hp).comp (continuous_const.prodMk continuous_id)
  let H : I → B ≃ₜ B := fun t =>
    { toFun := pushMap c α β p (r t)
      invFun := pushMap c α β (r t) p
      left_inv := pushMap_pushMap hi hp (hr t)
      right_inv := pushMap_pushMap hi (hr t) hp
      continuous_toFun := hcont hp _
      continuous_invFun := hcont (hr t) _ }
  refine ⟨H, (continuous_pushMap hc hp).comp ((hrc.comp continuous_fst).prodMk continuous_snd),
    Homeomorph.ext fun y => ?_, ⟨c '' (univ ×ˢ Icc α β),
      (isCompact_univ.prod isCompact_Icc).image hc.continuous,
      fun t x hx => pushMap_of_notMem hi hp hx⟩, ?_⟩
  · show pushMap c α β p (r 0) y = y
    have h0 : r 0 = p := by simp [r]
    by_cases hy : y ∈ range c
    · obtain ⟨a, rfl⟩ := hy
      rw [pushMap_apply hi, h0]
      simp [pushHeight]
    · exact dif_neg hy
  · have h1 : r 1 = q := by simp [r]
    have key : ∀ b, H 1 b ∈ N' ↔ b ∈ N := by
      intro b
      show pushMap c α β p (r 1) b ∈ N' ↔ b ∈ N
      rw [h1]
      by_cases hb : b ∈ c '' (univ ×ˢ Icc α β)
      · obtain ⟨⟨x, s⟩, ⟨-, hs⟩, rfl⟩ := hb
        rw [pushMap_apply hi, hN x s hs]
        rcases lt_or_ge s p with h | h
        · have h2 := pushHeight_mem_lower hp hq ⟨hs.1, h.le⟩
          rw [hN' x _ ⟨h2.1.1, h2.1.2.trans hq.2.le⟩]
          exact iff_of_true (h2.2 h) h
        · have h2 := pushHeight_mem_upper hp hq ⟨h, hs.2⟩
          rw [hN' x _ ⟨hq.1.le.trans h2.1, h2.2⟩]
          exact iff_of_false h2.1.not_gt h.not_gt
      · rw [pushMap_of_notMem hi hp hb, hoff b hb]
    ext b
    refine ⟨?_, fun hb => ?_⟩
    · rintro ⟨b, hb, rfl⟩
      exact (key b).2 hb
    · obtain ⟨b, rfl⟩ := (H 1).surjective b
      exact ⟨b, (key b).1 hb, rfl⟩

end pushMap

end Surface
