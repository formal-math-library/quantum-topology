/-
The flow towards a cusp and the retraction onto the truncated region.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TruncatedQuotient

/-!
# The flow along rays from the cusps

Adding weight at the mark of a cusp label moves a developed point along its ray from the cusp, and
the weight of the bare cusp in the subdivision grows strictly with it.  So in the star of the cusp
every height between zero and one is taken once on each ray, by a formula in the weights.  Moving
the points above one half down to one half retracts the cone onto the truncated region.

## Main definitions

* `LowDimensionalTopology.Tower.starWeight`, `LowDimensionalTopology.Tower.rayPoint`, `LowDimensionalTopology.Tower.flowPoint`,
  `LowDimensionalTopology.Tower.truncateRetraction`.

## Main results

* `LowDimensionalTopology.Tower.IsDeveloped.flowPoint_spec`,
  `LowDimensionalTopology.Tower.IsDeveloped.flowPoint_flowPoint`,
  `LowDimensionalTopology.Tower.IsDeveloped.continuousOn_flowPoint`,
  `LowDimensionalTopology.Tower.IsDeveloped.continuousOn_truncateRetraction`.
-/

open Set Filter Pointwise
open scoped Classical Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

section Definitions

variable (B : G → V →L[ℝ] ℝ) (τ : V →L[ℝ] ℝ) (C : Set V) (q : Set G → V)

/-- The weight of the bare label `A` in the subdivision. -/
def starWeight (A : Set G) (x : V) : ℝ :=
  secondWeight (markWeight B τ C q x).support (markWeight B τ C q x) {A}

/-- The point whose weight at `A` is larger by `c`, before normalising. -/
def rayPoint (A : Set G) (c : ℝ) (x : V) : V :=
  (τ (τ (markSum q (markWeight B τ C q x)) • x + c • q A))⁻¹ •
    (τ (markSum q (markWeight B τ C q x)) • x + c • q A)

/-- What has to be added at `A` for the bare label to weigh `β`. -/
def flowShift (A : Set G) (β : ℝ) (x : V) : ℝ :=
  (β - markWeight B τ C q x A +
    outerBound (markWeight B τ C q x).support (markWeight B τ C q x) {A}) / (1 - β)

/-- The point on the ray through `x` from the cusp at which the bare label weighs `β`. -/
def flowPoint (A : Set G) (β : ℝ) (x : V) : V :=
  rayPoint B τ C q A (flowShift B τ C q A β x) x

/-- Points at which a bare cusp label weighs more than one half are moved to weigh one half. -/
def truncateRetraction (x : V) : V :=
  if h : ∃ A ∈ labels B '' C, A.Infinite ∧ 1 / 2 < starWeight B τ C q A x then
    flowPoint B τ C q h.choose (1 / 2) x
  else x

end Definitions

variable {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V}
  {q : Set G → V} {A : Set G} {x : V}

omit [Group G] in
theorem starWeight_eq (A : Set G) (x : V) :
    starWeight B τ C q A x = max 0 (markWeight B τ C q x A -
      outerBound (markWeight B τ C q x).support (markWeight B τ C q x) {A}) := by
  rw [starWeight, secondWeight, dif_pos (Finset.singleton_nonempty A), Finset.inf'_singleton,
    Finset.card_singleton, Nat.cast_one, one_mul]

omit [Group G] in
theorem starWeight_nonneg (A : Set G) (x : V) : 0 ≤ starWeight B τ C q A x :=
  secondWeight_nonneg

omit [Group G] in
theorem mem_support_of_starWeight_pos (hb : 0 < starWeight B τ C q A x) :
    A ∈ (markWeight B τ C q x).support :=
  Finsupp.mem_support_iff.2 (pos_of_secondWeight_pos hb (Finset.mem_singleton_self A)).ne'

namespace IsDeveloped

variable (h : IsDeveloped ρ B τ future C q)
include h

/-- The weight of a bare label is a coordinate of the developed point. -/
theorem developedPoint_singleton (hAi : A.Infinite) (hx : x ∈ C)
    (hb : 0 < starWeight B τ C q A x) :
    ∃ v, IsCuspVertex v ∧ developedPoint B τ C q x v = starWeight B τ C q A x := by
  obtain ⟨hw, -⟩ := h.markWeight_spec hx
  obtain ⟨D, hnest, hD, hfull, hval, -⟩ := hw.exists_nested
  obtain ⟨d, hd, hdA⟩ := hfull {A}
    (Finset.singleton_subset_iff.2 (mem_support_of_starWeight_pos hb)) hb
  refine ⟨d.orbit, ⟨d, rfl, fun A' hA' => ?_⟩, ?_⟩
  · rw [hdA, Finset.mem_singleton] at hA'
    exact hA' ▸ hAi
  · rw [developedPoint, hval d hd, hdA, starWeight]

/-- A cusp coordinate of a point is zero or the weight of a bare cusp label. -/
theorem exists_starWeight_of_developedPoint {v : ChainOrbit (labels B '' C)} (hx : x ∈ C)
    (hv : IsCuspVertex v) (hne : developedPoint B τ C q x v ≠ 0) :
    ∃ A ∈ labels B '' C, A.Infinite ∧
      developedPoint B τ C q x v = starWeight B τ C q A x := by
  obtain ⟨hw, -⟩ := h.markWeight_spec hx
  obtain ⟨D, hnest, hD, -, hval, hsupp⟩ := hw.exists_nested
  obtain ⟨d, hd, rfl⟩ := hsupp v hne
  obtain ⟨c, hc, hinf⟩ := hv
  obtain ⟨g, hg⟩ := LabelChain.orbit_eq_iff.1 hc
  obtain ⟨A, hAi, hdA⟩ := h.family.eq_singleton_of_forall_infinite (c := d) fun A' hA' => by
    rw [hg, mem_translateChain] at hA'
    exact fun hf => hinf _ hA' hf.smul_set
  refine ⟨A, d.2.2.1 (by rw [hdA]; exact Finset.mem_singleton_self A), hAi, ?_⟩
  rw [developedPoint, hval d hd, hdA, starWeight]

/-- Two bare cusp labels do not both weigh. -/
theorem eq_of_starWeight_pos {A' : Set G} (hx : x ∈ C) (hA : A ∈ labels B '' C)
    (hAi : A.Infinite) (hAi' : A'.Infinite) (hb : 0 < starWeight B τ C q A x)
    (hb' : 0 < starWeight B τ C q A' x) : A = A' := by
  obtain ⟨hw, -⟩ := h.markWeight_spec hx
  have hm := mem_support_of_starWeight_pos hb
  have hm' := mem_support_of_starWeight_pos hb'
  rcases hw.isChain.total hm hm' with hle | hle
  · exact h.family.eq_of_subset A hA A' (hw.support_subset hm') hAi hle
  · exact (h.family.eq_of_subset A' (hw.support_subset hm') A hA hAi' hle).symm

/-- The truncated region by the weights of bare cusp labels. -/
theorem mem_truncatedRegion_iff (hx : x ∈ C) : x ∈ truncatedRegion B τ C q ↔
    ∀ A ∈ labels B '' C, A.Infinite → starWeight B τ C q A x ≤ 1 / 2 := by
  refine ⟨fun hR A hA hAi => ?_, fun hall => ⟨hx, fun v hv => ?_⟩⟩
  · rcases (starWeight_nonneg A x).eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · obtain ⟨v, hv, hvb⟩ := h.developedPoint_singleton hAi hx h0
      exact hvb ▸ hR.2 v hv
  · rcases eq_or_ne (developedPoint B τ C q x v) 0 with h0 | h0
    · rw [h0]; norm_num
    · obtain ⟨A, hA, hAi, he⟩ := h.exists_starWeight_of_developedPoint hx hv h0
      exact he ▸ hall A hA hAi

/-- A point outside the cone has one label in its support. -/
theorem support_eq_of_notMem_future (hx : x ∈ C) (hxf : x ∉ future) :
    (markWeight B τ C q x).support = {labels B x} := by
  obtain ⟨hw, -⟩ := h.markWeight_spec hx
  obtain ⟨A, hA, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.sum_eq.trans_ne one_ne_zero)
  have hall : ∀ A ∈ (markWeight B τ C q x).support, A = labels B x := fun A hA =>
    (h.family.eq_of_subset _ (mem_image_of_mem _ hx) A (hw.support_subset hA)
      (h.infinite_of_notMem x hx hxf) (h.labels_subset hx hA)).symm
  exact Finset.eq_singleton_iff_unique_mem.2 ⟨hall A hA ▸ hA, hall⟩

/-- A cusp label does not carry all the weight of a point of the cone. -/
theorem weight_lt_one (hx : x ∈ C) (hxf : x ∈ future) (hAi : A.Infinite) :
    markWeight B τ C q x A < 1 := by
  obtain ⟨hw, -⟩ := h.markWeight_spec hx
  by_contra hge
  have hA : A ∈ (markWeight B τ C q x).support :=
    Finsupp.mem_support_iff.2 fun h0 => hge (h0 ▸ one_pos)
  have hsupp : ∀ A' ∈ (markWeight B τ C q x).support, A' = A := by
    intro A' hA'
    by_contra hne
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun D => markWeight B τ C q x D)
      (Finset.insert_subset hA (Finset.singleton_subset_iff.2 hA')) fun D _ _ => hw.nonneg D
    rw [hw.sum_eq, Finset.sum_pair (Ne.symm hne)] at h2
    linarith [not_lt.1 hge, (hw.nonneg A').lt_of_ne' (Finsupp.mem_support_iff.1 hA')]
  -- the point is the mark, so its label is finite and equal to the label of the mark
  obtain ⟨y, hy, hyA⟩ := hw.support_subset hA
  obtain ⟨hm, hl⟩ := h.labelling.mark y hy
  have hl' : labels B ((τ (q A))⁻¹ • q A) = A := by
    have := OrderDual.toDual.injective hl
    rwa [OrderDual.ofDual_toDual, hyA] at this
  have hxq : x = (τ (q A))⁻¹ • q A := by
    obtain ⟨-, hxw⟩ := h.markWeight_spec hx
    have hS : (markWeight B τ C q x).support = {A} :=
      Finset.eq_singleton_iff_unique_mem.2 ⟨hA, hsupp⟩
    have hone : markWeight B τ C q x A = 1 := by
      have := hw.sum_eq
      rwa [hS, Finset.sum_singleton] at this
    rw [← hxw, markSum, Finsupp.sum, hS, Finset.sum_singleton, hone, one_smul]
  exact hAi (hl' ▸ hxq ▸ (h.labelSpace.finite_labels hxf).1)

/-- **Adding weight at a label of the support** moves a point along the ray. -/
theorem rayPoint_spec (hx : x ∈ C) {c : ℝ}
    (hA : A ∈ (markWeight B τ C q x).support) (hc : 0 ≤ markWeight B τ C q x A + c)
    (hc1 : 0 < 1 + c) :
    rayPoint B τ C q A c x ∈ C ∧
      (markWeight B τ C q (rayPoint B τ C q A c x)).support ⊆ (markWeight B τ C q x).support ∧
      ∀ A', markWeight B τ C q (rayPoint B τ C q A c x) A' =
        (markWeight B τ C q x A' + if A' = A then c else 0) / (1 + c) := by
  obtain ⟨hw, hwx⟩ := h.markWeight_spec hx
  have hT := (h.exists_chainWeight hw).1
  set w := markWeight B τ C q x
  let w' : Set G →₀ ℝ := (1 + c)⁻¹ • (w + Finsupp.single A c)
  have hval : ∀ A', w' A' = (w A' + if A' = A then c else 0) / (1 + c) := fun A' => by
    simp [w', Finsupp.single_apply, eq_comm, div_eq_inv_mul, mul_add]
  have hsub : w'.support ⊆ w.support := fun A' hA' => by
    by_contra hn
    refine Finsupp.mem_support_iff.1 hA' ?_
    rw [hval, Finsupp.notMem_support_iff.1 hn, if_neg fun he : A' = A => hn (he ▸ hA)]
    simp
  have hw' : IsLabelWeight (labels B '' C) w' := by
    refine ⟨fun A' => ?_, (Finset.coe_subset.2 hsub).trans hw.support_subset,
      hw.isChain.mono (Finset.coe_subset.2 hsub), ?_⟩
    · rw [hval]
      refine div_nonneg ?_ hc1.le
      split_ifs with he
      · exact he ▸ hc
      · simpa using hw.nonneg A'
    · rw [Finset.sum_subset hsub fun A' _ hA' => Finsupp.notMem_support_iff.1 hA']
      simp only [hval]
      rw [← Finset.sum_div, Finset.sum_add_distrib, hw.sum_eq, Finset.sum_ite_eq', if_pos hA,
        div_self hc1.ne']
  have hsum : markSum q w' = (1 + c)⁻¹ • (τ (markSum q w) • x + c • q A) := by
    have hxT : τ (markSum q w) • x = markSum q w := by
      conv_lhs => rw [← hwx]
      rw [smul_smul, mul_inv_cancel₀ hT.ne', one_smul]
    have hlin : ∀ v : Set G →₀ ℝ, markSum q v = Finsupp.linearCombination ℝ q v := fun v =>
      (Finsupp.linearCombination_apply ℝ v).symm
    rw [hxT, hlin, hlin, map_smul, map_add, Finsupp.linearCombination_single]
  have hpt : rayPoint B τ C q A c x = (τ (markSum q w'))⁻¹ • markSum q w' := by
    rw [hsum, rayPoint, map_smul, smul_eq_mul, smul_smul, mul_inv_rev, inv_inv]
    congr 1
    rw [mul_assoc, mul_inv_cancel₀ hc1.ne', mul_one]
  rw [hpt, h.markWeight_eq hw']
  exact ⟨(h.mem_of_weight hw').1, hsub, hval⟩

omit h [Group G] in
/-- The weight of the shifted bare label. -/
theorem starWeight_of_weights {y : V} {c : ℝ} (hc1 : 0 < 1 + c)
    (hsub : (markWeight B τ C q y).support ⊆ (markWeight B τ C q x).support)
    (hval : ∀ A', markWeight B τ C q y A' =
      (markWeight B τ C q x A' + if A' = A then c else 0) / (1 + c)) :
    outerBound (markWeight B τ C q y).support (markWeight B τ C q y) {A} =
      outerBound (markWeight B τ C q x).support (markWeight B τ C q x) {A} / (1 + c) := by
  refine le_antisymm ((Finset.fold_max_le _).2
    ⟨div_nonneg outerBound_nonneg hc1.le, fun A' hA' => ?_⟩) ?_
  · rw [Finset.mem_sdiff, Finset.mem_singleton] at hA'
    rw [hval, if_neg hA'.2, add_zero]
    exact div_le_div_of_nonneg_right
      (le_outerBound (hsub hA'.1) (Finset.notMem_singleton.2 hA'.2)) hc1.le
  · rw [div_le_iff₀ hc1]
    refine (Finset.fold_max_le _).2 ⟨mul_nonneg outerBound_nonneg hc1.le, fun A' hA' => ?_⟩
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hA'
    have hne : markWeight B τ C q y A' * (1 + c) = markWeight B τ C q x A' := by
      rw [hval, if_neg hA'.2, add_zero, div_mul_cancel₀ _ hc1.ne']
    rcases eq_or_ne (markWeight B τ C q y A') 0 with h0 | h0
    · rw [← hne, h0, zero_mul]
      exact mul_nonneg outerBound_nonneg hc1.le
    · rw [← hne]
      exact mul_le_mul_of_nonneg_right (le_outerBound (Finsupp.mem_support_iff.2 h0)
        (Finset.notMem_singleton.2 hA'.2)) hc1.le

/-- **The flow**: in the star of a cusp every height is taken on the ray, in the cone. -/
theorem flowPoint_spec (hAi : A.Infinite) (hx : x ∈ C)
    (hxf : x ∈ future) (hb : 0 < starWeight B τ C q A x) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    flowPoint B τ C q A β x ∈ C ∧ flowPoint B τ C q A β x ∈ future ∧
      starWeight B τ C q A (flowPoint B τ C q A β x) = β := by
  have hA' := mem_support_of_starWeight_pos hb
  set w := markWeight B τ C q x with hw_def
  set M := outerBound w.support w {A} with hM_def
  have hlt := h.weight_lt_one hx hxf hAi
  have hM : 0 ≤ M := outerBound_nonneg
  have hβ' : 0 < 1 - β := by linarith [hβ.2]
  set c := flowShift B τ C q A β x with hc_def
  have hc : c * (1 - β) = β - w A + M := div_mul_cancel₀ _ hβ'.ne'
  have h1c : 0 < 1 + c := pos_of_mul_pos_left (b := 1 - β) (by nlinarith) hβ'.le
  have hwc : 0 < w A + c := pos_of_mul_pos_left (b := 1 - β) (by
    nlinarith [mul_pos hβ.1 (show 0 < 1 - w A by linarith)]) hβ'.le
  obtain ⟨hmem, hsub, hval⟩ := h.rayPoint_spec hx hA' hwc.le h1c
  have hne : markWeight B τ C q (flowPoint B τ C q A β x) A ≠ 1 := by
    rw [flowPoint, hval, if_pos rfl]
    intro h1
    rw [div_eq_one_iff_eq h1c.ne'] at h1
    linarith
  refine ⟨hmem, ?_, ?_⟩
  · by_contra hnf
    have hS := h.support_eq_of_notMem_future hmem hnf
    have hsum := (h.markWeight_spec hmem).1.sum_eq
    rw [hS, Finset.sum_singleton] at hsum
    have hAmem : A ∈ (markWeight B τ C q (rayPoint B τ C q A c x)).support := by
      rw [Finsupp.mem_support_iff, hval, if_pos rfl]
      exact (div_pos hwc h1c).ne'
    rw [hS, Finset.mem_singleton] at hAmem
    exact hne ((congrArg (markWeight B τ C q (rayPoint B τ C q A c x)) hAmem).trans hsum)
  · rw [starWeight_eq, flowPoint, ← hc_def, starWeight_of_weights h1c hsub hval, hval,
      if_pos rfl, ← sub_div]
    rw [show (w A + c - M) / (1 + c) = β by rw [div_eq_iff h1c.ne']; linarith [hc]]
    exact max_eq_right hβ.1.le

/-- The height of the point itself needs no flow. -/
theorem flowPoint_starWeight (hx : x ∈ C) (hb : 0 < starWeight B τ C q A x) :
    flowPoint B τ C q A (starWeight B τ C q A x) x = x := by
  obtain ⟨hw, -⟩ := h.markWeight_spec hx
  have hT := (h.exists_chainWeight hw).1
  have hb' : starWeight B τ C q A x = markWeight B τ C q x A -
      outerBound (markWeight B τ C q x).support (markWeight B τ C q x) {A} := by
    rw [starWeight_eq] at hb ⊢
    exact max_eq_right (le_of_lt (by
      by_contra hle
      rw [max_eq_left (not_lt.1 hle)] at hb
      exact lt_irrefl 0 hb))
  rw [flowPoint, flowShift, show starWeight B τ C q A x - markWeight B τ C q x A +
    outerBound (markWeight B τ C q x).support (markWeight B τ C q x) {A} = 0 by linarith,
    zero_div, rayPoint, zero_smul, add_zero, map_smul, smul_eq_mul, h.time_eq x hx, mul_one,
    smul_smul, inv_mul_cancel₀ hT.ne', one_smul]

/-- **The flow composes.** -/
theorem flowPoint_flowPoint (hAi : A.Infinite) (hx : x ∈ C) (hxf : x ∈ future)
    (hb : 0 < starWeight B τ C q A x) {β β' : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hβ' : β' ∈ Ioo (0 : ℝ) 1) :
    flowPoint B τ C q A β' (flowPoint B τ C q A β x) = flowPoint B τ C q A β' x := by
  obtain ⟨hy, hyf, hyb⟩ := h.flowPoint_spec hAi hx hxf hb hβ
  set y := flowPoint B τ C q A β x with hy_def
  have hA' := mem_support_of_starWeight_pos hb
  set w := markWeight B τ C q x with hw_def
  set M := outerBound w.support w {A} with hM_def
  have hlt := h.weight_lt_one hx hxf hAi
  have hM : 0 ≤ M := outerBound_nonneg
  have hpos : ∀ γ ∈ Ioo (0 : ℝ) 1, flowShift B τ C q A γ x * (1 - γ) = γ - w A + M ∧
      0 < 1 + flowShift B τ C q A γ x ∧ 0 < w A + flowShift B τ C q A γ x := by
    intro γ hγ
    have hγ' : 0 < 1 - γ := by linarith [hγ.2]
    have hcγ : flowShift B τ C q A γ x * (1 - γ) = γ - w A + M := div_mul_cancel₀ _ hγ'.ne'
    exact ⟨hcγ, pos_of_mul_pos_left (b := 1 - γ) (by nlinarith) hγ'.le,
      pos_of_mul_pos_left (b := 1 - γ) (by
        nlinarith [mul_pos hγ.1 (show 0 < 1 - w A by linarith)]) hγ'.le⟩
  obtain ⟨hc, h1c, hwc⟩ := hpos β hβ
  obtain ⟨hc', h1c', hwc'⟩ := hpos β' hβ'
  obtain ⟨-, hsub, hval⟩ := h.rayPoint_spec hx hA' hwc.le h1c
  obtain ⟨hz, hzsub, hzval⟩ := h.rayPoint_spec hx hA' hwc'.le h1c'
  obtain ⟨hcy, h1cy, hwcy⟩ : (flowShift B τ C q A β' y) * (1 - β') =
      β' - markWeight B τ C q y A +
        outerBound (markWeight B τ C q y).support (markWeight B τ C q y) {A} ∧
      0 < 1 + flowShift B τ C q A β' y ∧
      0 < markWeight B τ C q y A + flowShift B τ C q A β' y := by
    have hγ' : 0 < 1 - β' := by linarith [hβ'.2]
    have hlt' := h.weight_lt_one hy hyf hAi
    have hMy : 0 ≤ outerBound (markWeight B τ C q y).support (markWeight B τ C q y) {A} :=
      outerBound_nonneg
    have hcγ : flowShift B τ C q A β' y * (1 - β') = β' - markWeight B τ C q y A +
        outerBound (markWeight B τ C q y).support (markWeight B τ C q y) {A} :=
      div_mul_cancel₀ _ hγ'.ne'
    exact ⟨hcγ, pos_of_mul_pos_left (b := 1 - β') (by nlinarith) hγ'.le,
      pos_of_mul_pos_left (b := 1 - β') (by
        nlinarith [mul_pos hβ'.1 (show 0 < 1 - markWeight B τ C q y A by linarith)]) hγ'.le⟩
  obtain ⟨hz', -, hzval'⟩ := h.rayPoint_spec hy
    (mem_support_of_starWeight_pos (by rw [hyb]; exact hβ.1)) hwcy.le h1cy
  set c := flowShift B τ C q A β x with hc_def
  set c' := flowShift B τ C q A β' x with hc'_def
  set e := flowShift B τ C q A β' y with he_def
  have hyv : ∀ A', markWeight B τ C q y A' = (w A' + if A' = A then c else 0) / (1 + c) := hval
  have hysub : (markWeight B τ C q y).support ⊆ w.support := hsub
  rw [starWeight_of_weights h1c hysub hyv, hyv, if_pos rfl] at hcy
  have he : e * (1 + c) = c' - c := by
    have h2 : e * (1 + c) * (1 - β') = (c' - c) * (1 - β') := by
      field_simp at hcy
      linear_combination hcy - hc'
    exact mul_right_cancel₀ (by linarith [hβ'.2] : (1 - β') ≠ 0) h2
  have hweights : markWeight B τ C q (rayPoint B τ C q A e y) =
      markWeight B τ C q (rayPoint B τ C q A c' x) := by
    refine Finsupp.ext fun A' => ?_
    rw [hzval', hzval, hyv]
    have h3 : (1 + c) * (1 + e) = 1 + c' := by linear_combination he
    rw [div_add' _ _ _ h1c.ne', div_div, h3]
    congr 1
    split_ifs
    · linear_combination he
    · ring
  have hrec : ∀ {z}, z ∈ C → z = (τ (markSum q (markWeight B τ C q z)))⁻¹ •
      markSum q (markWeight B τ C q z) := fun hz => (h.markWeight_spec hz).2.symm
  show rayPoint B τ C q A e y = rayPoint B τ C q A c' x
  rw [hrec hz', hrec hz, hweights]

/-- The weight at `A` and its competitors are continuous on a closed cell. -/
theorem continuousOn_outerBound (g : G) :
    ContinuousOn (fun y => outerBound (markWeight B τ C q y).support (markWeight B τ C q y) {A})
      {y ∈ C | g ∈ labels B y} := by
  set S := (h.finite_labels_mem g).toFinset
  have heq : ∀ y ∈ {y ∈ C | g ∈ labels B y},
      outerBound (markWeight B τ C q y).support (markWeight B τ C q y) {A} =
        outerBound S (markWeight B τ C q y) {A} := fun y hy => by
    refine le_antisymm ((Finset.fold_max_le _).2 ⟨outerBound_nonneg, fun a ha => ?_⟩)
      ((Finset.fold_max_le _).2 ⟨outerBound_nonneg, fun a ha => ?_⟩)
    · rw [Finset.mem_sdiff] at ha
      exact le_outerBound (h.support_subset_of_mem_labels hy.1 hy.2 ha.1) ha.2
    · rw [Finset.mem_sdiff] at ha
      by_cases haw : a ∈ (markWeight B τ C q y).support
      · exact le_outerBound haw ha.2
      · exact (Finsupp.notMem_support_iff.1 haw).le.trans outerBound_nonneg
  refine ContinuousOn.congr ?_ heq
  have hw := (h.continuousOn_markWeight_cell g).1
  unfold outerBound
  induction S \ {A} using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert b s hb ih =>
    simp only [Finset.fold_insert hb]
    exact continuous_max.comp_continuousOn ((hw b).prodMk ih)

/-- The weight of a bare label is continuous on a closed cell. -/
theorem continuousOn_starWeight_cell (g : G) :
    ContinuousOn (starWeight B τ C q A) {y ∈ C | g ∈ labels B y} := by
  refine ContinuousOn.congr (f := fun y => max 0 (markWeight B τ C q y A -
    outerBound (markWeight B τ C q y).support (markWeight B τ C q y) {A})) ?_
    fun y _ => starWeight_eq A y
  exact continuous_max.comp_continuousOn (continuousOn_const.prodMk
    (((h.continuousOn_markWeight_cell g).1 A).sub (h.continuousOn_outerBound g)))

/-- The weight of a bare label is continuous on the cone. -/
theorem continuousOn_starWeight : ContinuousOn (starWeight B τ C q A) {y ∈ C | y ∈ future} :=
  h.continuousOn_of_cells fun g => h.continuousOn_starWeight_cell g

/-- The combination that the flow normalises has positive time. -/
theorem flowPoint_time_ne (hAi : A.Infinite) (hx : x ∈ C) (hxf : x ∈ future)
    (hb : 0 < starWeight B τ C q A x) {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) :
    τ (τ (markSum q (markWeight B τ C q x)) • x + flowShift B τ C q A β x • q A) ≠ 0 := by
  intro h0
  obtain ⟨hmem, -, -⟩ := h.flowPoint_spec hAi hx hxf hb hβ
  have := h.time_eq _ hmem
  rw [flowPoint, rayPoint, map_smul, h0] at this
  simp at this

/-- **The flow is continuous**, jointly in the height. -/
theorem continuousOn_flowPoint (hAi : A.Infinite) :
    ContinuousOn (fun p : V × ℝ => flowPoint B τ C q A p.2 p.1)
      ({y | (y ∈ C ∧ y ∈ future) ∧ 0 < starWeight B τ C q A y} ×ˢ Ioo (0 : ℝ) 1) := by
  set D := {y | (y ∈ C ∧ y ∈ future) ∧ 0 < starWeight B τ C q A y}
  have hsub : ∀ {f : V → ℝ}, (∀ g, ContinuousOn f {y ∈ C | g ∈ labels B y}) →
      ContinuousOn (fun p : V × ℝ => f p.1) (D ×ˢ Ioo (0 : ℝ) 1) := fun hf =>
    (h.continuousOn_of_cells hf).comp continuousOn_fst fun p hp => hp.1.1
  have hT := hsub fun g => (h.continuousOn_markWeight_cell g).2
  have hw := hsub fun g => (h.continuousOn_markWeight_cell g).1 A
  have hM := hsub fun g => h.continuousOn_outerBound (A := A) g
  have hc : ContinuousOn (fun p : V × ℝ => flowShift B τ C q A p.2 p.1)
      (D ×ˢ Ioo (0 : ℝ) 1) :=
    ((continuousOn_snd.sub hw).add hM).div (continuousOn_const.sub continuousOn_snd)
      fun p hp => sub_ne_zero.2 hp.2.2.ne'
  have hv := (hT.smul continuousOn_fst).add (hc.smul (continuousOn_const (c := q A)))
  refine (ContinuousOn.inv₀ (τ.continuous.comp_continuousOn hv) fun p hp => ?_).smul hv
  exact h.flowPoint_time_ne hAi hp.1.1.1 hp.1.1.2 hp.1.2 hp.2

/-- The retraction flows down the cusp above one half. -/
theorem truncateRetraction_eq (hx : x ∈ C) (hA : A ∈ labels B '' C) (hAi : A.Infinite)
    (hb : 1 / 2 ≤ starWeight B τ C q A x) :
    truncateRetraction B τ C q x = flowPoint B τ C q A (1 / 2) x := by
  have hpos : 0 < starWeight B τ C q A x := lt_of_lt_of_le (by norm_num) hb
  rw [truncateRetraction]
  split_ifs with hex
  · obtain ⟨hA', hAi', hb'⟩ := hex.choose_spec
    rw [h.eq_of_starWeight_pos hx hA hAi hAi' hpos ((by norm_num : (0 : ℝ) < 1 / 2).trans hb')]
  · simp only [not_exists, not_and, not_lt] at hex
    rw [← le_antisymm (hex A hA hAi) hb, h.flowPoint_starWeight hx hpos]

/-- The truncated region stays. -/
theorem truncateRetraction_of_mem (hx : x ∈ truncatedRegion B τ C q) :
    truncateRetraction B τ C q x = x := by
  rw [truncateRetraction, dif_neg]
  rintro ⟨A, hA, hAi, hb⟩
  linarith [(h.mem_truncatedRegion_iff hx.1).1 hx A hA hAi]

/-- **The retraction lands in the truncated region.** -/
theorem truncateRetraction_mem (hx : x ∈ C) (hxf : x ∈ future) :
    truncateRetraction B τ C q x ∈ truncatedRegion B τ C q := by
  by_cases hex : ∃ A ∈ labels B '' C, A.Infinite ∧ 1 / 2 < starWeight B τ C q A x
  · obtain ⟨A, hA, hAi, hb⟩ := hex
    rw [h.truncateRetraction_eq hx hA hAi hb.le]
    obtain ⟨hy, -, hyb⟩ := h.flowPoint_spec hAi hx hxf ((by norm_num : (0 : ℝ) < 1 / 2).trans hb)
      (β := 1 / 2) ⟨by norm_num, by norm_num⟩
    refine (h.mem_truncatedRegion_iff hy).2 fun A' hA' hAi' => ?_
    by_contra hlt
    obtain rfl := h.eq_of_starWeight_pos hy hA hAi hAi' (by rw [hyb]; norm_num)
      ((by norm_num : (0 : ℝ) < 1 / 2).trans (not_le.1 hlt))
    exact hlt hyb.le
  · have hR : x ∈ truncatedRegion B τ C q := (h.mem_truncatedRegion_iff hx).2 fun A hA hAi =>
      not_lt.1 fun hlt => hex ⟨A, hA, hAi, hlt⟩
    rwa [h.truncateRetraction_of_mem hR]

/-- **The retraction is continuous on the cone.** -/
theorem continuousOn_truncateRetraction :
    ContinuousOn (truncateRetraction B τ C q) {y ∈ C | y ∈ future} := by
  rintro x ⟨hx, hxf⟩
  obtain ⟨hfin, hne⟩ := h.labelSpace.finite_labels hxf
  set S := {y ∈ C | y ∈ future}
  have hnhds : ∀ᶠ y in 𝓝[S] x, labels B y ⊆ labels B x :=
    nhdsWithin_le_nhds (h.labelSpace.eventually_labels_subset hxf)
  set K : Set (Set G) := {A | A.Infinite ∧ ∃ g ∈ labels B x, A ∈ labels B '' C ∧ g ∈ A}
  have hK : K.Finite := (hfin.biUnion fun g _ => h.finite_labels_mem g).subset
    fun A ⟨_, g, hg, hA⟩ => mem_biUnion hg hA
  -- near the point only these cusp labels weigh
  have hclose : ∀ᶠ y in 𝓝[S] x, ∀ A ∈ labels B '' C, A.Infinite →
      0 < starWeight B τ C q A y → A ∈ K := by
    filter_upwards [hnhds, self_mem_nhdsWithin] with y hy hyS A hA hAi hb
    obtain ⟨g, hg⟩ := (h.labelSpace.finite_labels hyS.2).2
    exact ⟨hAi, g, hy hg, hA, h.labels_subset hyS.1 (mem_support_of_starWeight_pos hb) hg⟩
  by_cases hbig : ∃ A ∈ labels B '' C, A.Infinite ∧ 1 / 2 ≤ starWeight B τ C q A x
  · obtain ⟨A, hA, hAi, hb⟩ := hbig
    have hpos : 0 < starWeight B τ C q A x := lt_of_lt_of_le (by norm_num) hb
    have hposev : ∀ᶠ y in 𝓝[S] x, 0 < starWeight B τ C q A y :=
      (h.continuousOn_starWeight x ⟨hx, hxf⟩).eventually (lt_mem_nhds hpos)
    have hflow : ContinuousWithinAt (flowPoint B τ C q A (1 / 2)) S x := by
      have hc := (h.continuousOn_flowPoint hAi (x, 1 / 2)
        ⟨⟨⟨hx, hxf⟩, hpos⟩, by norm_num, by norm_num⟩).comp
        (f := fun y => (y, (1 / 2 : ℝ)))
        (s := {y | (y ∈ C ∧ y ∈ future) ∧ 0 < starWeight B τ C q A y})
        (continuous_id.prodMk continuous_const).continuousWithinAt
        fun y hy => ⟨hy, by norm_num, by norm_num⟩
      refine hc.mono_of_mem_nhdsWithin ?_
      filter_upwards [hposev, self_mem_nhdsWithin] with y hy hyS using ⟨hyS, hy⟩
    set T := {y ∈ S | starWeight B τ C q A y ≤ 1 / 2}
    have hR : ∀ y ∈ S, 0 < starWeight B τ C q A y → truncateRetraction B τ C q y =
        if starWeight B τ C q A y ≤ 1 / 2 then y else flowPoint B τ C q A (1 / 2) y := by
      intro y hy hby
      split_ifs with hle
      · refine h.truncateRetraction_of_mem ((h.mem_truncatedRegion_iff hy.1).2
          fun A' hA' hAi' => ?_)
        by_contra hlt
        obtain rfl := h.eq_of_starWeight_pos hy.1 hA hAi hAi' hby
          ((by norm_num : (0 : ℝ) < 1 / 2).trans (not_le.1 hlt))
        exact hlt hle
      · exact h.truncateRetraction_eq hy.1 hA hAi (not_le.1 hle).le
    refine ContinuousWithinAt.congr_of_eventuallyEq
      (f := fun y => if starWeight B τ C q A y ≤ 1 / 2 then y
        else flowPoint B τ C q A (1 / 2) y) ?_ ?_ (hR x ⟨hx, hxf⟩ hpos)
    · rcases hb.eq_or_lt with heq | hlt
      · have hfx : flowPoint B τ C q A (1 / 2) x = x := heq ▸ h.flowPoint_starWeight hx hpos
        rw [ContinuousWithinAt, if_pos heq.ge]
        exact Tendsto.if (continuousWithinAt_id.mono_left inf_le_left)
          ((hfx ▸ hflow.tendsto :).mono_left inf_le_left)
      · refine hflow.congr_of_eventuallyEq ?_ (if_neg (not_le.2 hlt))
        filter_upwards [(h.continuousOn_starWeight x ⟨hx, hxf⟩).eventually (lt_mem_nhds hlt)]
          with y hy using if_neg (not_le.2 hy)
    · filter_upwards [hposev, self_mem_nhdsWithin] with y hy hyS using hR y hyS hy
  · simp only [not_exists, not_and, not_le] at hbig
    have hlt : ∀ᶠ y in 𝓝[S] x, ∀ A ∈ K, starWeight B τ C q A y < 1 / 2 :=
      (eventually_all_finite hK).2 fun A ⟨hAi, _, _, hA, _⟩ =>
        (h.continuousOn_starWeight x ⟨hx, hxf⟩).eventually (gt_mem_nhds (hbig A hA hAi))
    have hxR : x ∈ truncatedRegion B τ C q :=
      (h.mem_truncatedRegion_iff hx).2 fun A hA hAi => (hbig A hA hAi).le
    refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (h.truncateRetraction_of_mem hxR)
    filter_upwards [hlt, hclose, self_mem_nhdsWithin] with y hy hyK hyS
    refine h.truncateRetraction_of_mem ((h.mem_truncatedRegion_iff hyS.1).2 fun A hA hAi => ?_)
    rcases (starWeight_nonneg A y).eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · exact (hy A (hyK A hA hAi h0)).le

/-- The weight of a bare label moves with the group. -/
theorem starWeight_act (g : G) (hx : x ∈ C) :
    starWeight B τ C q (g • A) (actOnSlice ρ τ g x) = starWeight B τ C q A x := by
  obtain ⟨-, hw⟩ := h.markWeight_act hx g
  have hinj : Function.Injective fun D : Set G => g • D := MulAction.injective g
  rw [starWeight_eq, starWeight_eq, hw, Finsupp.mapDomain_apply hinj,
    Finsupp.mapDomain_support_of_injective hinj]
  congr 2
  rw [outerBound, outerBound, ← Finset.image_singleton (fun D : Set G => g • D),
    ← Finset.image_sdiff _ _ hinj, Finset.fold_image fun _ _ _ _ h => hinj h]
  exact Finset.fold_congr fun D _ => Finsupp.mapDomain_apply hinj _ D

end IsDeveloped

end LowDimensionalTopology.Tower
