/-
Weights of developed points on chains of labels.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ChainCoordinates
import Canon.Lemmas.LowDimensionalTopology.Tower.Labels
import Canon.Lemmas.LowDimensionalTopology.Tower.ModelPoint
import Mathlib.Algebra.BigOperators.Field

/-!
# The developed map onto the complex of orbits

The vectors of time one of a cone, with the cusps, are cut by their labels into cells with a mark
each, and the marks move linearly with the group.  So a point is in one way a positive multiple of
a combination, of weights with sum one, of the marks of a chain of labels; these weights move with
the group, and their point of the complex of orbits is the developed map.  It is continuous on the
cone, its fibres are the orbits and it is onto.

## Main definitions

* `LowDimensionalTopology.Tower.IsDeveloped`, `LowDimensionalTopology.Tower.markWeight`,
  `LowDimensionalTopology.Tower.developedPoint`, `LowDimensionalTopology.Tower.actOnSlice`.

## Main results

* `LowDimensionalTopology.Tower.IsDeveloped.developedPoint_eq_iff`,
  `LowDimensionalTopology.Tower.IsDeveloped.exists_developedPoint_eq`,
  `LowDimensionalTopology.Tower.IsDeveloped.continuousOn_developedPoint_cell`,
  `LowDimensionalTopology.Tower.IsDeveloped.continuousOn_developedPoint`.
-/

open Set Filter Pointwise
open scoped Classical Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vectors of time one `C` of a cone and its cusps, cut by their labels into cells with
marks, the marks moving linearly with the group and the closed cells of single elements compact. -/
structure IsDeveloped (ρ : G →* (V ≃L[ℝ] V)) (B : G → V →L[ℝ] ℝ) (τ : V →L[ℝ] ℝ)
    (future C : Set V) (q : Set G → V) : Prop where
  /-- The cone is a space of labels. -/
  labelSpace : IsLabelSpace ρ B τ future
  /-- The points have time one. -/
  time_eq : ∀ x ∈ C, τ x = 1
  /-- They contain the vectors of time one of the cone. -/
  mem_of_future : ∀ x ∈ future, τ x = 1 → x ∈ C
  /-- They lie in the closed cone. -/
  subset_closure : C ⊆ closure future
  /-- Outside the cone are cusps, with infinite labels. -/
  infinite_of_notMem : ∀ x ∈ C, x ∉ future → (labels B x).Infinite
  /-- The group keeps them. -/
  act_mem : ∀ g, ∀ x ∈ C, (τ (ρ g x))⁻¹ • ρ g x ∈ C
  /-- The labels make a family with finitely many up to translation. -/
  family : IsLabelFamily (labels B '' C)
  /-- The marks, brought to time one, mark the cells. -/
  labelling : IsCellLabelling C (fun x => OrderDual.toDual (labels B x))
    fun A => (τ (q (OrderDual.ofDual A)))⁻¹ • q (OrderDual.ofDual A)
  /-- The marks have positive time. -/
  mark_pos : ∀ A ∈ labels B '' C, 0 < τ (q A)
  /-- The marks move linearly. -/
  mark_map : ∀ g, ∀ A ∈ labels B '' C, q (g • A) = ρ g (q A)
  /-- The closed cell of an element is compact. -/
  isCompact_cell : ∀ g, IsCompact {x ∈ C | g ∈ labels B x}

variable {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V}
  {q : Set G → V}

/-- The action on the vectors of time one. -/
def actOnSlice (ρ : G →* (V ≃L[ℝ] V)) (τ : V →L[ℝ] ℝ) (g : G) (x : V) : V :=
  (τ (ρ g x))⁻¹ • ρ g x

/-- The linear combination of marks with given weights. -/
def markSum (q : Set G → V) (w : Set G →₀ ℝ) : V := w.sum fun A a => a • q A

/-- The weights of a point on a chain of labels: the point is the combination of marks with these
weights, brought to time one.  Outside `C` they are zero. -/
def markWeight (B : G → V →L[ℝ] ℝ) (τ : V →L[ℝ] ℝ) (C : Set V) (q : Set G → V) (x : V) :
    Set G →₀ ℝ :=
  if h : ∃ w, IsLabelWeight (labels B '' C) w ∧ (τ (markSum q w))⁻¹ • markSum q w = x then
    h.choose
  else 0

/-- The developed map. -/
def developedPoint (B : G → V →L[ℝ] ℝ) (τ : V →L[ℝ] ℝ) (C : Set V) (q : Set G → V) (x : V) :
    ChainOrbit (labels B '' C) → ℝ :=
  modelPoint (labels B '' C) (markWeight B τ C q x)

namespace IsDeveloped

variable (h : IsDeveloped ρ B τ future C q)
include h

/-- Weights of a point as weights of the cell labelling. -/
theorem exists_chainWeight {w : Set G →₀ ℝ} (hw : IsLabelWeight (labels B '' C) w) :
    0 < τ (markSum q w) ∧ ∃ u : (Set G)ᵒᵈ →₀ ℝ,
      IsChainWeight C (fun x => OrderDual.toDual (labels B x)) u ∧
      (∀ A, u (OrderDual.toDual A) = w A * τ (q A) / τ (markSum q w)) ∧
      (u.sum fun s a => a • (τ (q (OrderDual.ofDual s)))⁻¹ • q (OrderDual.ofDual s)) =
        (τ (markSum q w))⁻¹ • markSum q w := by
  have hpos : ∀ A ∈ w.support, 0 < w A * τ (q A) := fun A hA =>
    mul_pos ((hw.nonneg A).lt_of_ne' (Finsupp.mem_support_iff.1 hA))
      (h.mark_pos A (hw.support_subset hA))
  have hτ : τ (markSum q w) = ∑ A ∈ w.support, w A * τ (q A) := by
    simp [markSum, Finsupp.sum]
  have hne : w.support.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    exact zero_ne_one ((show ∑ A ∈ w.support, w A = 0 by rw [h0]; simp) ▸ hw.sum_eq)
  have hT : 0 < τ (markSum q w) := hτ ▸ Finset.sum_pos hpos hne
  let f : Set G → ℝ := fun A => w A * τ (q A) / τ (markSum q w)
  let u : (Set G)ᵒᵈ →₀ ℝ := Finsupp.onFinset (w.support.map OrderDual.toDual.toEmbedding)
    (fun s => f (OrderDual.ofDual s)) fun s hs => by
      refine Finset.mem_map.2 ⟨OrderDual.ofDual s, Finsupp.mem_support_iff.2 fun h0 => hs ?_, rfl⟩
      simp [f, h0]
  have husupp : u.support = w.support.map OrderDual.toDual.toEmbedding := by
    refine Finset.Subset.antisymm Finsupp.support_onFinset_subset fun s hs => ?_
    obtain ⟨A, hA, rfl⟩ := Finset.mem_map.1 hs
    exact Finsupp.mem_support_iff.2 (div_pos (hpos A hA) hT).ne'
  refine ⟨hT, u, ⟨fun s => ?_, ?_, ?_, ?_⟩, fun A => rfl, ?_⟩
  · show 0 ≤ f _
    by_cases hs : OrderDual.ofDual s ∈ w.support
    · exact (div_pos (hpos _ hs) hT).le
    · simp [f, Finsupp.notMem_support_iff.1 hs]
  · rw [Finsupp.sum, husupp, Finset.sum_map]
    show ∑ A ∈ w.support, f A = 1
    rw [← Finset.sum_div, ← hτ, div_self hT.ne']
  · rw [husupp, Finset.coe_map]
    rintro s ⟨A, hA, rfl⟩
    obtain ⟨x, hx, hxA⟩ := hw.support_subset hA
    exact ⟨x, hx, congrArg OrderDual.toDual hxA⟩
  · rw [husupp, Finset.coe_map]
    intro s hs s' hs' _
    obtain ⟨A, hA, rfl⟩ := hs
    obtain ⟨A', hA', rfl⟩ := hs'
    exact (hw.isChain.total hA hA').symm
  · rw [Finsupp.sum, husupp, Finset.sum_map, markSum, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    show f A • (τ (q A))⁻¹ • q A = (τ _)⁻¹ • w A • q A
    have := (h.mark_pos A (hw.support_subset hA)).ne'
    rw [smul_smul, smul_smul]
    congr 1
    simp only [f, markSum, Finsupp.sum]
    field_simp

/-- A combination of the marks of a chain is a point, with the least label of the chain. -/
theorem mem_of_weight {w : Set G →₀ ℝ} (hw : IsLabelWeight (labels B '' C) w) :
    (τ (markSum q w))⁻¹ • markSum q w ∈ C ∧
      ∀ A ∈ w.support, labels B ((τ (markSum q w))⁻¹ • markSum q w) ⊆ A := by
  obtain ⟨hT, u, hu, huv, hsum⟩ := h.exists_chainWeight hw
  obtain ⟨s, hs⟩ := hu.exists_isGreatest
  obtain ⟨hmem, hlabel⟩ := h.labelling.mem_of_isChainWeight hu hs
  rw [hsum] at hmem hlabel
  refine ⟨hmem, fun A hA => ?_⟩
  have hmemu : OrderDual.toDual A ∈ (u.support : Set (Set G)ᵒᵈ) := by
    rw [Finset.mem_coe, Finsupp.mem_support_iff, huv]
    exact div_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.1 hA)
      (h.mark_pos A (hw.support_subset hA)).ne') hT.ne'
  have := hs.2 hmemu
  rw [← hlabel] at this
  exact this

/-- **A point has one system of weights.** -/
theorem weight_unique {w w' : Set G →₀ ℝ} (hw : IsLabelWeight (labels B '' C) w)
    (hw' : IsLabelWeight (labels B '' C) w')
    (he : (τ (markSum q w))⁻¹ • markSum q w = (τ (markSum q w'))⁻¹ • markSum q w') : w = w' := by
  obtain ⟨hT, u, hu, huv, hsum⟩ := h.exists_chainWeight hw
  obtain ⟨hT', u', hu', huv', hsum'⟩ := h.exists_chainWeight hw'
  have huu : u = u' := h.labelling.weight_unique hu hu' (hsum.trans (he.trans hsum'.symm))
  have hprop : ∀ A, w A * τ (markSum q w') = w' A * τ (markSum q w) := by
    intro A
    by_cases hA : A ∈ labels B '' C
    · have := (h.mark_pos A hA).ne'
      have h2 := (huv A).symm.trans ((congrArg (fun v => v (OrderDual.toDual A)) huu).trans
        (huv' A))
      rw [div_eq_div_iff hT.ne' hT'.ne'] at h2
      exact mul_right_cancel₀ this (by linear_combination h2)
    · rw [Finsupp.notMem_support_iff.1 fun hm => hA (hw.support_subset hm),
        Finsupp.notMem_support_iff.1 fun hm => hA (hw'.support_subset hm), zero_mul, zero_mul]
  have hTT : τ (markSum q w') = τ (markSum q w) := by
    have hS : ∀ {v : Set G →₀ ℝ}, IsLabelWeight (labels B '' C) v →
        v.support ⊆ w.support ∪ w'.support → ∑ A ∈ w.support ∪ w'.support, v A = 1 :=
      fun {v} hv hsub => (Finset.sum_subset hsub fun A _ hA =>
        Finsupp.notMem_support_iff.1 hA).symm.trans hv.sum_eq
    have := Finset.sum_congr rfl fun A (_ : A ∈ w.support ∪ w'.support) => hprop A
    rwa [← Finset.sum_mul, ← Finset.sum_mul, hS hw Finset.subset_union_left,
      hS hw' Finset.subset_union_right, one_mul, one_mul] at this
  exact Finsupp.ext fun A => mul_right_cancel₀ hT'.ne' (by rw [hprop, hTT])

/-- Every point has weights. -/
theorem exists_weight {x : V} (hx : x ∈ C) :
    ∃ w, IsLabelWeight (labels B '' C) w ∧ (τ (markSum q w))⁻¹ • markSum q w = x := by
  obtain ⟨u, ⟨hu, hux⟩, -⟩ := h.labelling.existsUnique_weight hx
  have hsub : ∀ s ∈ u.support, OrderDual.ofDual s ∈ labels B '' C := fun s hs => by
    obtain ⟨y, hy, hys⟩ := hu.2.2.1 hs
    exact ⟨y, hy, congrArg OrderDual.ofDual hys⟩
  let S := ∑ s ∈ u.support, u s / τ (q (OrderDual.ofDual s))
  have hterm : ∀ s ∈ u.support, 0 < u s / τ (q (OrderDual.ofDual s)) := fun s hs =>
    div_pos ((hu.1 s).lt_of_ne' (Finsupp.mem_support_iff.1 hs)) (h.mark_pos _ (hsub s hs))
  have hS : 0 < S := Finset.sum_pos hterm hu.support_nonempty
  let w : Set G →₀ ℝ := Finsupp.onFinset (u.support.map OrderDual.ofDual.toEmbedding)
    (fun A => u (OrderDual.toDual A) / τ (q A) / S) fun A hA => by
      refine Finset.mem_map.2 ⟨OrderDual.toDual A,
        Finsupp.mem_support_iff.2 fun h0 => hA (by simp [h0]), rfl⟩
  have hwsupp : w.support = u.support.map OrderDual.ofDual.toEmbedding := by
    refine Finset.Subset.antisymm Finsupp.support_onFinset_subset fun A hA => ?_
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.1 hA
    exact Finsupp.mem_support_iff.2 (div_pos (hterm s hs) hS).ne'
  have hmark : markSum q w = S⁻¹ • x := by
    rw [← hux, markSum, Finsupp.sum, hwsupp, Finset.sum_map, Finsupp.sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    show (u s / τ (q (OrderDual.ofDual s)) / S) • q (OrderDual.ofDual s) = _
    rw [smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨w, ⟨fun A => ?_, ?_, ?_, ?_⟩, ?_⟩
  · show 0 ≤ u (OrderDual.toDual A) / τ (q A) / S
    by_cases hA : OrderDual.toDual A ∈ u.support
    · exact (div_pos (hterm _ hA) hS).le
    · simp [Finsupp.notMem_support_iff.1 hA]
  · rw [hwsupp, Finset.coe_map]
    rintro A ⟨s, hs, rfl⟩
    exact hsub s hs
  · rw [hwsupp, Finset.coe_map]
    intro A hA A' hA' _
    obtain ⟨s, hs, rfl⟩ := hA
    obtain ⟨s', hs', rfl⟩ := hA'
    exact (hu.2.2.2.total hs hs').symm
  · rw [hwsupp, Finset.sum_map]
    show ∑ s ∈ u.support, u s / τ (q (OrderDual.ofDual s)) / S = 1
    rw [← Finset.sum_div, div_self hS.ne']
  · rw [hmark, map_smul, smul_eq_mul, h.time_eq x hx, mul_one, inv_inv, smul_smul,
      mul_inv_cancel₀ hS.ne', one_smul]

/-- The weights of a point. -/
theorem markWeight_spec {x : V} (hx : x ∈ C) :
    IsLabelWeight (labels B '' C) (markWeight B τ C q x) ∧
      (τ (markSum q (markWeight B τ C q x)))⁻¹ • markSum q (markWeight B τ C q x) = x := by
  rw [markWeight, dif_pos (h.exists_weight hx)]
  exact (h.exists_weight hx).choose_spec

/-- The weights are on labels that contain the label of the point. -/
theorem labels_subset {x : V} (hx : x ∈ C) {A : Set G}
    (hA : A ∈ (markWeight B τ C q x).support) : labels B x ⊆ A := by
  have := (h.mem_of_weight (h.markWeight_spec hx).1).2 A hA
  rwa [(h.markWeight_spec hx).2] at this

/-- Weights of a point are its weights. -/
theorem markWeight_eq {w : Set G →₀ ℝ} (hw : IsLabelWeight (labels B '' C) w) :
    markWeight B τ C q ((τ (markSum q w))⁻¹ • markSum q w) = w :=
  h.weight_unique (h.markWeight_spec (h.mem_of_weight hw).1).1 hw
    (h.markWeight_spec (h.mem_of_weight hw).1).2

/-- Translated weights give the translated point. -/
theorem markWeight_act {x : V} (hx : x ∈ C) (g : G) :
    actOnSlice ρ τ g x ∈ C ∧ markWeight B τ C q (actOnSlice ρ τ g x) =
      (markWeight B τ C q x).mapDomain (g • ·) := by
  obtain ⟨hw, hwx⟩ := h.markWeight_spec hx
  set w := markWeight B τ C q x
  have hw' := hw.mapDomain h.family g
  have hsum : markSum q (w.mapDomain (g • ·)) = ρ g (markSum q w) := by
    rw [markSum, Finsupp.sum_mapDomain_index (h := fun (A : Set G) (a : ℝ) => a • q A)
      (fun A => zero_smul ℝ (q A)) (fun A a b => add_smul a b (q A)), markSum, Finsupp.sum,
      Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun A hA => by
      rw [h.mark_map g A (hw.support_subset hA), map_smul]
  have hpt : actOnSlice ρ τ g x =
      (τ (markSum q (w.mapDomain (g • ·))))⁻¹ • markSum q (w.mapDomain (g • ·)) := by
    have hT := (h.exists_chainWeight hw).1
    rw [actOnSlice, hsum, ← hwx, map_smul, map_smul, smul_eq_mul, smul_smul]
    congr 1
    field_simp
  exact ⟨h.act_mem g x hx, hpt ▸ h.markWeight_eq hw'⟩

/-- The developed map is invariant. -/
theorem developedPoint_act {x : V} (hx : x ∈ C) (g : G) :
    developedPoint B τ C q (actOnSlice ρ τ g x) = developedPoint B τ C q x := by
  rw [developedPoint, (h.markWeight_act hx g).2,
    h.family.modelPoint_mapDomain (h.markWeight_spec hx).1, developedPoint]

/-- **The fibres are the orbits.** -/
theorem developedPoint_eq_iff {x y : V} (hx : x ∈ C) (hy : y ∈ C) :
    developedPoint B τ C q x = developedPoint B τ C q y ↔ ∃ g, actOnSlice ρ τ g x = y := by
  refine ⟨fun he => ?_, fun ⟨g, hg⟩ => hg ▸ (h.developedPoint_act hx g).symm⟩
  obtain ⟨g, hg⟩ := h.family.exists_smul_of_modelPoint_eq (h.markWeight_spec hx).1
    (h.markWeight_spec hy).1 he
  obtain ⟨hmem, hw⟩ := h.markWeight_act hx g
  refine ⟨g, ?_⟩
  rw [← (h.markWeight_spec hmem).2, hw, ← hg, (h.markWeight_spec hy).2]

/-- **The developed map is onto.** -/
theorem exists_developedPoint_eq [Fintype (ChainOrbit (labels B '' C))]
    {y : ChainOrbit (labels B '' C) → ℝ}
    (hy : y ∈ (chainComplex (labels B '' C)).stdRealization) :
    ∃ x ∈ C, developedPoint B τ C q x = y := by
  obtain ⟨w, hw, rfl⟩ := exists_modelPoint_eq hy
  exact ⟨_, (h.mem_of_weight hw).1, by rw [developedPoint, h.markWeight_eq hw]⟩

/-- The labels that hold a given element are finitely many. -/
theorem finite_labels_mem (g : G) : {A ∈ labels B '' C | g ∈ A}.Finite := by
  refine (h.family.finite_one.image (g • ·)).subset fun A hA => ?_
  exact ⟨g⁻¹ • A, ⟨h.family.smul_mem _ A hA.1, by simpa [mem_smul_set_iff_inv_smul_mem] using hA.2⟩,
    smul_inv_smul g A⟩

/-- The weights of the points of a closed cell are on the labels of that element. -/
theorem support_subset_of_mem_labels {g : G} {x : V} (hx : x ∈ C) (hg : g ∈ labels B x) :
    (markWeight B τ C q x).support ⊆ (h.finite_labels_mem g).toFinset := fun _ hA =>
  (h.finite_labels_mem g).mem_toFinset.2
    ⟨(h.markWeight_spec hx).1.support_subset hA, h.labels_subset hx hA hg⟩

/-- The weights, and the time of the combination of the marks, are continuous on a closed cell. -/
theorem continuousOn_markWeight_cell (g : G) :
    (∀ A, ContinuousOn (fun x => markWeight B τ C q x A) {x ∈ C | g ∈ labels B x}) ∧
      ContinuousOn (fun x => τ (markSum q (markWeight B τ C q x)))
        {x ∈ C | g ∈ labels B x} := by
  set C' := {x ∈ C | g ∈ labels B x}
  have hl' : IsCellLabelling C' (fun x => OrderDual.toDual (labels B x))
      fun A => (τ (q (OrderDual.ofDual A)))⁻¹ • q (OrderDual.ofDual A) := by
    refine ⟨fun x hx => ?_, fun x hx y hy hle t ht => ?_, fun x hx hne => ?_, fun x hx => ?_⟩
    · obtain ⟨hm, hl⟩ := h.labelling.mark x hx.1
      exact ⟨⟨hm, (OrderDual.toDual.injective hl).symm ▸ hx.2⟩, hl⟩
    · obtain ⟨hm, hl⟩ := h.labelling.segment x hx.1 y hy.1 hle t ht
      exact ⟨⟨hm, (OrderDual.toDual.injective hl).symm ▸ hx.2⟩, hl⟩
    · obtain ⟨r, hr, hm, hl⟩ := h.labelling.exit x hx.1 hne
      exact ⟨r, hr, ⟨hm, hl.le hx.2⟩, hl⟩
    · exact (h.labelling.finite_below x hx.1).subset fun A ⟨⟨y, hy, hyA⟩, hA⟩ =>
        ⟨⟨y, hy.1, hyA⟩, hA⟩
  have hfin : ((fun x => OrderDual.toDual (labels B x)) '' C').Finite :=
    ((h.finite_labels_mem g).image OrderDual.toDual).subset fun A ⟨y, hy, hyA⟩ =>
      ⟨labels B y, ⟨mem_image_of_mem _ hy.1, hy.2⟩, hyA⟩
  let S := (h.finite_labels_mem g).toFinset
  -- the weights before normalising are given on the marks
  let f : Set G → V → ℝ := fun A x =>
    markWeight B τ C q x A / τ (markSum q (markWeight B τ C q x))
  have hf : ∀ A, ContinuousOn (f A) C' := by
    intro A
    refine IsCellLabelling.continuousOn (W := ℝ)
      (q := fun s => if OrderDual.ofDual s = A then (τ (q A))⁻¹ else 0) hl'
      (fun x hx u hu hux => ?_) hfin
    obtain ⟨hw, hwx⟩ := h.markWeight_spec hx.1
    obtain ⟨hT, u', hu', huv, hsum⟩ := h.exists_chainWeight hw
    have hu2 : IsChainWeight C (fun x => OrderDual.toDual (labels B x)) u :=
      ⟨hu.1, hu.2.1, fun s hs => image_mono (fun _ hy => hy.1) (hu.2.2.1 hs), hu.2.2.2⟩
    obtain rfl : u = u' := h.labelling.weight_unique hu2 hu' (hux.trans (hwx.symm.trans hsum.symm))
    have hval : f A x = u (OrderDual.toDual A) * (τ (q A))⁻¹ := by
      simp only [f, huv]
      by_cases hA : A ∈ labels B '' C
      · field_simp [(h.mark_pos A hA).ne']
      · simp [Finsupp.notMem_support_iff.1 fun hm => hA (hw.support_subset hm)]
    rw [hval, Finsupp.sum, Finset.sum_eq_single (OrderDual.toDual A)]
    · simp
    · intro s _ hs
      rw [if_neg fun he => hs (by rw [← he, OrderDual.toDual_ofDual]), smul_zero]
    · intro hs
      simp [Finsupp.notMem_support_iff.1 hs]
  have hsupp : ∀ x ∈ C', (markWeight B τ C q x).support ⊆ S := fun x hx =>
    h.support_subset_of_mem_labels hx.1 hx.2
  have hT : ∀ x ∈ C', 0 < τ (markSum q (markWeight B τ C q x)) := fun x hx =>
    (h.exists_chainWeight (h.markWeight_spec hx.1).1).1
  -- the weights are those of the marks, divided by their sum
  have hpos : ∀ x ∈ C', ∑ A' ∈ S, f A' x =
      (τ (markSum q (markWeight B τ C q x)))⁻¹ := by
    intro x hx
    obtain ⟨hw, -⟩ := h.markWeight_spec hx.1
    rw [← Finset.sum_div, ← Finset.sum_subset (hsupp x hx) fun A' _ hA' =>
      Finsupp.notMem_support_iff.1 hA', hw.sum_eq, one_div]
  have hsum : ContinuousOn (fun x => (∑ A' ∈ S, f A' x)⁻¹) C' :=
    (continuousOn_finsetSum S fun A' _ => hf A').inv₀ fun x hx => by
      rw [hpos x hx]
      exact inv_ne_zero (hT x hx).ne'
  have htime : ContinuousOn (fun x => τ (markSum q (markWeight B τ C q x))) C' :=
    hsum.congr fun x hx => by simp only; rw [hpos x hx, inv_inv]
  refine ⟨fun A => ((hf A).mul htime).congr fun x hx => ?_, htime⟩
  have := (hT x hx).ne'
  simp only [f, Pi.mul_apply]
  field_simp

/-- The developed map is continuous on a closed cell. -/
theorem continuousOn_developedPoint_cell (g : G) :
    ContinuousOn (developedPoint B τ C q) {x ∈ C | g ∈ labels B x} := by
  refine continuousOn_pi.2 fun v => ?_
  refine ContinuousOn.congr
    (f := fun x => ∑ c ∈ (h.finite_labels_mem g).toFinset.powerset,
      if ∃ d : LabelChain (labels B '' C), d.1 = c ∧ d.orbit = v then
        secondWeight (h.finite_labels_mem g).toFinset (markWeight B τ C q x) c else 0) ?_
    fun x hx => IsLabelWeight.modelPoint_eq_sum (h.support_subset_of_mem_labels hx.1 hx.2) v
  refine continuousOn_finsetSum _ fun c _ => ?_
  split_ifs
  · exact continuous_secondWeight.comp_continuousOn
      (continuousOn_pi.2 (h.continuousOn_markWeight_cell g).1)
  · exact continuousOn_const

/-- A map that is continuous on each closed cell is continuous on the cone. -/
theorem continuousOn_of_cells {W : Type*} [TopologicalSpace W] {f : V → W}
    (hf : ∀ g, ContinuousOn f {x ∈ C | g ∈ labels B x}) :
    ContinuousOn f {x ∈ C | x ∈ future} := by
  rintro x ⟨hx, hxf⟩
  obtain ⟨hfin, -⟩ := h.labelSpace.finite_labels hxf
  have hnhds : ∀ᶠ y in 𝓝[{x ∈ C | x ∈ future}] x, y ∈ ⋃ g ∈ labels B x,
      {y ∈ C | g ∈ labels B y} := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (h.labelSpace.eventually_labels_subset hxf)] with y hy hsub
    obtain ⟨g, hg⟩ := (h.labelSpace.finite_labels hy.2).2
    exact mem_biUnion (hsub hg) ⟨hy.1, hg⟩
  have hcont : ContinuousOn f (⋃ g ∈ labels B x, {y ∈ C | g ∈ labels B y}) := by
    have : Finite (labels B x) := hfin.to_subtype
    rw [biUnion_eq_iUnion]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun g => (h.isCompact_cell g.1).isClosed) fun g => hf g.1
  obtain ⟨g, hg⟩ := (h.labelSpace.finite_labels hxf).2
  exact (hcont x (mem_biUnion hg ⟨hx, hg⟩)).mono_of_mem_nhdsWithin hnhds

/-- **The developed map is continuous on the cone.** -/
theorem continuousOn_developedPoint :
    ContinuousOn (developedPoint B τ C q) {x ∈ C | x ∈ future} :=
  h.continuousOn_of_cells h.continuousOn_developedPoint_cell

end IsDeveloped

end LowDimensionalTopology.Tower
