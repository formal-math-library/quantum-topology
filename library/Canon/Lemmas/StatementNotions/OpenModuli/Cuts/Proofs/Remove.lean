/-
Removing an arc from a cut system.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Merge
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.ThinStrip

/-!
# Removing an arc

The middle arc of a strip between two different pieces of a surface can be removed from a finite
cut system: the two pieces and a thin part of the strip make one simply connected piece.

## Main results

* `StatementNotions.OpenModuli.Strip.exists_between_disjoint`
* `StatementNotions.OpenModuli.IsCutSystem.remove`
-/

open Set Topology TopologicalSpace Manifold
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [T2Space S]

theorem Strip.isClosed_range_arc (κ : Strip S) : IsClosed (range κ.arc.1) :=
  (isCompact_range κ.arc.1.continuous).isClosed

theorem isCompact_norm_mem_Icc {a b : ℝ} (ha : 1 < a) (hb : b < 8) :
    IsCompact {x : halfAnnulus | ‖x.1.1‖ ∈ Icc a b} := by
  have he : IsEmbedding fun x : halfAnnulus => x.1.1 := .comp .subtypeVal .subtypeVal
  rw [he.isCompact_iff]
  have himg : (fun x : halfAnnulus => x.1.1) '' {x | ‖x.1.1‖ ∈ Icc a b} =
      Metric.closedBall 0 b ∩ {x | 0 ≤ x 0 ∧ a ≤ ‖x‖} := by
    ext x
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_closedBall_zero_iff.2 hx.2, x.1.2, hx.1⟩
    · rintro ⟨hb', h0, ha'⟩
      have hb' := mem_closedBall_zero_iff.1 hb'
      exact ⟨⟨⟨x, h0⟩, ha.trans_le ha', hb'.trans_lt hb⟩, ⟨ha', hb'⟩, rfl⟩
  rw [himg]
  exact (isCompact_closedBall 0 b).inter_right
    ((isClosed_le continuous_const (PiLp.continuous_apply 2 _ 0)).and
      (isClosed_le continuous_const continuous_norm))

omit [T2Space S] in
/-- A thin part of a strip avoids a closed set that its middle arc avoids. -/
theorem Strip.exists_between_disjoint (κ : Strip S) {F : Set S} (hF : IsClosed F)
    (h : Disjoint (range κ.arc.1) F) :
    ∃ δ ∈ Ioc (0 : ℝ) 1, Disjoint (κ.toFun '' between (3 - δ) (3 + δ)) F := by
  have hK := (isCompact_norm_mem_Icc (a := 2) (b := 4) (by norm_num) (by norm_num)).inter_right
    (hF.preimage κ.isOpenEmbedding.continuous)
  obtain ⟨δ, hδ, hle⟩ := hK.exists_forall_le' (f := fun x => |‖x.1.1‖ - 3|) (a := 0)
    (by fun_prop) fun x hx => abs_pos.2 fun h0 => disjoint_left.1 h
      (κ.range_arc ▸ mem_image_of_mem _ (sub_eq_zero.1 h0)) hx.2
  refine ⟨min δ 1, ⟨lt_min hδ one_pos, min_le_right _ _⟩, ?_⟩
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hxF
  have h1 : |‖x.1.1‖ - 3| < min δ 1 := abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h2 := abs_lt.1 (h1.trans_le (min_le_right _ _))
  exact (hle x ⟨⟨by linarith [h2.1], by linarith [h2.2]⟩, hxF⟩).not_gt
    (h1.trans_le (min_le_left _ _))

variable {ι : Type*} [Finite ι]

/-- The middle arc of a strip between two different pieces can be removed from a cut system. -/
theorem IsCutSystem.remove {κ : ι → Strip S} (h : IsCutSystem κ) (i₀ : ι)
    (hne : ∀ δ > 0, ∃ x ∈ between (3 - δ) 3, ∃ y ∈ between 3 (3 + δ),
      connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ ((κ i₀).toFun x) ≠
        connectedComponentIn (⋃ i, range (κ i).arc.1)ᶜ ((κ i₀).toFun y)) :
    IsCutSystem fun i : {i // i ≠ i₀} => κ i where
  disjoint i j hij := h.disjoint (Subtype.coe_ne_coe.2 hij)
  simplyConnected x hx := by
    have : LocallyPathConnectedSpace S :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) S
    set U := (⋃ i, range (κ i).arc.1)ᶜ
    set F := ⋃ i : {i // i ≠ i₀}, range (κ i).arc.1
    have hU : IsOpen U := (isClosed_iUnion_of_finite fun i => (κ i).isClosed_range_arc).isOpen_compl
    obtain ⟨δ, hδ, hd⟩ := (κ i₀).exists_between_disjoint (F := F)
      (isClosed_iUnion_of_finite fun i => (κ i).isClosed_range_arc)
      (disjoint_iUnion_right.2 fun i => h.disjoint i.2.symm)
    set e := (κ i₀).toFun
    have he := (κ i₀).isOpenEmbedding
    set B := e '' between (3 - δ) (3 + δ)
    have hUF : ∀ y, y ∈ U ↔ y ∉ F ∧ y ∉ range (κ i₀).arc.1 := fun y => by
      simp only [U, F, mem_compl_iff, mem_iUnion, not_exists, Subtype.forall]
      exact ⟨fun hy => ⟨fun i _ => hy i, hy i₀⟩, fun hy i => by
        by_cases hi : i = i₀
        · exact hi ▸ hy.2
        · exact hy.1 i hi⟩
    have harc : ∀ y, e y ∈ range (κ i₀).arc.1 ↔ ‖y.1.1‖ = 3 := fun y => by
      rw [(κ i₀).range_arc, he.injective.mem_set_image]
      rfl
    have hcap : B ∩ U = e '' between (3 - δ) 3 ∪ e '' between 3 (3 + δ) := by
      rw [← image_union]
      ext w
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hw⟩
        have := (harc v).not.1 ((hUF _).1 hw).2
        exact mem_image_of_mem e ((lt_or_gt_of_ne this).imp (fun h => ⟨hv.1, h⟩)
          fun h => ⟨h, hv.2⟩)
      · rintro ⟨v, hv, rfl⟩
        have hvB : v ∈ between (3 - δ) (3 + δ) := hv.elim (fun h => ⟨h.1, by linarith [h.2, hδ.1]⟩)
          fun h => ⟨by linarith [h.1, hδ.1], h.2⟩
        exact ⟨mem_image_of_mem e hvB, (hUF _).2 ⟨disjoint_left.1 hd (mem_image_of_mem e hvB),
          (harc v).not.2 (hv.elim (fun h => h.2.ne) fun h => h.1.ne')⟩⟩
    have hUB : Fᶜ = U ∪ B := by
      ext w
      refine ⟨fun hw => ?_, fun hw => hw.elim (fun h => ((hUF w).1 h).1) fun h =>
        disjoint_left.1 hd h⟩
      by_cases hwa : w ∈ range (κ i₀).arc.1
      · rw [(κ i₀).range_arc] at hwa
        obtain ⟨v, hv, rfl⟩ := hwa
        have hv : ‖v.1.1‖ = 3 := hv
        exact .inr (mem_image_of_mem e ⟨by linarith [hδ.1], by linarith [hδ.1]⟩)
      · exact .inl ((hUF w).2 ⟨hw, hwa⟩)
    obtain ⟨y, hy, z, hz, hyz⟩ := hne δ hδ.1
    have hsc : ∀ {a b : ℝ}, 3 - δ ≤ a → a < b → b ≤ 3 + δ → IsSimplyConnected (e '' between a b) :=
      fun h1 h2 h3 => he.isEmbedding.isSimplyConnected_image.2
        (isSimplyConnected_between (by linarith [hδ.2]) h2 (by linarith [hδ.2]))
    have h3 := hδ.1
    rw [hUB]
    exact isSimplyConnected_component_union hU (fun w hw => h.simplyConnected w hw)
      (he.isOpenMap _ (isOpen_between _ _)) (hsc le_rfl (by linarith) le_rfl) hcap
      (hsc le_rfl (by linarith) (by linarith)).isPathConnected.isConnected.isPreconnected
      (hsc (by linarith) (by linarith) le_rfl).isPathConnected.isConnected.isPreconnected
      (mem_image_of_mem e hy) (mem_image_of_mem e hz) hyz (hUB ▸ hx)

end StatementNotions.OpenModuli
