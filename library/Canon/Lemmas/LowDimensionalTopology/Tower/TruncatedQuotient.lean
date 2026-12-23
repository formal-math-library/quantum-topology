/-
The truncated developed region covers the truncated complex of orbits.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.DevelopedWeights
import Mathlib.Topology.Covering.Quotient

/-!
# The truncated region covers the truncated complex

The truncated model is the part of the complex of orbits in which no cusp vertex weighs more than
one half.  The points developed into it form a closed region inside the cone, on which the group
acts freely and properly discontinuously, and the developed map presents the truncated model as
its quotient: it is a covering with the group as deck transformations, onto a compact space.

## Main definitions

* `LowDimensionalTopology.Tower.truncatedModel`, `LowDimensionalTopology.Tower.truncatedRegion`.

## Main results

* `LowDimensionalTopology.Tower.IsDeveloped.isCompact_truncatedModel`,
  `LowDimensionalTopology.Tower.IsDeveloped.isCoveringMap_developedPoint`,
  `LowDimensionalTopology.Tower.IsDeveloped.eq_one_of_act_eq`.
-/

open Set Filter Pointwise
open scoped Classical Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The part of the complex of orbits in which no cusp vertex weighs more than one half. -/
def truncatedModel (L : Set (Set G)) [Fintype (ChainOrbit L)] : Set (ChainOrbit L → ℝ) :=
  (chainComplex L).stdRealization ∩ {y | ∀ v, IsCuspVertex v → y v ≤ 1 / 2}

variable {ρ : G →* (V ≃L[ℝ] V)} {B : G → V →L[ℝ] ℝ} {τ : V →L[ℝ] ℝ} {future C : Set V}
  {q : Set G → V}

/-- The points developed into the truncated model. -/
def truncatedRegion (B : G → V →L[ℝ] ℝ) (τ : V →L[ℝ] ℝ) (C : Set V) (q : Set G → V) : Set V :=
  {x ∈ C | ∀ v, IsCuspVertex v → developedPoint B τ C q x v ≤ 1 / 2}

namespace IsDeveloped

variable (h : IsDeveloped ρ B τ future C q)
include h

/-- The only weight of a cusp is at its label, and it is one. -/
theorem developedPoint_cusp {x : V} (hx : x ∈ C) (hxf : x ∉ future) :
    ∃ v, IsCuspVertex v ∧ developedPoint B τ C q x v = 1 := by
  obtain ⟨hw, -⟩ := h.markWeight_spec hx
  have hinf := h.infinite_of_notMem x hx hxf
  set w := markWeight B τ C q x with hwdef
  have hsupp : ∀ A ∈ w.support, A = labels B x := fun A hA =>
    (h.family.eq_of_subset _ ⟨x, hx, rfl⟩ A (hw.support_subset hA) hinf
      (h.labels_subset hx hA)).symm
  have hne : w.support.Nonempty := by
    obtain ⟨A, hA, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hw.sum_eq.trans_ne one_ne_zero)
    exact ⟨A, hA⟩
  have hS : w.support = {labels B x} := by
    obtain ⟨A, hA⟩ := hne
    exact Finset.eq_singleton_iff_unique_mem.2 ⟨hsupp A hA ▸ hA, hsupp⟩
  let d := hw.part {labels B x} (by rw [hS]) (Finset.singleton_nonempty _)
  refine ⟨d.orbit, ⟨d, rfl, fun A hA => ?_⟩, ?_⟩
  · rw [Finset.mem_singleton.1 hA]
    exact hinf
  · have hone : w (labels B x) = 1 := by
      have := hw.sum_eq
      rwa [hS, Finset.sum_singleton] at this
    rw [developedPoint, ← hwdef, modelPoint, Finset.sum_eq_single {labels B x}]
    · rw [if_pos ⟨d, rfl, rfl⟩, hS, secondWeight, dif_pos (Finset.singleton_nonempty _),
        outerBound, Finset.sdiff_self, Finset.fold_empty, Finset.inf'_singleton, hone]
      norm_num
    · intro c hc hne'
      rw [hS, Finset.mem_powerset, Finset.subset_singleton_iff] at hc
      rw [hc.resolve_right hne']
      simp
    · intro hnot
      exact absurd (Finset.mem_powerset.2 (by rw [hS])) hnot

/-- The truncated region is inside the cone. -/
theorem mem_future_of_mem_truncatedRegion {x : V} (hx : x ∈ truncatedRegion B τ C q) :
    x ∈ future := by
  by_contra hxf
  obtain ⟨v, hv, h1⟩ := h.developedPoint_cusp hx.1 hxf
  linarith [hx.2 v hv]

/-- The group keeps the truncated region. -/
theorem act_mem_truncatedRegion (g : G) {x : V} (hx : x ∈ truncatedRegion B τ C q) :
    actOnSlice ρ τ g x ∈ truncatedRegion B τ C q :=
  ⟨(h.markWeight_act hx.1 g).1, fun v hv => by rw [h.developedPoint_act hx.1 g]; exact hx.2 v hv⟩

/-- The identity acts as the identity. -/
theorem act_one {x : V} (hx : x ∈ C) : actOnSlice ρ τ 1 x = x := by
  rw [actOnSlice, map_one]
  show (τ x)⁻¹ • x = x
  rw [h.time_eq x hx, inv_one, one_smul]

/-- The action is an action. -/
theorem act_mul {x : V} (hx : x ∈ C) (g g' : G) :
    actOnSlice ρ τ (g * g') x = actOnSlice ρ τ g (actOnSlice ρ τ g' x) := by
  have hne : τ (ρ g' x) ≠ 0 := fun h0 => by
    have := h.time_eq _ (h.act_mem g' x hx)
    simp [h0] at this
  rw [actOnSlice, map_mul]
  show (τ (ρ g (ρ g' x)))⁻¹ • ρ g (ρ g' x) = _
  simp only [actOnSlice, map_smul, smul_eq_mul, smul_smul]
  congr 1
  field_simp

/-- Labels move with the action. -/
theorem labels_act {x : V} (hx : x ∈ truncatedRegion B τ C q) (g : G) :
    labels B (actOnSlice ρ τ g x) = g • labels B x := by
  have hf := h.mem_future_of_mem_truncatedRegion hx
  have hf' := h.labelSpace.map_future g x hf
  have hpos : 0 < τ (ρ g x) := by
    rcases eq_or_ne (ρ g x) 0 with h0 | h0
    · have := h.time_eq x hx.1
      rw [(ρ g).map_eq_zero_iff.1 h0] at this
      simp at this
    · exact h.labelSpace.time_pos _ (_root_.subset_closure hf') h0
  rw [actOnSlice, labels_smul (inv_pos.2 hpos), h.labelSpace.labels_map]

/-- **The action is free.** -/
theorem eq_one_of_act_eq {x : V} (hx : x ∈ truncatedRegion B τ C q) {g : G}
    (hg : actOnSlice ρ τ g x = x) : g = 1 :=
  h.family.eq_one _ (mem_image_of_mem _ hx.1)
    (h.labelSpace.finite_labels (h.mem_future_of_mem_truncatedRegion hx)).1 g
    (by rw [← h.labels_act hx g, hg])

/-- The action is continuous on the region. -/
theorem continuous_act (g : G) :
    Continuous fun x : truncatedRegion B τ C q =>
      (⟨actOnSlice ρ τ g x, h.act_mem_truncatedRegion g x.2⟩ : truncatedRegion B τ C q) := by
  refine Continuous.subtype_mk (((τ.continuous.comp ((ρ g).continuous.comp
    continuous_subtype_val)).inv₀ fun x h0 => ?_).smul
      ((ρ g).continuous.comp continuous_subtype_val)) _
  have := h.time_eq _ (h.act_mem g x.1 x.2.1)
  simp only [Function.comp_apply] at h0
  simp [h0] at this

/-- Near each point of the region only the identity brings a point back. -/
theorem exists_nhds_disjoint (x : truncatedRegion B τ C q) :
    ∃ U ∈ 𝓝 x, ∀ g, (∃ y ∈ U, ∃ hy : actOnSlice ρ τ g y.1 ∈ truncatedRegion B τ C q,
      (⟨_, hy⟩ : truncatedRegion B τ C q) ∈ U) → g = 1 := by
  have hxf := h.mem_future_of_mem_truncatedRegion x.2
  obtain ⟨hfin, -⟩ := h.labelSpace.finite_labels hxf
  set F := (fun p : G × G => p.1 * p.2⁻¹) '' (labels B x.1 ×ˢ labels B x.1)
  have hF : F.Finite := (hfin.prod hfin).image _
  have hsub : ∀ᶠ y : truncatedRegion B τ C q in 𝓝 x, labels B y.1 ⊆ labels B x.1 :=
    continuous_subtype_val.continuousAt.eventually (h.labelSpace.eventually_labels_subset hxf)
  have hmove : ∀ g ∈ F \ {1}, ∀ᶠ p : truncatedRegion B τ C q × truncatedRegion B τ C q in
      𝓝 (x, x), actOnSlice ρ τ g p.1.1 ≠ p.2.1 := fun g hg =>
    (((continuous_subtype_val.comp
      ((h.continuous_act g).comp continuous_fst)).continuousAt).ne_iff_eventually_ne
      (continuous_subtype_val.comp continuous_snd).continuousAt).1
      fun he => hg.2 (h.eq_one_of_act_eq x.2 he)
  have hall := (eventually_all_finite hF.sdiff).2 hmove
  obtain ⟨U, hU, hUF⟩ : ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ∀ g ∈ F \ {1},
      actOnSlice ρ τ g y.1 ≠ z.1 := by
    obtain ⟨U₁, hU₁, U₂, hU₂, hUU⟩ := mem_nhds_prod_iff.1 hall
    exact ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun y hy z hz g hg =>
      hUU (mk_mem_prod hy.1 hz.2) g hg⟩
  refine ⟨U ∩ {y | labels B y.1 ⊆ labels B x.1}, inter_mem hU hsub, ?_⟩
  rintro g ⟨y, hy, hgy, hgyU⟩
  by_contra hg1
  obtain ⟨a, ha⟩ := (h.labelSpace.finite_labels (h.mem_future_of_mem_truncatedRegion y.2)).2
  have hga : g * a ∈ labels B x.1 := hgyU.2 (by
    rw [h.labels_act y.2]
    exact smul_mem_smul_set ha)
  exact hUF y hy.1 ⟨_, hgy⟩ hgyU.1 g ⟨⟨(g * a, a), ⟨hga, hy.2 ha⟩, by simp⟩, hg1⟩ rfl

variable [Fintype (ChainOrbit (labels B '' C))]

/-- The region develops into the truncated model. -/
theorem mapsTo_developedPoint :
    MapsTo (developedPoint B τ C q) (truncatedRegion B τ C q)
      (truncatedModel (labels B '' C)) :=
  fun _ hx => ⟨(h.markWeight_spec hx.1).1.modelPoint_mem, hx.2⟩

/-- A closed cell meets the region in a compact set, and the model is the image of one of them. -/
theorem isCompact_cell_inter :
    IsCompact ({x ∈ C | (1 : G) ∈ labels B x} ∩ truncatedRegion B τ C q) ∧
      developedPoint B τ C q '' ({x ∈ C | (1 : G) ∈ labels B x} ∩ truncatedRegion B τ C q) =
        truncatedModel (labels B '' C) := by
  refine ⟨?_, (h.mapsTo_developedPoint.mono_left inter_subset_right).image_subset.antisymm ?_⟩
  · have hclosed : IsClosed {y : ChainOrbit (labels B '' C) → ℝ |
        ∀ v, IsCuspVertex v → y v ≤ 1 / 2} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_le (continuous_apply v) continuous_const
    have heq : {x ∈ C | (1 : G) ∈ labels B x} ∩ truncatedRegion B τ C q =
        {x ∈ C | (1 : G) ∈ labels B x} ∩ developedPoint B τ C q ⁻¹'
          {y | ∀ v, IsCuspVertex v → y v ≤ 1 / 2} := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2.2⟩, fun hx => ⟨hx.1, hx.1.1, hx.2⟩⟩
    obtain ⟨t, ht, hteq⟩ :=
      continuousOn_iff_isClosed.1 (h.continuousOn_developedPoint_cell 1) _ hclosed
    rw [heq, inter_comm, hteq, inter_comm]
    exact (h.isCompact_cell 1).inter_right ht
  · rintro y ⟨hy, hcusp⟩
    obtain ⟨x, hx, rfl⟩ := h.exists_developedPoint_eq hy
    have hxR : x ∈ truncatedRegion B τ C q := ⟨hx, hcusp⟩
    obtain ⟨a, ha⟩ := (h.labelSpace.finite_labels (h.mem_future_of_mem_truncatedRegion hxR)).2
    refine ⟨actOnSlice ρ τ a⁻¹ x, ⟨⟨(h.markWeight_act hx a⁻¹).1, ?_⟩,
      h.act_mem_truncatedRegion _ hxR⟩, h.developedPoint_act hx _⟩
    rw [h.labels_act hxR, mem_smul_set_iff_inv_smul_mem, inv_inv, smul_eq_mul, mul_one]
    exact ha

/-- **The truncated model is compact.** -/
theorem isCompact_truncatedModel : IsCompact (truncatedModel (labels B '' C)) :=
  h.isCompact_cell_inter.2 ▸ h.isCompact_cell_inter.1.image_of_continuousOn
    ((h.continuousOn_developedPoint_cell 1).mono inter_subset_left)

/-- The developed map on the region, onto the model. -/
theorem continuous_restrict_developedPoint :
    Continuous (h.mapsTo_developedPoint.restrict _ _ _) :=
  (h.continuousOn_developedPoint.mono
    fun _ hx => ⟨hx.1, h.mem_future_of_mem_truncatedRegion hx⟩).mapsToRestrict _

/-- **The developed map is a covering of the truncated model by the truncated region.** -/
theorem isCoveringMap_developedPoint :
    IsCoveringMap (h.mapsTo_developedPoint.restrict _ _ _) := by
  set f := h.mapsTo_developedPoint.restrict _ _ _ with hfdef
  let act : MulAction G (truncatedRegion B τ C q) :=
    { smul := fun g x => ⟨actOnSlice ρ τ g x, h.act_mem_truncatedRegion g x.2⟩
      one_smul := fun x => Subtype.ext (h.act_one x.2.1)
      mul_smul := fun g g' x => Subtype.ext (h.act_mul x.2.1 g g') }
  have hsurj : Function.Surjective f := fun y => by
    obtain ⟨x, hx, hxy⟩ := h.isCompact_cell_inter.2.symm.subset y.2
    exact ⟨⟨x, hx.2⟩, Subtype.ext hxy⟩
  have hquot : Topology.IsQuotientMap f := by
    refine Topology.isQuotientMap_iff_isClosed.2 ⟨hsurj, fun s => ⟨fun hs =>
      hs.preimage h.continuous_restrict_developedPoint, fun hs => ?_⟩⟩
    let K : Set (truncatedRegion B τ C q) := Subtype.val ⁻¹' {x ∈ C | (1 : G) ∈ labels B x}
    have hK : IsCompact K := by
      rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
        inter_comm]
      exact h.isCompact_cell_inter.1
    have hs' : s = f '' (K ∩ f ⁻¹' s) := by
      refine Subset.antisymm (fun y hy => ?_) (image_subset_iff.2 inter_subset_right)
      obtain ⟨x, hx, hxy⟩ := h.isCompact_cell_inter.2.symm.subset y.2
      exact ⟨⟨x, hx.2⟩, ⟨hx.1, by rwa [mem_preimage, show f ⟨x, hx.2⟩ = y from Subtype.ext hxy]⟩,
        Subtype.ext hxy⟩
    rw [hs']
    exact ((hK.inter_right hs).image h.continuous_restrict_developedPoint).isClosed
  have hcov : IsQuotientCoveringMap f G := by
    refine { toIsQuotientMap := hquot, continuous_const_smul := h.continuous_act,
             apply_eq_iff_mem_orbit := @fun x y => ?_, disjoint := fun x => ?_ }
    · rw [Subtype.ext_iff]
      refine (eq_comm.trans (h.developedPoint_eq_iff y.2.1 x.2.1)).trans ⟨?_, ?_⟩
      · exact fun ⟨g, hg⟩ => ⟨g, Subtype.ext hg⟩
      · exact fun ⟨g, hg⟩ => ⟨g, congrArg Subtype.val hg⟩
    · obtain ⟨U, hU, hUg⟩ := h.exists_nhds_disjoint x
      exact ⟨U, hU, fun g ⟨_, ⟨y, hy, rfl⟩, hgy⟩ => hUg g ⟨y, hy, _, hgy⟩⟩
  exact hcov.isCoveringMap

end IsDeveloped

end LowDimensionalTopology.Tower
