/-
Lemmas only: the maps over a path and over the path prolonged by constants.
-/
import Canon.Geometry.SkeinCount.Scheme

/-!
# The maps over a prolonged path

A path of parameters with isolated maps at its ends is prolonged by constants.  Then the maps over
the path are, with their critical points, those over the prolonged path at times between 0 and 1.

This file contains lemmas and an auxiliary definition only.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- A continuous map is a local homeomorphism at a point if near it the map is injective and
open. -/
theorem isLocalHomeomorphOn_singleton_iff {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} (hf : Continuous f) {q : Y} :
    IsLocalHomeomorphOn f {q} ↔ ∃ U ∈ 𝓝 q, InjOn f U ∧ ∀ z ∈ U, 𝓝 (f z) ≤ map f (𝓝 z) := by
  refine ⟨fun h => ?_, fun ⟨U, hU, hinj, hop⟩ => ?_⟩
  · obtain ⟨e, he, rfl⟩ := h q rfl
    exact ⟨e.source, e.open_source.mem_nhds he, e.injOn, fun z hz => (e.map_nhds_eq hz).ge⟩
  · refine (isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).2 ?_
    rintro _ rfl
    refine ⟨interior U, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU),
      .of_continuous_injective_isOpenMap (hf.comp continuous_subtype_val)
        (injOn_iff_injective.1 (hinj.mono interior_subset)) (isOpenMap_iff_nhds_le.2 fun z => ?_)⟩
    rw [show (interior U).domRestrict f = f ∘ Subtype.val from rfl, ← Filter.map_map,
      map_nhds_subtype_coe_eq_nhds z.2 (isOpen_interior.mem_nhds z.2)]
    exact hop z (interior_subset z.2)

namespace PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {A : B.RelativeClass}
  {S : PerturbationScheme B A} {w : S.IntegralWeights} {a b : S.Param} {γ : Path a b}

/-- A map over a path, as one over the prolonged path. -/
def prolong (q : S.over γ) : S.over γ.extend :=
  ⟨(q.1.1, q.1.2), by
    show q.1.2 ∈ S.moduli (γ.extend q.1.1)
    rw [γ.extend_apply q.1.1.2]
    exact q.2⟩

theorem isEmbedding_prolong : IsEmbedding (prolong : S.over γ → S.over γ.extend) := by
  refine ⟨(IsInducing.subtypeVal.of_comp_iff).1 ?_, fun q r h => ?_⟩
  · exact (IsInducing.subtypeVal.prodMap .id).comp IsInducing.subtypeVal
  · have h' : ((q.1.1 : ℝ), q.1.2) = ((r.1.1 : ℝ), r.1.2) := congrArg Subtype.val h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst h'))
      (congrArg (fun p : ℝ × S.Point => p.2) h'))

theorem exists_prolong_eq {z : S.over γ.extend} (hz : z.1.1 ∈ Icc (0 : ℝ) 1) :
    ∃ q : S.over γ, prolong q = z := by
  refine ⟨⟨(⟨z.1.1, hz⟩, z.1.2), ?_⟩, rfl⟩
  show z.1.2 ∈ S.moduli (γ ⟨z.1.1, hz⟩)
  rw [← γ.extend_apply hz]
  exact z.2

theorem continuous_time_over {T : Type} [TopologicalSpace T] {γ : T → S.Param} :
    Continuous fun q : S.over γ => q.1.1 :=
  continuous_fst.comp continuous_subtype_val

/-- If the maps at the ends of a path are isolated, then a map over the path has near it only itself
at times before and after the path. -/
theorem eventually_eq_of_notMem (ha : IsDiscrete (S.moduli a)) (hb : IsDiscrete (S.moduli b))
    (q : S.over γ) : ∀ᶠ z in 𝓝 (prolong q), z.1.1 ∉ Icc (0 : ℝ) 1 →
      z.1.2 = q.1.2 ∧ γ.extend z.1.1 = γ q.1.1 := by
  have hc : ContinuousAt (fun z : S.over γ.extend => z.1.2) (prolong q) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt
  have ht : ContinuousAt (fun z : S.over γ.extend => z.1.1) (prolong q) :=
    continuous_time_over.continuousAt
  have h0 : ∀ᶠ z in 𝓝 (prolong q), z.1.1 < 0 → z.1.2 = q.1.2 ∧ γ.extend z.1.1 = γ q.1.1 := by
    rcases eq_or_lt_of_le q.1.1.2.1 with h | h
    · have hq : γ q.1.1 = a := (congrArg γ (Subtype.ext h.symm)).trans γ.source
      obtain ⟨O, hO, hOq⟩ := nhds_inter_eq_singleton_of_mem_discrete ha
        ((congrArg S.moduli hq).subset q.2)
      filter_upwards [hc.preimage_mem_nhds hO] with z hz hz0
      have hz1 := γ.extend_of_le_zero hz0.le
      exact ⟨hOq.subset ⟨hz, (congrArg S.moduli hz1).subset z.2⟩, hz1.trans hq.symm⟩
    · filter_upwards [ht.eventually_const_lt h] with z hz hz0
      exact (hz.not_gt hz0).elim
  have h1 : ∀ᶠ z in 𝓝 (prolong q), 1 < z.1.1 → z.1.2 = q.1.2 ∧ γ.extend z.1.1 = γ q.1.1 := by
    rcases eq_or_lt_of_le q.1.1.2.2 with h | h
    · have hq : γ q.1.1 = b := (congrArg γ (Subtype.ext h)).trans γ.target
      obtain ⟨O, hO, hOq⟩ := nhds_inter_eq_singleton_of_mem_discrete hb
        ((congrArg S.moduli hq).subset q.2)
      filter_upwards [hc.preimage_mem_nhds hO] with z hz hz0
      have hz1 := γ.extend_of_one_le hz0.le
      exact ⟨hOq.subset ⟨hz, (congrArg S.moduli hz1).subset z.2⟩, hz1.trans hq.symm⟩
    · filter_upwards [ht.eventually_lt_const h] with z hz hz0
      exact (hz.not_gt hz0).elim
  filter_upwards [h0, h1] with z hz0 hz1 hz
  by_cases h : z.1.1 < 0
  · exact hz0 h
  · exact hz1 (not_le.1 fun h' => hz ⟨not_lt.1 h, h'⟩)

/-- Where the parameters of a path are constant, all times near that of a map occur near it. -/
theorem nhdsWithin_le_map_time {γ : ℝ → S.Param} {K : Set ℝ} (hK : IsClosed K)
    (hγ : ∀ s ∈ K, ∀ t ∈ K, γ s = γ t) (z : S.over γ) :
    𝓝[K] z.1.1 ≤ map (fun z : S.over γ => z.1.1) (𝓝 z) := by
  by_cases hz : z.1.1 ∈ K
  · let κ : K → S.over γ := fun s =>
      ⟨(s, z.1.2), (congrArg S.moduli (hγ _ hz s s.2)).subset z.2⟩
    have hκ : Continuous κ := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_subtype_val.prodMk continuous_const
    calc 𝓝[K] z.1.1 = map Subtype.val (𝓝 (⟨z.1.1, hz⟩ : K)) := nhdsWithin_eq_map_subtype_coe hz
      _ = map (fun z : S.over γ => z.1.1) (map κ (𝓝 ⟨z.1.1, hz⟩)) := (Filter.map_map ..).symm
      _ ≤ _ := map_mono hκ.continuousAt
  · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (hK.closure_eq.symm ▸ hz)]
    exact bot_le

/-- A map over a path with isolated maps at its ends is critical over the path if and only if it is
critical over the prolonged path. -/
theorem isLocalHomeomorphOn_prolong_iff (ha : IsDiscrete (S.moduli a))
    (hb : IsDiscrete (S.moduli b)) (q : S.over γ) :
    IsLocalHomeomorphOn (fun z : S.over γ.extend => z.1.1) {prolong q} ↔
      IsLocalHomeomorphOn (fun q : S.over γ => q.1.1) {q} := by
  rw [isLocalHomeomorphOn_singleton_iff continuous_time_over,
    isLocalHomeomorphOn_singleton_iff continuous_time_over]
  constructor
  · rintro ⟨U, hU, hinj, hop⟩
    refine ⟨prolong ⁻¹' U, isEmbedding_prolong.continuous.continuousAt.preimage_mem_nhds hU,
      fun y hy z hz h => isEmbedding_prolong.injective (hinj hy hz (congrArg Subtype.val h)),
      fun z hz s hs => ?_⟩
    rw [Filter.mem_map, isEmbedding_prolong.nhds_eq_comap] at hs
    obtain ⟨V, hV, hVs⟩ := hs
    have h1 := hop _ hz (image_mem_map hV)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds h1] with t ht
    obtain ⟨v, hv, hvt⟩ := ht
    obtain ⟨y, rfl⟩ := exists_prolong_eq (γ := γ) (z := v) (mem_of_eq_of_mem hvt t.2)
    exact (Subtype.ext hvt : y.1.1 = t) ▸ hVs hv
  · rintro ⟨U, hU, hinj, hop⟩
    rw [isEmbedding_prolong.nhds_eq_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    refine ⟨_, inter_mem hV (eventually_eq_of_notMem ha hb q), fun y hy z hz h => ?_,
      fun z hz => ?_⟩
    · have h : y.1.1 = z.1.1 := h
      by_cases hI : z.1.1 ∈ Icc (0 : ℝ) 1
      · obtain ⟨z, rfl⟩ := exists_prolong_eq hI
        obtain ⟨y, rfl⟩ := exists_prolong_eq (mem_of_eq_of_mem h hI)
        exact congrArg prolong (hinj (hVU hy.1) (hVU hz.1) (Subtype.ext h))
      · exact Subtype.ext (Prod.ext h ((hy.2 fun h' => hI (h ▸ h')).1.trans (hz.2 hI).1.symm))
    · have hcover : Iic (0 : ℝ) ∪ Ici 1 ∪ Icc 0 1 = univ := eq_univ_of_forall fun t => by
        rcases le_total t 0 with h | h
        · exact .inl (.inl h)
        · exact (le_total 1 t).elim (fun h' => .inl (.inr h')) fun h' => .inr ⟨h, h'⟩
      rw [← nhdsWithin_univ, ← hcover, nhdsWithin_union, nhdsWithin_union]
      refine sup_le (sup_le (nhdsWithin_le_map_time isClosed_Iic (fun s hs t ht => ?_) z)
        (nhdsWithin_le_map_time isClosed_Ici (fun s hs t ht => ?_) z)) ?_
      · rw [γ.extend_of_le_zero hs, γ.extend_of_le_zero ht]
      · rw [γ.extend_of_one_le hs, γ.extend_of_one_le ht]
      · by_cases hI : z.1.1 ∈ Icc (0 : ℝ) 1
        · obtain ⟨z, rfl⟩ := exists_prolong_eq hI
          calc 𝓝[Icc 0 1] (z.1.1 : ℝ) = map Subtype.val (𝓝 z.1.1) :=
                nhdsWithin_eq_map_subtype_coe z.1.1.2
            _ ≤ map Subtype.val (map (fun q : S.over γ => q.1.1) (𝓝 z)) :=
                map_mono (hop z (hVU hz.1))
            _ = map (fun z : S.over γ.extend => z.1.1) (map prolong (𝓝 z)) := by
                rw [Filter.map_map, Filter.map_map]
                rfl
            _ ≤ _ := map_mono isEmbedding_prolong.continuous.continuousAt
        · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [isClosed_Icc.closure_eq])]
          exact bot_le

/-- An open family of maps over a path, at times between its ends, is open over the prolonged
path. -/
theorem isOpenEmbedding_prolong_comp {Z : Type*} [TopologicalSpace Z] {δ : Z → S.over γ}
    (hδ : IsOpenEmbedding δ) (h : ∀ x, 0 < (δ x).1.1 ∧ (δ x).1.1 < 1) :
    IsOpenEmbedding fun x => prolong (δ x) := by
  refine ⟨isEmbedding_prolong.comp hδ.isEmbedding, ?_⟩
  obtain ⟨O, hO, hOδ⟩ := isEmbedding_prolong.isOpen_iff.1 hδ.isOpen_range
  convert hO.inter (isOpen_Ioo.preimage (continuous_time_over (γ := γ.extend)) (t := Ioo 0 1))
    using 1
  refine Set.ext fun z => ⟨?_, fun ⟨hz, hz'⟩ => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨hOδ.ge (mem_range_self x), h x⟩
  · obtain ⟨q, rfl⟩ := exists_prolong_eq (Ioo_subset_Icc_self hz')
    obtain ⟨x, rfl⟩ := hOδ.le hz
    exact ⟨x, rfl⟩

/-- An open family of maps over a prolonged path, at times between 0 and 1, is one over the path. -/
theorem exists_isOpenEmbedding_prolong_eq {Z : Type*} [TopologicalSpace Z]
    {δ : Z → S.over γ.extend} (hδ : IsOpenEmbedding δ) (h : ∀ x, (δ x).1.1 ∈ Icc (0 : ℝ) 1) :
    ∃ δ' : Z → S.over γ, IsOpenEmbedding δ' ∧ ∀ x, prolong (δ' x) = δ x := by
  choose δ' hδ' using fun x => exists_prolong_eq (h x)
  have hcomp : prolong ∘ δ' = δ := funext hδ'
  refine ⟨δ', ⟨(isEmbedding_prolong.of_comp_iff).1 (hcomp ▸ hδ.isEmbedding), ?_⟩, hδ'⟩
  convert hδ.isOpen_range.preimage isEmbedding_prolong.continuous using 1
  refine Set.ext fun q => ⟨?_, fun ⟨x, hx⟩ => ⟨x, isEmbedding_prolong.injective ((hδ' x).trans hx)⟩⟩
  rintro ⟨x, rfl⟩
  exact ⟨x, (hδ' x).symm⟩

theorem weight_prolong (w : S.IntegralWeights) (q : S.over γ) :
    w (γ.extend (prolong q).1.1) (prolong q).1.2 = w (γ q.1.1) q.1.2 :=
  congrArg (fun l => w l q.1.2) (γ.extend_apply q.1.1.2)

/-- The weights are constant near a map over a path with isolated maps at its ends if and only if
they are over the prolonged path. -/
theorem eventually_weight_prolong_iff (w : S.IntegralWeights) (ha : IsDiscrete (S.moduli a))
    (hb : IsDiscrete (S.moduli b)) (q : S.over γ) :
    (∀ᶠ z in 𝓝 (prolong q), w (γ.extend z.1.1) z.1.2 = w (γ q.1.1) q.1.2) ↔
      ∀ᶠ q' in 𝓝 q, w (γ q'.1.1) q'.1.2 = w (γ q.1.1) q.1.2 := by
  constructor
  · intro h
    filter_upwards [isEmbedding_prolong.continuous.continuousAt.eventually h] with q' hq'
    exact (weight_prolong w q').symm.trans hq'
  · intro h
    rw [isEmbedding_prolong.nhds_eq_comap, eventually_comap] at h
    filter_upwards [h, eventually_eq_of_notMem ha hb q] with z hz hz'
    by_cases hI : z.1.1 ∈ Icc (0 : ℝ) 1
    · obtain ⟨q', rfl⟩ := exists_prolong_eq hI
      exact (weight_prolong w q').trans (hz q' rfl)
    · exact congrArg₂ w (hz' hI).2 (hz' hI).1

end PerturbationScheme

end SkeinsOnBranes

end
