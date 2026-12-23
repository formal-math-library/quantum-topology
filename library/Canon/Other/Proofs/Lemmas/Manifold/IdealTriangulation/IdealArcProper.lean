import Canon.Other.Proofs.Manifold.Surface.IdealArc
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Ideal arcs and proper embeddings of the open interval

The open part of an ideal arc is a closed embedding of the open interval into the punctured
surface, and every proper smooth embedding of the open interval that keeps to the interior or to
the boundary extends continuously to an ideal arc.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Canon.IdealArc

variable {S : MarkedSurface}

/-- The open part of an ideal arc, as a map into the punctured surface. -/
def openPart (a : IdealArc S) (t : Ioo (0 : ℝ) 1) : S.punctured :=
  ⟨a t, a.notMem_marked t t.2⟩

/-- The open part of an ideal arc is a proper map to the punctured surface. -/
theorem isProperMap_openPart (a : IdealArc S) : IsProperMap a.openPart := by
  have hc : Continuous a.openPart :=
    (continuousOn_iff_continuous_domRestrict.1
      (a.continuousOn.mono Ioo_subset_Icc_self)).subtype_mk _
  have : LocallyCompactSpace S.punctured := S.punctured.2.locallyCompactSpace
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => ?_⟩
  have hK' : IsClosed (((↑) : S.punctured → S.carrier) '' K) :=
    (hK.image continuous_subtype_val).isClosed
  rw [Subtype.isCompact_iff]
  suffices h : ((↑) : Ioo (0 : ℝ) 1 → ℝ) '' (a.openPart ⁻¹' K) =
      Icc 0 1 ∩ a.toFun ⁻¹' (((↑) : S.punctured → S.carrier) '' K) by
    rw [h]
    exact (isCompact_Icc.of_isClosed_subset
      (a.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hK') inter_subset_left)
  ext t
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Ioo_subset_Icc_self t.2, a.openPart t, ht, rfl⟩
  · rintro ⟨ht, y, hy, hyt⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact absurd (hyt ▸ a.zero_mem) y.2
    · exact absurd (hyt ▸ a.one_mem) y.2
    · exact ⟨⟨t, ht'⟩, show a.openPart ⟨t, ht'⟩ ∈ K from
        (Subtype.ext hyt.symm : a.openPart ⟨t, ht'⟩ = y) ▸ hy, rfl⟩

/-- The open part of an ideal arc is a closed embedding into the punctured surface. -/
theorem isClosedEmbedding_openPart (a : IdealArc S) :
    Topology.IsClosedEmbedding a.openPart :=
  .of_continuous_injective_isClosedMap a.isProperMap_openPart.continuous
    (fun s t h => Subtype.ext (a.injOn s.2 t.2 (congrArg Subtype.val h)))
    a.isProperMap_openPart.isClosedMap

/-- A proper map of the open interval into the complement of finitely many points of a compact
Hausdorff space tends to one of the points at an end of the interval, given here by a filter that
has a basis of connected subsets of the interval and leaves every compact subset of it. -/
theorem exists_tendsto_of_proper {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {M : Finset X} {c : ℝ → X}
    (hc : ContinuousOn c (Ioo 0 1))
    (hp : ∀ K : Set X, IsCompact K → Disjoint K M → IsCompact (Ioo (0 : ℝ) 1 ∩ c ⁻¹' K))
    (l : Filter ℝ) [l.NeBot]
    (hl : ∀ s ∈ l, ∃ u ∈ l, u ⊆ s ∩ Ioo (0 : ℝ) 1 ∧ IsPreconnected u)
    (hesc : ∀ C : Set ℝ, IsCompact C → C ⊆ Ioo (0 : ℝ) 1 → Cᶜ ∈ l) :
    ∃ p ∈ M, Tendsto c l (𝓝 p) := by
  obtain ⟨V, hV, hd⟩ := (M.finite_toSet).t2_separation
  have key : ∀ W : Set X, IsOpen W → (M : Set X) ⊆ W → ∀ᶠ t in l, c t ∈ W := by
    intro W hW hMW
    have h := hesc _ (hp Wᶜ hW.isClosed_compl.isCompact
      (disjoint_compl_left_iff_subset.2 hMW)) inter_subset_left
    obtain ⟨u, hu, hus, -⟩ := hl _ h
    filter_upwards [hu] with t ht
    exact by_contra fun hn => (hus ht).1 ⟨(hus ht).2, hn⟩
  have hU : IsOpen (⋃ p ∈ M, V p) := isOpen_biUnion fun p _ => (hV p).2
  obtain ⟨u, hu, hus, huc⟩ := hl _ (key _ hU fun p hp => mem_biUnion hp (hV p).1)
  obtain ⟨t₀, ht₀⟩ := Filter.nonempty_of_mem hu
  obtain ⟨p, hpM, hp₀⟩ := mem_iUnion₂.1 (hus ht₀).1
  have hsub : c '' u ⊆ V p ∪ ⋃ q ∈ {q | q ∈ M ∧ q ≠ p}, V q := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨q, hqM, hq⟩ := mem_iUnion₂.1 (hus ht).1
    rcases eq_or_ne q p with rfl | hqp
    · exact .inl hq
    · exact .inr (mem_biUnion (x := q) ⟨hqM, hqp⟩ hq)
  have hdis : Disjoint (V p) (⋃ q ∈ {q | q ∈ M ∧ q ≠ p}, V q) :=
    disjoint_iUnion₂_right.2 fun q hq => hd hpM hq.1 hq.2.symm
  have hin : c '' u ⊆ V p :=
    (huc.image c (hc.mono fun t ht => (hus ht).2)).subset_left_of_subset_union (hV p).2
      (isOpen_biUnion fun q _ => (hV q).2) hdis hsub ⟨c t₀, mem_image_of_mem c ht₀, hp₀⟩
  refine ⟨p, hpM, fun W hW => mem_map.2 ?_⟩
  obtain ⟨W', hW'W, hW', hpW'⟩ := mem_nhds_iff.1 hW
  filter_upwards [hu, key _ (hW'.union (isOpen_biUnion (s := {q | q ∈ M ∧ q ≠ p})
    fun q _ => (hV q).2)) fun q hq => (eq_or_ne q p).elim (fun h => .inl (h ▸ hpW'))
      fun h => .inr (mem_biUnion (x := q) ⟨hq, h⟩ (hV q).1)] with t ht ht'
  exact hW'W (ht'.resolve_right (hdis.notMem_of_mem_left (hin (mem_image_of_mem c ht))))

/-- A proper smooth embedding of the open interval into the punctured surface that keeps to the
interior or to the boundary is the open part of an ideal arc. -/
theorem exists_of_proper (c : ℝ → S.carrier)
    (hM : ∀ t ∈ Ioo (0 : ℝ) 1, c t ∈ S.punctured)
    (hp : IsProperMap fun t : Ioo (0 : ℝ) 1 => (⟨c t, hM t t.2⟩ : S.punctured))
    (hi : InjOn c (Ioo 0 1)) (hs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ c (Ioo 0 1))
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡∂ 2) c t (1 : ℝ) ≠ 0)
    (hb : MapsTo c (Ioo 0 1) S.interior ∨ MapsTo c (Ioo 0 1) S.boundary) :
    ∃ a : IdealArc S, EqOn a.toFun c (Ioo 0 1) := by
  classical
  have hK : ∀ K : Set S.carrier, IsCompact K → Disjoint K S.marked →
      IsCompact (Ioo (0 : ℝ) 1 ∩ c ⁻¹' K) := by
    intro K hK hKM
    have h := hp.isCompact_preimage (K := ((↑) : S.punctured → S.carrier) ⁻¹' K) (by
      rw [Subtype.isCompact_iff]
      convert hK using 1
      refine image_preimage_eq_of_subset fun x hx => ⟨⟨x, fun h => ?_⟩, rfl⟩
      exact hKM.notMem_of_mem_left hx h)
    rw [Subtype.isCompact_iff] at h
    convert h using 1
    ext t
    exact ⟨fun ht => ⟨⟨t, ht.1⟩, ht.2, rfl⟩, fun ⟨u, hu, e⟩ => e ▸ ⟨u.2, hu⟩⟩
  obtain ⟨p, hpM, hp₀⟩ := exists_tendsto_of_proper hs.continuousOn hK (𝓝[>] (0 : ℝ))
    (fun s hs => by
      obtain ⟨d, hd, hds⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
      exact ⟨Ioo 0 (min d 1), Ioo_mem_nhdsGT (lt_min hd zero_lt_one),
        fun t ht => ⟨hds ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩, ht.1,
          ht.2.trans_le (min_le_right _ _)⟩, isPreconnected_Ioo⟩)
    fun C hC hCI => mem_nhdsWithin_of_mem_nhds
      (hC.isClosed.isOpen_compl.mem_nhds fun h => lt_irrefl _ (hCI h).1)
  obtain ⟨q, hqM, hq₁⟩ := exists_tendsto_of_proper hs.continuousOn hK (𝓝[<] (1 : ℝ))
    (fun s hs => by
      obtain ⟨d, hd, hds⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hs
      exact ⟨Ioo (max d 0) 1, Ioo_mem_nhdsLT (max_lt hd zero_lt_one),
        fun t ht => ⟨hds ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩,
          (le_max_right _ _).trans_lt ht.1, ht.2⟩, isPreconnected_Ioo⟩)
    fun C hC hCI => mem_nhdsWithin_of_mem_nhds
      (hC.isClosed.isOpen_compl.mem_nhds fun h => lt_irrefl _ (hCI h).2)
  set g : ℝ → S.carrier := fun t => if t ≤ 0 then p else if 1 ≤ t then q else c t
  have e : EqOn g c (Ioo 0 1) := fun t ht => by simp [g, not_le.2 ht.1, not_le.2 ht.2]
  have en : ∀ t ∈ Ioo (0 : ℝ) 1, g =ᶠ[𝓝 t] c := fun t ht =>
    e.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
  refine ⟨⟨g, ?_, by simpa [g] using hpM, by norm_num [g]; exact hqM, fun s hs t ht h =>
    hi hs ht (by rwa [← e hs, ← e ht]), fun t ht => (e ht).symm ▸ hM t ht, hs.congr e,
    fun t ht => ?_, hb.imp (fun h => h.congr e.symm) fun h => h.congr e.symm⟩, e⟩
  · intro t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · refine continuousWithinAt_Ioi_iff_Ici.1 ?_ |>.mono Icc_subset_Ici_self
      rw [ContinuousWithinAt, show g 0 = p by simp [g]]
      exact hp₀.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht => (e ht).symm)
    · refine continuousWithinAt_Iio_iff_Iic.1 ?_ |>.mono Icc_subset_Iic_self
      rw [ContinuousWithinAt, show g 1 = q by norm_num [g]]
      exact hq₁.congr' (eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun t ht => (e ht).symm)
    · exact ((hs.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ht')).congr
        (en t ht').symm).continuousWithinAt
  · rw [(en t ht).mfderiv_eq]
    exact hd t ht

end Canon.IdealArc

end
