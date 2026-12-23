import Canon.Other.Proofs.Lemmas.Manifold.InverseOn
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SegmentNetwork.Exists
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Segment graphs and their bands

A segment graph cuts a compact surface into planes by segments which meet only in the vertices, at
their ends. Its open edges have disjoint bands whose closed sub-bands are closed away from the
vertices.

## Main definitions

* `Canon.IsSegmentGraph`: the segment graphs;
* `Canon.ChartSegment.tube`: the chart of a segment in coordinates along and across it.

## Main results

* `Canon.exists_isSegmentGraph`: graphs exist through any finitely many points;
* `Canon.IsSegmentGraph.exists_bands`: the bands;
* `Canon.IsSegmentGraph.exists_cells`: the complement consists of finitely many planes.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- A segment graph: finitely many segments between points of a finite set of vertices, meeting
each other and the vertices only at their ends, with planes as the complement. -/
structure IsSegmentGraph (G : Set (ChartSegment X)) (E : Set X) : Prop where
  finite : G.Finite
  finite_vertices : E.Finite
  nonempty_vertices : E.Nonempty
  subset_carriers : E ⊆ ChartSegment.carriers G
  ends : ∀ s ∈ G, s.point 0 ∈ E ∧ s.point 1 ∈ E ∧ Disjoint (s.point '' Ioo 0 1) E
  inter_subset : ∀ s ∈ G, ∀ t ∈ G, s ≠ t → s.carrier ∩ t.carrier ⊆ E
  exists_plane : ∀ x ∉ ChartSegment.carriers G, ∃ C : Set X, IsOpen C ∧ x ∈ C ∧
    Nonempty (C ≃ₜ ℝ × ℝ) ∧ Disjoint C (ChartSegment.carriers G) ∧
    closure C \ C ⊆ ChartSegment.carriers G

/-- Segment graphs exist through any finite set of points. -/
theorem exists_isSegmentGraph [T2Space X] [IsManifold (𝓡 2) ∞ X] [CompactSpace X] [Nonempty X]
    {V : Set X} (hV : V.Finite) :
    ∃ (G : Set (ChartSegment X)) (E : Set X), IsSegmentGraph G E ∧ V ⊆ E := by
  obtain ⟨p⟩ := ‹Nonempty X›
  obtain ⟨L, M, hL, hM⟩ := exists_isSegmentNetwork (X := X) isCompact_univ (hV.insert p)
  obtain rfl : M = univ := univ_subset_iff.1 hM
  set E : Set X := insert p V ∪ ((⋃ s ∈ L, {s.point 0, s.point 1}) ∪
    ⋃ s ∈ L, ⋃ t ∈ L \ {s}, s.carrier ∩ t.carrier)
  have hE : E.Finite := (hV.insert p).union ((hL.finite.biUnion fun s _ ↦ by simp).union
    (hL.finite.biUnion fun s hs ↦ hL.finite.sdiff.biUnion fun t ht ↦
      hL.finite_inter s hs t ht.1 fun h ↦ ht.2 h.symm))
  obtain ⟨G, hGf, hGL, -, hGi, hGc, hGe⟩ := exists_segments_outside hL.finite hE isOpen_empty
    (fun s hs ↦ ⟨.inr (.inl (mem_iUnion₂.2 ⟨s, hs, .inl rfl⟩)),
      .inr (.inl (mem_iUnion₂.2 ⟨s, hs, .inr rfl⟩))⟩)
    (fun s hs t ht hne x hx ↦ .inr (.inr (mem_iUnion₂.2 ⟨s, hs, mem_iUnion₂.2
      ⟨t, ⟨ht, fun h ↦ hne h.symm⟩, hx⟩⟩)))
    (fun s _ ↦ by simp)
  have heq : ChartSegment.carriers G = ChartSegment.carriers L := by
    refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · obtain ⟨s, hs, hxs⟩ := ChartSegment.mem_carriers.1 hx
      obtain ⟨t, ht, hst⟩ := hGL s hs
      exact ChartSegment.carrier_subset_carriers ht (hst hxs)
    · exact (hGc ⟨hx, not_false⟩).resolve_right (by simp)
  refine ⟨G, E, ⟨hGf, hE, ⟨p, .inl (mem_insert p V)⟩, ?_, hGe, hGi, fun x hx ↦ ?_⟩,
    fun v hv ↦ .inl (mem_insert_of_mem p hv)⟩
  · rw [heq]
    rintro x (hx | hx | hx)
    · exact hL.inter_subset ⟨hx, mem_univ x⟩
    · obtain ⟨s, hs, rfl | rfl⟩ := mem_iUnion₂.1 hx
      · exact ChartSegment.carrier_subset_carriers hs ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩
      · exact ChartSegment.carrier_subset_carriers hs ⟨1, right_mem_Icc.2 zero_le_one, rfl⟩
    · obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨t, -, hx⟩ := mem_iUnion₂.1 hx
      exact ChartSegment.carrier_subset_carriers hs hx.1
  · rw [heq] at hx ⊢
    obtain ⟨ψ, hψ, hψi, hxψ, -, hψd, hψc⟩ := hL.exists_cell x ⟨mem_univ x, hx⟩
    have hemb := hψ.isLocalHomeomorph.isOpenEmbedding_of_injective hψi
    exact ⟨range ψ, hemb.isOpen_range, hxψ, ⟨hemb.isEmbedding.toHomeomorph.symm⟩, hψd, hψc⟩

/-- The chart of a segment in coordinates along and across it. -/
def ChartSegment.tube (s : ChartSegment X) (p : ℝ × ℝ) : X :=
  s.chart (s.start + p.1 • s.dir + p.2 • (-s.dir.2, s.dir.1))

theorem ChartSegment.tube_zero (s : ChartSegment X) (t : ℝ) : s.tube (t, 0) = s.point t := by
  simp [tube, point]

theorem ChartSegment.isLocalDiffeomorph_tube (s : ChartSegment X) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ s.tube := by
  intro p
  set d := s.dir
  have hd : d.1 ^ 2 + d.2 ^ 2 ≠ 0 := fun h ↦ s.dir_ne_zero
    (Prod.ext (show d.1 = 0 by nlinarith [sq_nonneg d.1, sq_nonneg d.2])
      (show d.2 = 0 by nlinarith [sq_nonneg d.1, sq_nonneg d.2]))
  refine (InvOn.isLocalDiffeomorphAt (n := ∞)
    (f := fun q : ℝ × ℝ ↦ s.start + q.1 • d + q.2 • (-d.2, d.1))
    (g := fun z : ℝ × ℝ ↦ (((z.1 - s.start.1) * d.1 + (z.2 - s.start.2) * d.2) /
      (d.1 ^ 2 + d.2 ^ 2), ((z.2 - s.start.2) * d.1 - (z.1 - s.start.1) * d.2) /
      (d.1 ^ 2 + d.2 ^ 2)))
    (U := univ) (V := univ) ⟨fun q _ ↦ ?_, fun z _ ↦ ?_⟩ isOpen_univ isOpen_univ
    (mapsTo_univ _ _) (mapsTo_univ _ _) ?_ ?_ (mem_univ p)).comp (K := 𝓡 2) (P := X)
    (s.isLocalDiffeomorph _)
  · refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
  · refine Prod.ext ?_ ?_ <;>
    · simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
  · exact ((contDiff_const.add (contDiff_fst.smul contDiff_const)).add
      (contDiff_snd.smul contDiff_const)).contMDiff.contMDiffOn
  · exact ((((contDiff_fst.sub contDiff_const).mul contDiff_const).add
      ((contDiff_snd.sub contDiff_const).mul contDiff_const)).div_const _ |>.prodMk
      ((((contDiff_snd.sub contDiff_const).mul contDiff_const).sub
        ((contDiff_fst.sub contDiff_const).mul contDiff_const)).div_const _)).contMDiff.contMDiffOn

theorem ChartSegment.injective_tube (s : ChartSegment X) : Injective s.tube := fun p q h ↦ by
  have h' := s.injective_chart h
  have h₁ := congrArg Prod.fst h'
  have h₂ := congrArg Prod.snd h'
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ h₂
  have hd : s.dir.1 ^ 2 + s.dir.2 ^ 2 ≠ 0 := fun h0 ↦ s.dir_ne_zero
    (Prod.ext (show s.dir.1 = 0 by nlinarith [sq_nonneg s.dir.1, sq_nonneg s.dir.2])
      (show s.dir.2 = 0 by nlinarith [sq_nonneg s.dir.1, sq_nonneg s.dir.2]))
  refine Prod.ext (mul_right_cancel₀ hd ?_) (mul_right_cancel₀ hd ?_)
  · linear_combination s.dir.1 * h₁ + s.dir.2 * h₂
  · linear_combination -s.dir.2 * h₁ + s.dir.1 * h₂

/-- An open set about an open unit interval of the first axis contains a smoothly varying
neighbourhood of it, pinched at both ends. -/
theorem exists_edgeWidth {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (h : ∀ t ∈ Ioo (0 : ℝ) 1, (t, 0) ∈ Ω) :
    ∃ w : ℝ → ℝ, ContDiffOn ℝ ∞ w (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < w t ∧ w t ≤ t * (1 - t) ∧ ∀ u, |u| ≤ w t → (t, u) ∈ Ω := by
  let I : TopologicalSpace.Opens ℝ := ⟨Ioo 0 1, isOpen_Ioo⟩
  let T : I → Set ℝ := fun t ↦
    {w | 0 < w ∧ w ≤ (t : ℝ) * (1 - t) ∧ ∀ u, |u| ≤ w → ((t : ℝ), u) ∈ Ω}
  have hconv : ∀ t, Convex ℝ (T t) := fun t ↦ by
    refine (OrdConnected.convex ⟨?_⟩)
    rintro x ⟨hx, -, -⟩ y ⟨-, hy, hy'⟩ z hz
    exact ⟨hx.trans_le hz.1, hz.2.trans hy, fun u hu ↦ hy' u (hu.trans hz.2)⟩
  have hloc : ∀ t : I, ∃ c : ℝ, ∀ᶠ y in 𝓝 t, c ∈ T y := fun t ↦ by
    obtain ⟨ht₀, ht₁⟩ : (t : ℝ) ∈ Ioo (0 : ℝ) 1 := t.2
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ _ (h t t.2)
    have hp : 0 < (t : ℝ) * (1 - t) := mul_pos ht₀ (by linarith)
    refine ⟨min (ε / 2) ((t : ℝ) * (1 - t) / 2), ?_⟩
    have h₁ : ∀ᶠ y : I in 𝓝 t, |(y : ℝ) - t| < ε :=
      (((continuous_subtype_val.sub continuous_const).abs).continuousAt
        (x := t)).eventually_lt continuousAt_const (by simpa using hε)
    have h₂ : ∀ᶠ y : I in 𝓝 t, (t : ℝ) * (1 - t) / 2 < (y : ℝ) * (1 - y) :=
      continuousAt_const.eventually_lt ((continuous_subtype_val.mul
        (continuous_const.sub continuous_subtype_val)).continuousAt) (half_lt_self hp)
    filter_upwards [h₁, h₂] with y hy hy'
    refine ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans hy'.le,
      fun u hu ↦ hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt hy ((hu.trans (min_le_left _ _)).trans_lt (half_lt_self hε))
  have : LocallyCompactSpace I := I.isOpen.locallyCompactSpace
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const 𝓘(ℝ)
    (n := (⊤ : ℕ∞)) hconv hloc
  classical
  refine ⟨fun t ↦ if ht : t ∈ Ioo (0 : ℝ) 1 then g ⟨t, ht⟩ else 0, ?_, fun t ht ↦ ?_⟩
  · intro t ht
    refine (ContMDiffAt.contDiffAt ?_).contDiffWithinAt
    refine (contMDiffAt_subtype_iff (U := I) (x := ⟨t, ht⟩)).1
      (g.contMDiff.contMDiffAt.congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun y ↦ dif_pos y.2
  · simp only [dif_pos ht]
    exact hg ⟨t, ht⟩

/-- The open edges of a segment graph have disjoint bands whose closed sub-bands are closed away
from the vertices. -/
theorem IsSegmentGraph.exists_bands [T2Space X] [CompactSpace X] {G : Set (ChartSegment X)}
    {E : Set X} (hG : IsSegmentGraph G E) :
    ∃ f : ChartSegment X → ℝ × ℝ → X, (∀ s ∈ G,
      IsLocalDiffeomorphOn 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (f s) (Ioo 0 1 ×ˢ univ) ∧
      InjOn (f s) (Ioo 0 1 ×ˢ univ) ∧ Disjoint (f s '' (Ioo 0 1 ×ˢ univ)) E ∧
      (∀ t, f s (t, 0) = s.point t) ∧
      ∀ c, IsClosed (Subtype.val ⁻¹' (f s '' (Ioo 0 1 ×ˢ Icc (-c) c)) : Set (Eᶜ : Set X))) ∧
      ∀ s ∈ G, ∀ s' ∈ G, s ≠ s' →
        Disjoint (f s '' (Ioo 0 1 ×ˢ univ)) (f s' '' (Ioo 0 1 ×ˢ univ)) := by
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) X
  let := TopologicalSpace.metrizableSpaceMetric X
  -- disjoint neighbourhoods of the open edges
  set rest : ChartSegment X → Set X := fun s ↦ E ∪ ChartSegment.carriers (G \ {s})
  set O : ChartSegment X → Set X := fun s ↦
    {x | Metric.infDist x s.carrier < Metric.infDist x (rest s)}
  have hOo : ∀ s, IsOpen (O s) := fun s ↦
    isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _)
  have hrest : ∀ s, IsClosed (rest s) := fun s ↦ hG.finite_vertices.isClosed.union
    (ChartSegment.isCompact_carriers hG.finite.sdiff).isClosed
  have hrne : ∀ s, (rest s).Nonempty := fun s ↦ hG.nonempty_vertices.mono subset_union_left
  have hOedge : ∀ s ∈ G, ∀ t ∈ Ioo (0 : ℝ) 1, s.point t ∈ O s := fun s hs t ht ↦ by
    show Metric.infDist _ _ < _
    rw [Metric.infDist_zero_of_mem (show s.point t ∈ s.carrier from
      mem_image_of_mem _ (Ioo_subset_Icc_self ht))]
    refine ((hrest s).notMem_iff_infDist_pos (hrne s)).1 ?_
    have hnE : s.point t ∉ E := fun h ↦
      disjoint_left.1 (hG.ends s hs).2.2 (mem_image_of_mem _ ht) h
    rintro (h | h)
    · exact hnE h
    · obtain ⟨s', hs', hx⟩ := ChartSegment.mem_carriers.1 h
      exact hnE (hG.inter_subset s hs s' hs'.1 (fun he ↦ hs'.2 he.symm)
        ⟨mem_image_of_mem _ (Ioo_subset_Icc_self ht), hx⟩)
  have hOd : ∀ s ∈ G, ∀ s' ∈ G, s ≠ s' → Disjoint (O s) (O s') := fun s hs s' hs' hne ↦ by
    refine disjoint_left.2 fun x hx hx' ↦ ?_
    have key : ∀ {a b : ChartSegment X}, b ∈ G → b ≠ a →
        Metric.infDist x (rest a) ≤ Metric.infDist x b.carrier := fun {a b} hb hab ↦
      Metric.infDist_le_infDist_of_subset ((ChartSegment.carrier_subset_carriers
        (⟨hb, hab⟩ : b ∈ G \ {a})).trans subset_union_right)
        ⟨_, left_mem_Icc.2 zero_le_one |> mem_image_of_mem b.point⟩
    exact lt_irrefl _ ((((show _ < _ from hx).trans_le (key hs' hne.symm)).trans
      hx').trans_le (key hs hne))
  -- the widths
  have hw : ∀ s, ∃ w : ℝ → ℝ, s ∈ G → ContDiffOn ℝ ∞ w (Ioo 0 1) ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      0 < w t ∧ w t ≤ t * (1 - t) ∧ ∀ u, |u| ≤ w t → s.tube (t, u) ∈ O s := fun s ↦ by
    by_cases hs : s ∈ G
    · obtain ⟨w, h₁, h₂⟩ := exists_edgeWidth ((hOo s).preimage
        s.isLocalDiffeomorph_tube.contMDiff.continuous)
        fun t ht ↦ show s.tube (t, 0) ∈ O s from (s.tube_zero t).symm ▸ hOedge s hs t ht
      exact ⟨w, fun _ ↦ ⟨h₁, h₂⟩⟩
    · exact ⟨0, fun h ↦ absurd h hs⟩
  choose w hw using hw
  set k : ℝ → ℝ := fun r ↦ Real.arctan r / (Real.pi / 2)
  have hk : ∀ r, |k r| < 1 := fun r ↦ by
    rw [abs_div, abs_of_pos Real.pi_div_two_pos, div_lt_one Real.pi_div_two_pos]
    exact abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan r, Real.arctan_lt_pi_div_two r⟩
  set sh : ChartSegment X → ℝ × ℝ → ℝ × ℝ := fun s p ↦ (p.1, w s p.1 * k p.2)
  set f : ChartSegment X → ℝ × ℝ → X := fun s p ↦ s.tube (sh s p)
  have hmem : ∀ s ∈ G, ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), f s p ∈ O s := fun s hs p hp ↦ by
    obtain ⟨hpos, -, hsub⟩ := (hw s hs).2 _ hp.1
    refine hsub _ ?_
    rw [abs_mul, abs_of_pos hpos]
    exact mul_le_of_le_one_right hpos.le (hk _).le
  refine ⟨f, fun s hs ↦ ⟨?_, ?_, ?_, fun t ↦ ?_, fun c ↦ ?_⟩, fun s hs s' hs' hne ↦ ?_⟩
  · rintro ⟨p, hp⟩
    refine (InvOn.isLocalDiffeomorphAt (n := ∞) (f := sh s)
      (g := fun q : ℝ × ℝ ↦ (q.1, Real.tan (Real.pi / 2 * (q.2 / w s q.1))))
      (U := Ioo 0 1 ×ˢ univ) (V := {q | q.1 ∈ Ioo (0 : ℝ) 1 ∧ |q.2| < w s q.1})
      ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩ (isOpen_Ioo.prod isOpen_univ) ?_ (fun q hq ↦ ?_)
      (fun q hq ↦ ⟨hq.1, mem_univ _⟩) ?_ ?_ hp).comp (K := 𝓡 2) (P := X)
      (s.isLocalDiffeomorph_tube _)
    · refine Prod.ext rfl ?_
      show Real.tan (Real.pi / 2 * (w s q.1 * k q.2 / w s q.1)) = q.2
      rw [mul_div_cancel_left₀ _ ((hw s hs).2 _ hq.1).1.ne',
        mul_div_cancel₀ _ Real.pi_div_two_pos.ne', Real.tan_arctan]
    · obtain ⟨hq₁, hq₂⟩ := hq
      have hpos := ((hw s hs).2 _ hq₁).1
      have hlt : |q.2 / w s q.1| < 1 := by rwa [abs_div, abs_of_pos hpos, div_lt_one hpos]
      refine Prod.ext rfl ?_
      show w s q.1 * k (Real.tan (Real.pi / 2 * (q.2 / w s q.1))) = q.2
      simp only [k]
      rw [Real.arctan_tan (x := Real.pi / 2 * (q.2 / w s q.1))
        (by nlinarith [(abs_lt.1 hlt).1, Real.pi_pos])
        (by nlinarith [(abs_lt.1 hlt).2, Real.pi_pos]),
        mul_div_cancel_left₀ _ Real.pi_div_two_pos.ne', mul_div_cancel₀ _ hpos.ne']
    · have := (continuousOn_snd (s := Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))).abs.sub
        ((hw s hs).1.continuousOn.comp continuousOn_fst fun q hq ↦ hq.1)
      convert this.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_univ) (isOpen_Iio (a := 0))
        using 1
      ext q
      simp
    · refine ⟨hq.1, ?_⟩
      show |w s q.1 * k q.2| < w s q.1
      rw [abs_mul, abs_of_pos ((hw s hs).2 _ hq.1).1]
      exact mul_lt_of_lt_one_right ((hw s hs).2 _ hq.1).1 (hk _)
    · exact (contDiffOn_fst.prodMk (((hw s hs).1.comp contDiffOn_fst fun q hq ↦ hq.1).mul
        ((Real.contDiff_arctan.comp contDiff_snd).div_const _).contDiffOn)).contMDiffOn
    · refine (contDiffOn_fst.prodMk fun q hq ↦ ?_).contMDiffOn
      obtain ⟨hq₁, hq₂⟩ := hq
      have hpos := ((hw s hs).2 _ hq₁).1
      have hlt : |q.2 / w s q.1| < 1 := by rwa [abs_div, abs_of_pos hpos, div_lt_one hpos]
      have hcos : 0 < Real.cos (Real.pi / 2 * (q.2 / w s q.1)) := Real.cos_pos_of_mem_Ioo
        ⟨by nlinarith [(abs_lt.1 hlt).1, Real.pi_pos],
          by nlinarith [(abs_lt.1 hlt).2, Real.pi_pos]⟩
      refine ContDiffAt.comp_contDiffWithinAt q
        (f := fun x : ℝ × ℝ ↦ Real.pi / 2 * (x.2 / w s x.1)) (Real.contDiffAt_tan.2 hcos.ne') ?_
      exact contDiffWithinAt_const.mul ((contDiffWithinAt_snd).div
        (((hw s hs).1 _ hq₁).comp q contDiffWithinAt_fst fun x hx ↦ hx.1) hpos.ne')
  · intro p hp q hq h
    have h' : sh s p = sh s q := s.injective_tube h
    obtain ⟨h₁, h₂⟩ : p.1 = q.1 ∧ w s p.1 * k p.2 = w s q.1 * k q.2 := Prod.mk.inj h'
    refine Prod.ext h₁ (Real.arctan_injective ?_)
    rw [h₁] at h₂
    exact div_left_inj' Real.pi_div_two_pos.ne' |>.1
      (mul_left_cancel₀ ((hw s hs).2 _ hq.1).1.ne' h₂)
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ hE
    have h' : Metric.infDist (f s p) s.carrier < Metric.infDist (f s p) (rest s) :=
      hmem s hs p hp
    rw [Metric.infDist_zero_of_mem (show f s p ∈ rest s from .inl hE)] at h'
    exact h'.not_ge Metric.infDist_nonneg
  · show s.tube (t, w s t * k 0) = _
    simp [k, s.tube_zero]
  · -- the closure only adds ends
    have hcont := s.isLocalDiffeomorph_tube.contMDiff.continuous
    set A : Set (ℝ × ℝ) := sh s '' (Ioo 0 1 ×ˢ Icc (-c) c)
    have hA : A ⊆ {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ |q.2| ≤ q.1 * (1 - q.1)} := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨hpos, hle, -⟩ := (hw s hs).2 _ hp.1
      refine ⟨Ioo_subset_Icc_self hp.1, ?_⟩
      show |w s p.1 * k p.2| ≤ _
      rw [abs_mul, abs_of_pos hpos]
      exact (mul_le_of_le_one_right hpos.le (hk _).le).trans hle
    have hK : IsCompact {q : ℝ × ℝ | q.1 ∈ Icc (0 : ℝ) 1 ∧ |q.2| ≤ q.1 * (1 - q.1)} := by
      refine (isCompact_Icc.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset ?_
        fun q hq ↦ ⟨hq.1, abs_le.1 ?_⟩
      · exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le continuous_snd.abs
          (continuous_fst.mul (continuous_const.sub continuous_fst)))
      · nlinarith [hq.1.1, hq.1.2, hq.2]
    refine isClosed_of_closure_subset fun x hx ↦ ?_
    have hx' : (x : X) ∈ closure (f s '' (Ioo 0 1 ×ˢ Icc (-c) c)) := map_mem_closure
      (f := (Subtype.val : (Eᶜ : Set X) → X)) continuous_subtype_val hx fun y hy ↦ hy
    rw [show f s '' (Ioo 0 1 ×ˢ Icc (-c) c) = s.tube '' A from image_comp s.tube (sh s) _] at hx'
    obtain ⟨q, hqK, hqx⟩ := closure_minimal (image_mono hA) (hK.image hcont).isClosed hx'
    have hqA : q ∈ closure A := by
      have h :=
        s.isLocalDiffeomorph_tube.isLocalHomeomorph.isOpenMap
          |>.preimage_closure_subset_closure_preimage
        (show s.tube q ∈ closure (s.tube '' A) from hqx ▸ hx')
      rwa [preimage_image_eq _ s.injective_tube] at h
    rcases eq_or_lt_of_le hqK.1.1 with h0 | h0
    · have h2 : q.2 = 0 := abs_nonpos_iff.1 (hqK.2.trans_eq (by rw [← h0, zero_mul]))
      refine absurd ?_ x.2
      rw [← hqx, show q = (0, 0) from Prod.ext h0.symm h2, s.tube_zero]
      exact (hG.ends s hs).1
    rcases eq_or_lt_of_le hqK.1.2 with h1 | h1
    · have h2 : q.2 = 0 := abs_nonpos_iff.1 (hqK.2.trans_eq (by rw [h1, sub_self, mul_zero]))
      refine absurd ?_ x.2
      rw [← hqx, show q = (1, 0) from Prod.ext h1 h2, s.tube_zero]
      exact (hG.ends s hs).2.1
    obtain ⟨hpos, hle, -⟩ := (hw s hs).2 _ ⟨h0, h1⟩
    have hc : 0 ≤ c := by
      obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨q, hqA⟩
      obtain ⟨p, hp, -⟩ := hz
      linarith [hp.2.1, hp.2.2]
    have hle' : |q.2| ≤ w s q.1 * k c := by
      refine ContinuousWithinAt.closure_le hqA continuous_snd.abs.continuousWithinAt
        ((((hw s hs).1.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨h0, h1⟩)).comp
          continuous_fst.continuousAt).mul continuousAt_const).continuousWithinAt ?_
      rintro _ ⟨p, hp, rfl⟩
      show |w s p.1 * k p.2| ≤ w s p.1 * k c
      rw [abs_mul, abs_of_pos ((hw s hs).2 _ hp.1).1]
      refine mul_le_mul_of_nonneg_left ?_ ((hw s hs).2 _ hp.1).1.le
      rw [abs_div, abs_of_pos Real.pi_div_two_pos]
      refine (div_le_div_iff_of_pos_right Real.pi_div_two_pos).2 (abs_le.2 ?_)
      rw [← Real.arctan_neg]
      exact ⟨Real.arctan_mono hp.2.1, Real.arctan_mono hp.2.2⟩
    set r := Real.tan (Real.pi / 2 * (q.2 / w s q.1))
    have hkc : k c < 1 := (abs_lt.1 (hk c)).2
    have hu : |q.2 / w s q.1| ≤ k c := by
      rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
      linarith
    have har : Real.arctan r = Real.pi / 2 * (q.2 / w s q.1) := Real.arctan_tan
      (by nlinarith [(abs_le.1 hu).1, Real.pi_pos]) (by nlinarith [(abs_le.1 hu).2, Real.pi_pos])
    have hkeq : k r = q.2 / w s q.1 := by
      simp only [k, har]
      exact mul_div_cancel_left₀ _ Real.pi_div_two_pos.ne'
    refine ⟨(q.1, r), ⟨⟨h0, h1⟩, ?_⟩, ?_⟩
    · have hkc' : Real.arctan c = Real.pi / 2 * k c :=
        (mul_div_cancel₀ _ Real.pi_div_two_pos.ne').symm
      constructor
      · refine Real.arctan_strictMono.le_iff_le.1 ?_
        rw [har, Real.arctan_neg, hkc']
        nlinarith [(abs_le.1 hu).1, Real.pi_pos]
      · refine Real.arctan_strictMono.le_iff_le.1 ?_
        rw [har, hkc']
        nlinarith [(abs_le.1 hu).2, Real.pi_pos]
    · show s.tube (q.1, w s q.1 * k r) = _
      rw [hkeq, mul_div_cancel₀ _ hpos.ne']
      exact hqx
  · refine (hOd s hs s' hs' hne).mono ?_ ?_ <;> rintro _ ⟨p, hp, rfl⟩
    exacts [hmem s hs p hp, hmem s' hs' p hp]

/-- A point off the vertices on a segment graph lies inside one of its segments. -/
theorem IsSegmentGraph.exists_point_eq {G : Set (ChartSegment X)} {E : Set X}
    (hG : IsSegmentGraph G E) {x : X} (hx : x ∈ ChartSegment.carriers G) (hxE : x ∉ E) :
    ∃ s ∈ G, ∃ t ∈ Ioo (0 : ℝ) 1, s.point t = x := by
  obtain ⟨s, hs, t, ht, rfl⟩ := ChartSegment.mem_carriers.1 hx
  exact ⟨s, hs, t, ⟨ht.1.lt_of_ne fun h ↦ hxE (h ▸ (hG.ends s hs).1),
    ht.2.lt_of_ne fun h ↦ hxE (h ▸ (hG.ends s hs).2.1)⟩, rfl⟩

/-- The complement of a segment graph in a connected compact surface consists of finitely many
planes. -/
theorem IsSegmentGraph.exists_cells [T2Space X] [IsManifold (𝓡 2) ∞ X] [CompactSpace X]
    [ConnectedSpace X] {G : Set (ChartSegment X)} {E : Set X} (hG : IsSegmentGraph G E) :
    ∃ K : Set (Set X), K.Finite ∧ (∀ C ∈ K, IsOpen C ∧ Nonempty (C ≃ₜ ℝ × ℝ)) ∧
      K.PairwiseDisjoint id ∧ ⋃₀ K = (ChartSegment.carriers G)ᶜ := by
  set W := (ChartSegment.carriers G)ᶜ with hW
  -- a plane is a whole component
  have hplane : ∀ x ∈ W, IsOpen (connectedComponentIn W x) ∧
      Nonempty (connectedComponentIn W x ≃ₜ ℝ × ℝ) ∧
      closure (connectedComponentIn W x) \ connectedComponentIn W x ⊆
        ChartSegment.carriers G := fun x hx ↦ by
    obtain ⟨C, hCo, hxC, ⟨φ⟩, hCd, hCc⟩ := hG.exists_plane x hx
    have hCW : C ⊆ W := fun y hy h ↦ disjoint_left.1 hCd hy h
    have hCp : IsPreconnected C := isPreconnected_iff_preconnectedSpace.2
      (φ.symm.surjective.denseRange.preconnectedSpace φ.symm.continuous)
    have heq : connectedComponentIn W x = C := by
      refine Subset.antisymm ?_ (hCp.subset_connectedComponentIn hxC hCW)
      refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hCo
        ⟨x, mem_connectedComponentIn hx, hxC⟩ fun y hy ↦ by_contra fun hyC ↦ ?_
      exact connectedComponentIn_subset W x hy.2 (hCc ⟨hy.1, hyC⟩)
    rw [heq]
    exact ⟨hCo, ⟨φ⟩, hCc⟩
  obtain ⟨f, hf, hfd⟩ := hG.exists_bands
  -- the sides of the edges avoid the graph
  have hside : ∀ s ∈ G, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ r, r ≠ 0 →
      f s (t, r) ∈ W := fun s hs t ht r hr h ↦ by
    obtain ⟨hd, hi, hE, h0, -⟩ := hf s hs
    have hm : f s (t, r) ∈ f s '' (Ioo 0 1 ×ˢ univ) := mem_image_of_mem _ ⟨ht, mem_univ r⟩
    obtain ⟨s', hs', t', ht', he⟩ := hG.exists_point_eq h (disjoint_left.1 hE hm)
    obtain ⟨-, -, -, h0', -⟩ := hf s' hs'
    rw [← h0'] at he
    rcases eq_or_ne s' s with rfl | hne
    · exact hr (congrArg Prod.snd (hi ⟨ht', mem_univ _⟩ ⟨ht, mem_univ _⟩ he)).symm
    · exact disjoint_left.1 (hfd s' hs' s hs hne) ⟨_, ⟨ht', mem_univ _⟩, he⟩ hm
  set K := connectedComponentIn W '' W
  have hfin : K.Finite := by
    have hfin' : (⋃ s ∈ G, ({connectedComponentIn W (f s (1 / 2, 1)),
        connectedComponentIn W (f s (1 / 2, -1))} : Set (Set X))).Finite :=
      hG.finite.biUnion fun s _ ↦ by simp
    refine hfin'.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hCo, -, hCc⟩ := hplane x hx
    set C := connectedComponentIn W x
    obtain ⟨y, ⟨hyc, hyE⟩, hyC⟩ : ∃ y ∈ closure C ∩ Eᶜ, y ∉ C := by
      by_contra! h
      obtain ⟨v, hv⟩ := hG.nonempty_vertices
      obtain ⟨s, hs, -⟩ := ChartSegment.mem_carriers.1 (hG.subset_carriers hv)
      have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        norm_num
      have hsub : Eᶜ ⊆ C := (isPreconnected_compl_finite (M := X) hrank
        hG.finite_vertices).subset_of_closure_inter_subset hCo
          ⟨x, fun hxE ↦ hx (hG.subset_carriers hxE), mem_connectedComponentIn hx⟩
          fun y hy ↦ h y hy
      have hm : s.point (1 / 2) ∈ s.point '' Ioo (0 : ℝ) 1 :=
        mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
      exact connectedComponentIn_subset W x (hsub (disjoint_left.1 (hG.ends s hs).2.2 hm))
        (ChartSegment.carrier_subset_carriers hs (image_mono Ioo_subset_Icc_self hm))
    obtain ⟨s, hs, t, ht, rfl⟩ := hG.exists_point_eq (hCc ⟨hyc, hyC⟩) hyE
    obtain ⟨hd, -, -, h0, -⟩ := hf s hs
    have hstrip : IsOpen (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
    obtain ⟨_, ⟨⟨t', r⟩, ⟨ht', -⟩, rfl⟩, hzC⟩ := mem_closure_iff.1 hyc _
      (hd.isOpen_image hstrip subset_rfl) ⟨(t, 0), ⟨ht, mem_univ _⟩, h0 t⟩
    have hr : r ≠ 0 := fun h ↦ connectedComponentIn_subset W x hzC <| by
      rw [h, h0]
      exact ChartSegment.carrier_subset_carriers hs ⟨t', Ioo_subset_Icc_self ht', rfl⟩
    have key : ∀ S : Set ℝ, Convex ℝ S → (∀ u ∈ S, u ≠ 0) → r ∈ S → ∀ u ∈ S,
        C = connectedComponentIn W (f s (1 / 2, u)) := by
      intro S hS hS0 hrS u hu
      have hc : IsPreconnected (f s '' (Ioo (0 : ℝ) 1 ×ˢ S)) :=
        ((convex_Ioo 0 1).prod hS).isPreconnected.image _ fun q hq ↦
          (hd.isLocalHomeomorphOn.continuousAt ⟨hq.1, mem_univ _⟩).continuousWithinAt
      have hm := hc.subset_connectedComponentIn (F := W) ⟨(t', r), ⟨ht', hrS⟩, rfl⟩ (by
        rintro _ ⟨q, hq, rfl⟩
        exact hside s hs q.1 hq.1 q.2 (hS0 _ hq.2))
      rw [← connectedComponentIn_eq (hm ⟨(1 / 2, u), ⟨⟨by norm_num, by norm_num⟩, hu⟩, rfl⟩)]
      exact connectedComponentIn_eq hzC
    rcases hr.lt_or_gt with hr | hr
    · exact mem_iUnion₂.2 ⟨s, hs, .inr (key (Iio 0) (convex_Iio 0) (fun _ hu ↦ ne_of_lt hu) hr _
        (by norm_num : (-1 : ℝ) < 0))⟩
    · exact mem_iUnion₂.2 ⟨s, hs, .inl (key (Ioi 0) (convex_Ioi 0) (fun _ hu ↦ ne_of_gt hu) hr _
        (by norm_num : (0 : ℝ) < 1))⟩
  refine ⟨K, hfin, ?_, ?_, Subset.antisymm (sUnion_subset ?_) fun x hx ↦
    ⟨_, mem_image_of_mem _ hx, mem_connectedComponentIn hx⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(hplane x hx).1, (hplane x hx).2.1⟩
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    refine disjoint_left.2 fun z hzx hzy ↦ hne ?_
    exact (connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm
  · rintro _ ⟨x, -, rfl⟩
    exact connectedComponentIn_subset W x

end Canon
