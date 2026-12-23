import Canon.Other.Proofs.Floer.Heegaard.Moves
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Pants
import Canon.Other.Proofs.Lemmas.Topology.ComponentSwap
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# The band slide as moves of diagrams

At a site the slid system is that of a diagram two beta moves away: the circle is set aside to a
parallel and then slid over the other one, across the pants. The parts off the new beta circles
keep one base point each, as the pants are connected and have no base point.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.isHandleslide_parallel`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.existsUnique_base_slidSystem`;
* `Canon.Floer.Heegaard.PointedHeegaardDiagram.exists_slideMove_of_site`.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

open Slide

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}
  (site : H.SlideSite o) {δ : ℝ}

/-- The parallel lies in the domain of the site. -/
theorem parallel_mem {x : ℝ} (hδ : 0 < δ) : ((x, -δ) : ℝ × ℝ) ∈ bridgeDomain site.width :=
  Or.inl (by show -δ < 1; linarith)

/-- The beta curves of the parallel system, in the site. -/
theorem mem_betaUnion_parallelSystem_iff (hd : Pairwise (Disjoint on H.beta)) (hδ : 0 < δ)
    {q : ℝ × ℝ} (hq : q ∈ bridgeDomain site.width) :
    site.map q ∈ (site.parallelSystem δ).betaUnion ↔ q.2 = -δ ∨ q.2 = 3 := by
  simp only [betaUnion, parallelSystem, beta_triple, mem_iUnion]
  constructor
  · rintro ⟨l, hl⟩
    by_cases h : l = site.src
    · subst h
      rw [update_self] at hl
      obtain ⟨x, hx⟩ := hl
      exact Or.inl ((site.map_eq_map_iff (site.parallel_mem hδ) hq).1 hx).1.symm
    rw [update_of_ne h] at hl
    rcases (site.beta_iff q hq).1 (mem_iUnion.2 ⟨l, hl⟩) with h0 | h3
    · exact absurd site.map_mem_beta_src fun hs => Set.disjoint_left.1 (hd h) hl
        (show site.map q ∈ H.beta site.src by rw [show q = (q.1, 0) from Prod.ext rfl h0]; exact hs)
    · exact Or.inr h3
  · rintro (hy | h3)
    · exact ⟨site.src, by rw [update_self]; exact ⟨q.1, by rw [← hy]⟩⟩
    · refine ⟨site.over, ?_⟩
      rw [update_of_ne site.src_ne_over.symm, show q = (q.1, 3) from Prod.ext rfl h3]
      exact site.map_mem_beta_over

variable [T2Space S]

/-- The slid system is a handleslide of the parallel one. -/
theorem isHandleslide_parallel (hd : Pairwise (Disjoint on H.beta)) (hδ : 0 < δ) :
    (site.parallelSystem δ).IsHandleslide site.slidSystem := by
  have hconn : ∀ c : ℝ, c < 1 ∨ 2 < c → IsConnected (range fun x => site.map (x, c)) := fun c hc =>
    isConnected_range (site.continuousOn_map.comp_continuous (by fun_prop)
      fun x => hc.imp id Or.inl)
  refine ⟨rfl, Or.inr ⟨⟨site.over, site.src, site.src_ne_over.symm, fun l hl => ?_,
    site.pantsImage δ, site.nonempty_homeomorph_pantsImage hδ, ?_, ?_, fun l ho hs => ?_,
    ?_, ?_, ?_⟩, rfl⟩⟩ <;> simp only [parallelSystem, slidSystem, beta_triple, base_triple,
      update_self]
  · rw [update_of_ne hl, update_of_ne hl]
  · rw [site.image_manifoldBoundary_pantsImage hδ, update_of_ne site.src_ne_over.symm]
  · rw [Set.disjoint_right]
    rintro _ ⟨i, rfl⟩
    exact site.base_notMem_pantsImage i
  · rw [update_of_ne hs]
    exact site.disjoint_pantsImage_beta hd hs ho
  · rw [update_of_ne site.src_ne_over.symm, ← site.range_over]
    exact hconn 3 (Or.inr (by norm_num))
  · exact hconn (-δ) (Or.inl (by linarith))
  · exact isConnected_range site.contMDiff_slidParam.continuous

/-- After the slide each part off the beta circles still has exactly one base point. -/
theorem existsUnique_base_slidSystem (hd : Pairwise (Disjoint on H.beta))
    (hB : ∀ i, IsCompact (H.beta i)) (hδ : 0 < δ) (hδ' : δ < 1 / 2)
    (hw : ∀ i, H.base i ∉ (site.parallelSystem δ).betaUnion)
    (hu : ∀ z ∈ ((site.parallelSystem δ).betaUnion)ᶜ,
      ∃! i, H.base i ∈ connectedComponentIn ((site.parallelSystem δ).betaUnion)ᶜ z) :
    ∀ z ∈ (site.slidSystem.betaUnion)ᶜ,
      ∃! i, site.slidSystem.base i ∈ connectedComponentIn (site.slidSystem.betaUnion)ᶜ z := by
  have : LocallyConnectedSpace S :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hr := site.width_pos
  have hr' := site.width_le
  set B := (site.parallelSystem δ).betaUnion with hB'
  set C := site.slidSystem.betaUnion with hC
  set Z := (B ∪ site.pantsImage δ)ᶜ with hZdef
  have hpants : pants site.width δ ⊆ bridgeDomain site.width := site.pants_subset_bridgeDomain
  have hBc : IsClosed B := by
    refine isClosed_iUnion_of_finite fun l => ?_
    simp only [parallelSystem, beta_triple]
    by_cases h : l = site.src
    · subst h
      rw [update_self]
      exact ((show Periodic (fun x => site.map (x, -δ)) 1 from fun x =>
        site.periodic x (-δ)).compact_of_continuous one_ne_zero
            (site.continuousOn_map.comp_continuous
          (by fun_prop) fun x => site.parallel_mem hδ)).isClosed
    · rw [update_of_ne h]
      exact (hB l).isClosed
  have hZopen : IsOpen Z := (hBc.union site.isCompact_pantsImage.isClosed).isOpen_compl
  -- a point of the site outside the pants is inside a loop or below the parallel
  have hout : ∀ q, q ∈ bridgeDomain site.width → -(1 / 2) < q.2 → q.2 < 3 →
      site.map q ∈ Z → q ∈ openHole site.width ∨ q.2 < -δ := fun q hq h1 h2 hz => by
    by_contra! h
    exact hz (Or.inr (mem_image_of_mem _ ⟨⟨h.2, h2.le⟩, h.1⟩))
  have hinZ : ∀ q, q ∈ bridgeDomain site.width → q.2 ≠ -δ → q.2 ≠ 3 →
      (q ∈ openHole site.width ∨ q.2 < -δ) → site.map q ∈ Z := fun q hq h1 h2 h => by
    rintro (hb | ⟨p, hp, hpq⟩)
    · exact ((site.mem_betaUnion_parallelSystem_iff hd hδ hq).1 hb).elim h1 h2
    · obtain ⟨hy, n, hn⟩ := (site.map_eq_map_iff (hpants hp) hq).1 hpq
      rcases h with h | h
      · refine hp.2 ?_
        rw [show q = (p.1 + n, p.2) from Prod.ext hn hy.symm] at h
        exact (add_int_mem_openHole n).1 h
      · linarith [hp.1.1]
  -- the slid circle and the circle over which it slides lie in the pants
  have hCsub : C ⊆ B ∪ site.pantsImage δ := fun z hz => by
    obtain ⟨l, hl⟩ := mem_iUnion.1 hz
    simp only [slidSystem, beta_triple] at hl
    by_cases h : l = site.src
    · rw [h, update_self] at hl
      exact Or.inr (Set.image_subset_iff.2 (fun p _ => p.2)
        ((site.image_manifoldBoundary_pantsImage hδ).symm.subset (Or.inr hl)))
    · refine Or.inl (mem_iUnion.2 ⟨l, ?_⟩)
      rw [update_of_ne h] at hl
      simpa [parallelSystem, update_of_ne h] using hl
  have hpants' : ∀ y ∈ Cᶜ, y ∉ Z → y ∈ site.pantsImage δ := fun y hy hyZ => by
    by_contra hp
    obtain ⟨l, hl⟩ := mem_iUnion.1 (show y ∈ B by simpa [hZdef, hp] using hyZ)
    simp only [parallelSystem, beta_triple] at hl
    by_cases h : l = site.src
    · rw [h, update_self] at hl
      exact hp (Set.image_subset_iff.2 (fun p _ => p.2)
        ((site.image_manifoldBoundary_pantsImage hδ).symm.subset (Or.inl (Or.inr hl))))
    · rw [update_of_ne h] at hl
      exact hy (mem_iUnion.2 ⟨l, by simpa [slidSystem, update_of_ne h] using hl⟩)
  set W : Set (ℝ × ℝ) := univ ×ˢ Ioo (-(1 / 2)) (-δ)
  have hWdom : W ⊆ bridgeDomain site.width := fun q hq =>
    Or.inl (by show q.2 < 1; linarith [hq.2.2])
  have hout' : ∀ q, q ∈ pantsInterior site.width (-(1 / 2)) → site.map q ∈ Cᶜ := fun q hq hc => by
    have hqd := pantsInterior_subset hr hr' _ hq
    rcases (site.mem_betaUnion_slidSystem_iff hd hqd).1 hc with h | h
    · linarith [hq.1.2]
    · exact hq.2 ((mem_closedHole_iff hr hr').2 (Or.inr ((site.mem_slidCircle_iff hqd).1 h)))
  have hstrip : ∀ c : ℝ, IsOpen {q : ℝ × ℝ | c < q.2 ∧ q.2 < 3} := fun c =>
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  refine existsUnique_mem_connectedComponentIn_of_swap hZopen
    (compl_subset_compl.2 subset_union_left) (compl_subset_compl.2 hCsub)
    ((isPreconnected_holeWindow hr hr').image site.map
      (site.continuousOn_map.mono fun q hq => hq.1.2)) ?_ ?_
    ((isPreconnected_univ.prod isPreconnected_Ioo).image site.map
      (site.continuousOn_map.mono hWdom)) ?_ ?_ ?_
    (fun i h => h.elim (hw i) (site.base_notMem_pantsImage i)) hu
  · rintro _ ⟨q, ⟨⟨hq, hd'⟩, -⟩, rfl⟩
    have := (loopLow_mem_Icc hr q.1).1
    have := (loopHigh_mem_Icc hr q.1).2
    exact hinZ q hd' (by linarith [hq.1]) (by linarith [hq.2]) (Or.inl hq)
  · rintro p ⟨hpB, hpZ⟩
    obtain ⟨q, hq, rfl⟩ : p ∈ site.pantsImage δ := by
      simpa [hZdef, show p ∉ B from hpB] using hpZ
    have hy1 : q.2 ≠ -δ := fun h =>
      hpB ((site.mem_betaUnion_parallelSystem_iff hd hδ (hpants hq)).2 (Or.inl h))
    have hy2 : q.2 ≠ 3 := fun h =>
      hpB ((site.mem_betaUnion_parallelSystem_iff hd hδ (hpants hq)).2 (Or.inr h))
    filter_upwards [(site.isOpen_image ((isOpen_bridgeDomain _).inter (hstrip (-δ)))
      inter_subset_left).mem_nhds ⟨q, ⟨hpants hq, lt_of_le_of_ne hq.1.1 (Ne.symm hy1),
        lt_of_le_of_ne hq.1.2 hy2⟩, rfl⟩]
    rintro _ ⟨p, ⟨hp, hp1, hp2⟩, rfl⟩ hz
    obtain ⟨n, hn⟩ := exists_int_sub_mem_holeWindow hr hr'
      ⟨(hout p hp (by linarith) hp2 hz).resolve_right (by linarith), hp⟩
    exact ⟨_, hn, by rw [← site.map_add_int (p.1 - n) p.2 n, sub_add_cancel]⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact hinZ q (hWdom hq) hq.2.2.ne (by linarith [hq.2.2]) (Or.inr hq.2.2)
  · rintro p ⟨hpC, hpZ⟩
    obtain ⟨q, hq, rfl⟩ : p ∈ site.pantsImage δ := hpants' p hpC hpZ
    have hy2 : q.2 ≠ 3 := fun h =>
      hpC ((site.mem_betaUnion_slidSystem_iff hd (hpants hq)).2 (Or.inl h))
    have hqi : q ∈ pantsInterior site.width (-(1 / 2)) :=
      ⟨⟨by linarith [hq.1.1], lt_of_le_of_ne hq.1.2 hy2⟩, fun h =>
        ((mem_closedHole_iff hr hr').1 h).elim hq.2 fun hl =>
          hpC ((site.mem_betaUnion_slidSystem_iff hd (hpants hq)).2
            (Or.inr ((site.mem_slidCircle_iff (hpants hq)).2 hl)))⟩
    filter_upwards [(site.isOpen_image (isOpen_pantsInterior hr hr' _)
      (pantsInterior_subset hr hr' _)).mem_nhds ⟨q, hqi, rfl⟩]
    rintro _ ⟨p, hp, rfl⟩ hz
    refine ⟨p, ⟨trivial, hp.1.1, ?_⟩, rfl⟩
    exact (hout p (pantsInterior_subset hr hr' _ hp) hp.1.1 hp.1.2 hz).resolve_left fun h =>
      hp.2 ((mem_closedHole_iff hr hr').2 (Or.inl h))
  · intro y hy
    by_cases hyZ : y ∈ Z
    · exact ⟨y, mem_connectedComponentIn hy, hyZ⟩
    have hmid : ((0 : ℝ), (-(1 / 2) - δ) / 2) ∈ pantsInterior site.width (-(1 / 2)) :=
      ⟨⟨by show -(1 / 2) < (-(1 / 2) - δ) / 2; linarith,
        by show (-(1 / 2) - δ) / 2 < 3; linarith⟩, fun h => by
          linarith [h.2.1, (loopLow_mem_Icc hr (0 : ℝ)).1]⟩
    refine ⟨_, ?_, hinZ _ (pantsInterior_subset hr hr' _ hmid)
      (by show (-(1 / 2) - δ) / 2 ≠ -δ; linarith) (by show (-(1 / 2) - δ) / 2 ≠ 3; linarith)
      (Or.inr (by show (-(1 / 2) - δ) / 2 < -δ; linarith))⟩
    obtain ⟨q, hq, rfl⟩ : y ∈ site.pantsImage δ := hpants' y hy hyZ
    have hqi : q ∈ pantsInterior site.width (-(1 / 2)) :=
      ⟨⟨by linarith [hq.1.1], lt_of_le_of_ne hq.1.2 fun h =>
        hy ((site.mem_betaUnion_slidSystem_iff hd (hpants hq)).2 (Or.inl h))⟩, fun h =>
        ((mem_closedHole_iff hr hr').1 h).elim hq.2 fun hl =>
          hy ((site.mem_betaUnion_slidSystem_iff hd (hpants hq)).2
            (Or.inr ((site.mem_slidCircle_iff (hpants hq)).2 hl)))⟩
    exact ((isPreconnected_pantsInterior hr hr' (by norm_num)).image site.map
      (site.continuousOn_map.mono (pantsInterior_subset hr hr' _))).subset_connectedComponentIn
        ⟨q, hqi, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hout' p hp) ⟨_, hmid, rfl⟩

end Canon.Floer.Heegaard.CurveSystem.SlideSite

namespace Canon.Floer.Heegaard.PointedHeegaardDiagram

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

open CurveSystem

/-- At a site the slid system is that of a diagram reached by beta moves. -/
theorem exists_slideMove_of_site (H : PointedHeegaardDiagram)
    (site : H.curves.SlideSite H.orientation) :
    ∃ H', H.IsCurveChange site.slidSystem H' ∧ Relation.ReflTransGen IsBetaMove H H' := by
  obtain ⟨δ, hδ, hδ', H₁, ⟨hα, hβ, hαd, hβd, ht, hw, hwα, hwβ, rfl⟩, hm₁⟩ :=
    H.exists_parallelMove site
  have hA : ∀ i, IsCompact (H.curves.alpha i) := fun i => by
    obtain ⟨f, hf, hr⟩ := H.alpha_circle i
    exact hr ▸ isCompact_range hf.contMDiff.continuous
  have hB : ∀ i, IsCompact (H.curves.beta i) := fun i => by
    obtain ⟨f, hf, hr⟩ := H.beta_circle i
    exact hr ▸ isCompact_range hf.contMDiff.continuous
  have hwc : ∀ i, site.slidSystem.base i ∈ site.slidSystem.complement := fun i => by
    rintro (h | h)
    · exact H.base_mem_complement i (Or.inl h)
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    simp only [SlideSite.slidSystem, beta_triple] at hl
    by_cases hs : l = site.src
    · rw [hs, update_self] at hl
      exact site.base_notMem_slidCircle i hl
    · rw [update_of_ne hs] at hl
      exact H.base_mem_complement i (Or.inr (mem_iUnion.2 ⟨l, hl⟩))
  refine ⟨{ H with
      curves := site.slidSystem
      alpha_circle := H.alpha_circle
      beta_circle := site.exists_embedding_slidSystem H.beta_circle
      alpha_disjoint := H.alpha_disjoint
      beta_disjoint := site.pairwise_disjoint_slidSystem H.beta_disjoint
      isTransverse := site.isTransverse_slidSystem H.isTransverse hA hB H.beta_disjoint
      base_mem_complement := hwc
      existsUnique_base_alpha := H.existsUnique_base_alpha
      existsUnique_base_beta := site.existsUnique_base_slidSystem H.beta_disjoint hB hδ hδ'
        (fun i h => hw i (Or.inr h)) hwβ },
    ⟨_, _, _, _, _, _, _, _, rfl⟩, Relation.ReflTransGen.tail (.single hm₁) ?_⟩
  exact ⟨site.slidSystem, ⟨_, _, _, _, _, _, _, _, rfl⟩, rfl,
    Or.inr (site.isHandleslide_parallel H.beta_disjoint hδ)⟩

end Canon.Floer.Heegaard.PointedHeegaardDiagram

end
