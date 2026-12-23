/-
Near every topological graph there are piecewise-linear graphs.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Approximation
import Canon.Lemmas.Links5.Proofs.StringNet.LimitClass
import Canon.Lemmas.Links5.Proofs.StringNet.ReparamRel

/-!
# Piecewise-linear graphs near a topological one

Near every topological graph there are piecewise-linear graphs isotopic to it: small moves make its
vertices and edges piecewise linear, and new parameters of the edges, which fix many times, make the
parameters so. Where the graph is piecewise linear already it may be kept as it is.

## Main results

* `Links5.eventually_exists_pieces`: around the pieces of a fine subdivision of a path.
* `Links5.StringNet.frequently_nearby`: piecewise-linear graphs near a topological one.
-/

open CategoryTheory MonoidalCategory Set Filter Topology Uniformity
open scoped Manifold

namespace Links5

/-- Around the pieces of a path that belong to a fine subdivision of `[0, 1]` there are open sets
whose products with the pieces of `[0, 1]` lie in a given neighbourhood of the graph. -/
theorem eventually_exists_pieces {Y : Type*} [TopologicalSpace Y] {f : ℝ → Y}
    (hf : ContinuousOn f (Icc 0 1)) {O : Set (ℝ × Y)} (hO : IsOpen O)
    (hfO : ∀ t ∈ Icc (0 : ℝ) 1, (t, f t) ∈ O) :
    ∀ᶠ N : ℕ in atTop, ∃ W : ℕ → Set Y, (∀ i, IsOpen (W i)) ∧ ∀ i : ℕ,
      MapsTo f (Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N) ∩ Icc 0 1) (W i) ∧
      (Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N) ∩ Icc 0 1) ×ˢ W i ⊆ O := by
  have h : {p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 | ((p.2 : ℝ), f p.1) ∈ O} ∈ 𝓤 (Icc (0 : ℝ) 1) := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    refine (hO.preimage ((continuous_subtype_val.comp continuous_snd).prodMk
      (hf.domRestrict.comp continuous_fst))).mem_nhdsSet.2 ?_
    rintro ⟨t, t'⟩ (rfl : t = t')
    exact hfO t t.2
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_uniformity_dist.1 h
  obtain ⟨n, hn⟩ := exists_nat_gt δ⁻¹
  filter_upwards [eventually_ge_atTop n] with N hN
  have hN' : δ⁻¹ < N := hn.trans_le (Nat.cast_le.2 hN)
  refine ⟨fun i => {y | ∀ t ∈ Icc ((i : ℝ) / N) ((i + 1 : ℝ) / N) ∩ Icc 0 1, (t, y) ∈ O},
    fun i => isOpen_iff_eventually.2 fun y hy => ?_, fun i => ⟨fun s hs t ht => ?_, fun p hp =>
      hp.2 _ hp.1⟩⟩
  · refine (isCompact_Icc.inter isCompact_Icc).eventually_forall_of_forall_eventually fun t ht => ?_
    exact (continuous_swap.tendsto _).eventually (hO.mem_nhds (hy t ht))
  · refine hδO (a := ⟨s, hs.2⟩) (b := ⟨t, ht.2⟩) ?_
    have h1 : (1 : ℝ) / N < δ := by
      rw [one_div]
      exact inv_lt_of_inv_lt₀ hδ hN'
    have h2 : ((i : ℝ) + 1) / N = i / N + 1 / N := add_div _ _ _
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
    constructor
    · linarith [hs.1.2, ht.1.1]
    · linarith [hs.1.1, ht.1.2]

namespace StringNet

open BordismPresentation.StringNet (SurfaceOrientation GraphData ColouredGraph)
open BordismPresentation.StringNets (mapData isPLMap_congr)
open Canon.StringNet (IsMoveFamily)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U F O : Set S}
  {G : Canon.StringNet.ColouredGraph (topOrientation σ) U
    (∅ : Canon.StringNet.BoundaryValue S C)} {D : GraphData C S}

/-- **Near every topological graph there are piecewise-linear graphs** isotopic to it. In a closed
set near which the graph is piecewise linear nothing changes. -/
theorem frequently_nearby (hU : IsOpen U) (hD : G.toGraphData = topData D) (hF : IsClosed F)
    (hO : IsOpen O) (hFO : F ⊆ O) (hDO : IsPLIn σ U O D) :
    ∃ᶠ p in nearby F (D.vertex, D.edge), ∃ (Γ : ColouredGraph C σ U)
      (Q : Canon.StringNet.ColouredGraph (topOrientation σ) U ∅), Γ.toGraphData = placed D p ∧
        IsIsotopicRel F G Q ∧ IsIsotopicRel F Q (topGraph Γ) := by
  have := σ.t2Space
  refine frequently_iff.2 fun {s} hs => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := mem_prod_iff.1 (mem_inf_principal.1 hs)
  rw [nhds_pi] at ha
  obtain ⟨I, -, V, hV, hVa⟩ := mem_pi.1 ha
  obtain ⟨J, -, t, ht, htb⟩ := mem_pi.1 hb
  choose Ω hΩ hfΩ hΩt using fun e => eventually_closeOn.1 (ht e)
  have hc := G.continuousOn_edge
  rw [hD] at hc
  -- a move that fixes a neighbourhood of the part of the graph in `F`
  obtain ⟨K, hK, hFK, hKO, hFK'⟩ := exists_isClosed_between hF hO hFO
    (isCompact_iUnion fun e => isCompact_Icc.image_of_continuousOn (hc e))
  obtain ⟨N, hW, hN⟩ := ((eventually_all.2 fun e => eventually_exists_pieces (hc e) (hΩ e)
    (hfΩ e)).and (eventually_gt_atTop 0)).exists
  choose W hWo hW using hW
  obtain ⟨H, m, hm, hH, hHK, hHV, hHW, hstar, hpl⟩ := exists_isMoveFamily_pl hU G hD hK
    (fun v hv => hDO.star v (hKO hv)) (fun e r hr h => hDO.isPLNear hO (hc e) hr (hKO h)) hN hV hWo
    fun e i => (hW e i).1
  have hH' : IsMoveFamily (topOrientation σ) U
      (range (∅ : Canon.StringNet.BoundaryValue S C).point) H := by
    rwa [show range (∅ : Canon.StringNet.BoundaryValue S C).point = ∅ from
      @range_eq_empty S (Fin 0) _ _]
  have hback : ∀ x, H 1 x ∈ K → H 1 x = x := fun x hx => (hH.isMove 1).injective (hHK 1 _ hx)
  have hD' : (G.mapMove (hH'.isMove 1)).toGraphData = topData (mapData (H 1) D) :=
    congrArg (fun E : Canon.StringNet.GraphData ∅ => E.map (H 1)) hD
  -- new parameters, which fix the times of a fine division
  have hpl' : ∀ e, IsPLBetween ((mapData (H 1) D).edge e) 0 1 := fun e => by
    obtain ⟨φ, hφ, -, hφp, -⟩ := exists_timeChange (Nat.mul_pos hN hm) (hpl e)
    exact ⟨φ, hφ.zero, hφ.one, hφ.strictMonoOn, hφ.continuousOn, hφp⟩
  have hiso : ∀ᶠ n : ℕ in atTop, _ := eventually_exists_isIsotopicRel _ hD' hpl' hstar hF (K := K)
    (fun e r hr h => by
      have h1 : H 1 (D.edge e r) = D.edge e r := hback _ (hFK h)
      change H 1 (D.edge e r) ∈ _ at h
      change H 1 (D.edge e r) ∈ _
      rw [h1] at h ⊢
      exact hFK' ⟨h, mem_iUnion.2 ⟨e, r, hr, rfl⟩⟩)
    fun e x y hxy h => isPLMap_congr (hDO.edge e x y hxy fun r hr =>
      hKO (hback _ (h hr) ▸ h hr)) fun r hr => hback _ (h hr)
  have hlim : Tendsto (fun n => N * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hN) tendsto_id
  obtain ⟨n, ⟨Γ, φ, hΓ, hφ, hiso⟩, hn⟩ :=
    ((hlim.eventually hiso).and (eventually_gt_atTop 0)).exists
  have hiso' := isIsotopicRel_mapMove G hH' fun t x hx => hHK t x (hFK hx)
  refine ⟨(fun v => H 1 (D.vertex v), fun e => H 1 ∘ D.edge e ∘ φ e),
    hab (mk_mem_prod (hVa fun v _ => hHV v) (htb fun e _ => hΩt e _ fun x hx => ?_)) ?_,
    Γ, _, hΓ, hiso', hiso⟩
  · have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have hφN : ∀ i ≤ N, φ e ((i : ℝ) / N) = (i : ℝ) / N := fun i hi => by
      have h := (hφ e).2 (i * n) (Nat.mul_le_mul_right n hi)
      rwa [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hn.ne')] at h
    obtain ⟨i, hi, hxi⟩ := exists_window hN hx
    have hI : ∀ j ≤ N, (j : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun j hj =>
      ⟨by positivity, (div_le_one hN').2 (Nat.cast_le.2 hj)⟩
    have h1 := (hφ e).1.strictMonoOn.monotoneOn (hI i hi.le) hx hxi.1
    have h2 := (hφ e).1.strictMonoOn.monotoneOn hx (hI (i + 1) hi) (by exact_mod_cast hxi.2)
    rw [hφN i hi.le] at h1
    rw [hφN (i + 1) hi, Nat.cast_succ] at h2
    exact (hW e i).2 ⟨⟨hxi, hx⟩, hHW e i ⟨⟨h1, h2⟩, (hφ e).1.mapsTo hx⟩⟩
  · exact (hiso'.sameIn hD hD').trans (hiso.sameIn hD' (congrArg topData hΓ))

end StringNet

end Links5
