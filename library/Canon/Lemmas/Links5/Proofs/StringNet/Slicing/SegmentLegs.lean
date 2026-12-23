/-
The legs of a graph that consists of straight pieces in a disc.
-/
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.LegKeys
import Canon.Lemmas.Links5.Proofs.StringNet.TopGraph

/-!
# Legs of straight pieces

In a disc a graph may consist of straight pieces of edges. Where such a piece ends on the side of
the disc and no other piece is near, the graph has a leg.

## Main definitions and results

* `Links5.StringNet.IsMadeOf`: the graph consists of given pieces.
* `Links5.StringNet.IsMadeOf.isLegAt`: the legs.
-/

open CategoryTheory MonoidalCategory Set Filter Topology
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets
open Canon.StringNet.SlicedNet (Segment endSegment)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : Type s} [TopologicalSpace S] {h : ℂ → S} {𝓢 : List (Segment C)}

/-- In the disc `h` the graph consists of the straight pieces `𝓢` of edges. -/
structure IsMadeOf (G : GraphData C S) (h : ℂ → S) (𝓢 : List (Segment C)) : Prop where
  /-- The pieces lie in the square. -/
  path_mem : ∀ s ∈ 𝓢, ∀ t ∈ Icc (0 : ℝ) 1, s.path t ∈ unitSquare
  /-- They are pieces of edges. -/
  segment : ∀ s ∈ 𝓢, ∃ e φ, (topData G).RunsAlong h s e φ
  /-- The edges meet the disc in them alone. -/
  edge_mem : ∀ e, ∀ t ∈ Icc (0 : ℝ) 1, G.edge e t ∈ h '' unitSquare →
    ∃ s ∈ 𝓢, ∃ u ∈ Icc (0 : ℝ) 1, G.edge e t = h (s.path u)

variable [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S}

/-- Near the end of a piece where no other piece is, the edge is in the disc at the times of this
piece. -/
theorem IsMadeOf.eventually_mem {G : ColouredGraph C σ U'} (hM : IsMadeOf G.toGraphData h 𝓢)
    (hd : IsEmbeddedDisc σ U h) {s : Segment C} (hs : s ∈ 𝓢) {e : Fin G.numEdges} {φ : ℝ → ℝ}
    (hφ : (topData G.toGraphData).RunsAlong h s e φ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hone : ∀ s' ∈ 𝓢, ∀ t ∈ Icc (0 : ℝ) 1, s'.path t = s.path r → s' = s)
    (hv : ∀ v, G.vertex v ≠ h (s.path r)) :
    φ r ∈ Ioo (0 : ℝ) 1 ∧ ∀ᶠ t in 𝓝 (φ r), (G.edge e t ∈ h '' unitSquare ↔
      t ∈ Icc (φ 0) (φ 1)) := by
  obtain ⟨-, hm, hc, hI, he⟩ := hφ
  have hI' := mem_Ioo_of_edge_eq G (hI hr) (he r hr) hv
  refine ⟨hI', ?_⟩
  have hcon : ContinuousOn h unitSquare := continuousOn_iff_continuous_domRestrict.2 hd.isPLMap.1
  -- the other pieces are away
  have hfar : ∀ᶠ t in 𝓝 (φ r), ∀ s' ∈ {s' | s' ∈ 𝓢}, s' ≠ s →
      G.edge e t ∉ (fun u => h (s'.path u)) '' Icc 0 1 := by
    refine (eventually_all_finite 𝓢.finite_toSet).2 fun s' hs' => ?_
    by_cases hne : s' = s
    · exact .of_forall fun t h => absurd hne h
    · have hK : IsClosed ((fun u => h (s'.path u)) '' Icc (0 : ℝ) 1) :=
        (isCompact_Icc.image_of_continuousOn (hcon.comp (by
          unfold Segment.path
          fun_prop) (hM.path_mem s' hs'))).isClosed
      have hn : G.edge e (φ r) ∉ (fun u => h (s'.path u)) '' Icc (0 : ℝ) 1 := by
        rintro ⟨u, hu, hue⟩
        exact hne (hone s' hs' u hu (hd.injOn (hM.path_mem s' hs' u hu) (hM.path_mem s hs r hr)
          (hue.trans (he r hr))))
      have hce : ContinuousAt (G.edge e) (φ r) :=
        (continuousOn_graph_edge G e).continuousAt (Icc_mem_nhds hI'.1 hI'.2)
      exact (hce.eventually (hK.isOpen_compl.mem_nhds hn)).mono fun t ht _ => ht
  filter_upwards [hfar, Ioo_mem_nhds hI'.1 hI'.2] with t ht htI
  refine ⟨fun hte => ?_, fun hte => ?_⟩
  · obtain ⟨s', hs', u, hu, hue⟩ := hM.edge_mem e t (Ioo_subset_Icc_self htI) hte
    obtain rfl : s' = s := by_contra fun hne => ht s' hs' hne ⟨u, hu, hue.symm⟩
    obtain rfl := (eq_of_edge_eq G htI (hI hu) (hue.trans (he u hu).symm)).2
    exact ⟨hm.monotoneOn (left_mem_Icc.2 zero_le_one) hu hu.1,
      hm.monotoneOn hu (right_mem_Icc.2 zero_le_one) hu.2⟩
  · obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc zero_le_one hc hte
    exact ⟨s.path u, hM.path_mem s hs u hu, (he u hu).symm⟩

/-- **The legs of a graph made of pieces**: at the end of a piece on the side of the disc. -/
theorem IsMadeOf.isLegAt {G : ColouredGraph C σ U'} (hM : IsMadeOf G.toGraphData h 𝓢)
    (hd : IsEmbeddedDisc σ U h) {p q : ℂ} {a : C × Bool} (hs : endSegment p q a ∈ 𝓢)
    (hone : ∀ s' ∈ 𝓢, ∀ t ∈ Icc (0 : ℝ) 1, s'.path t = q → s' = endSegment p q a)
    (hv : ∀ v, G.vertex v ≠ h q) : IsLegAt G.toGraphData h unitSquare ⟨q, a⟩ := by
  obtain ⟨e, φ, hφ⟩ := hM.segment _ hs
  have hend : (endSegment p q a).path (cond a.2 1 0) = q := by
    obtain ⟨X, _ | _⟩ := a <;> simp [endSegment, Segment.path]
  have hr : cond a.2 (1 : ℝ) 0 ∈ Icc (0 : ℝ) 1 := by cases a.2 <;> simp
  have key := hM.eventually_mem hd hs hφ hr (by rwa [hend]) (by rwa [hend])
  obtain ⟨hcol, hm, -, -, he⟩ := hφ
  refine ⟨e, _, key.1, (he _ hr).trans (congrArg h hend), ?_, ?_⟩
  · refine hcol.symm.trans ?_
    obtain ⟨X, _ | _⟩ := a <;> rfl
  · have h01 := hm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    obtain ⟨X, _ | _⟩ := a
    · filter_upwards [nhdsWithin_le_nhds key.2, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds h01)] with t ht hne hlt
      simp only [Bool.false_eq_true, iff_false, not_lt]
      exact ht.trans ⟨fun h => h.1, fun h => ⟨h, hlt.le⟩⟩
    · filter_upwards [nhdsWithin_le_nhds key.2, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds h01)] with t ht hne hlt
      simp only [iff_true]
      exact ht.trans ⟨fun h => lt_of_le_of_ne h.2 hne, fun h => ⟨le_of_lt hlt, h.le⟩⟩

/-- The piece of an edge at the leg `x.1`, whose other end is `x.2`. -/
abbrev legPiece (x : Leg C × ℂ) : Segment C :=
  endSegment x.2 x.1.point x.1.colour

/-- Legs on the sides of the square, listed counterclockwise, with the other ends of straight pieces
at them: each is a point inside the square or another leg. -/
structure IsDrawing (𝓛 : List (Leg C × ℂ)) : Prop where
  /-- The legs are listed counterclockwise. -/
  isRimList : IsRimList (𝓛.map Prod.fst)
  /-- They are on the sides. -/
  mem_frontier : ∀ x ∈ 𝓛, x.1.point ∈ frontier unitSquare
  /-- The pieces run inside. -/
  mem_open : ∀ x ∈ 𝓛, ∀ t ∈ Ioo (0 : ℝ) 1,
    (1 - t : ℝ) * x.2 + (t : ℝ) * x.1.point ∈ openUnitSquare
  /-- The other end is inside or a leg. -/
  partner : ∀ x ∈ 𝓛, x.2 ∈ openUnitSquare ∨ (⟨x.2, opposite x.1.colour⟩, x.1.point) ∈ 𝓛

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem endSegment_opposite (p q : ℂ) (a : C × Bool) :
    endSegment q p (opposite a) = endSegment p q a := by
  obtain ⟨X, _ | _⟩ := a <;> rfl

theorem openUnitSquare_disjoint_frontier {z : ℂ} (hz : z ∈ openUnitSquare) :
    z ∉ frontier unitSquare := fun h => h.2 (interior_unitSquare.symm ▸ hz)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem IsDrawing.eq_of_point_eq {𝓛 : List (Leg C × ℂ)} (hD : IsDrawing 𝓛) {x y : Leg C × ℂ}
    (hx : x ∈ 𝓛) (hy : y ∈ 𝓛) (h : x.1.point = y.1.point) : x = y := by
  have hnd : (𝓛.map fun x => x.1.point).Nodup := by
    have h1 := hD.isRimList
    rw [IsRimList, List.pairwise_map] at h1
    refine List.pairwise_map.2 (h1.imp fun {x y} hxy e => ?_)
    rw [e] at hxy
    exact hxy.asymm hxy
  exact List.inj_on_of_nodup_map hnd hx hy h

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A piece reaches the sides at its legs only. -/
theorem IsDrawing.exists_leg {𝓛 : List (Leg C × ℂ)} (hD : IsDrawing 𝓛) {s : Segment C}
    (hs : s ∈ 𝓛.map legPiece) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : s.path t ∈ frontier unitSquare) : ∃ x ∈ 𝓛, x.1.point = s.path t ∧ s = legPiece x := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
  rw [endSegment_path] at h ⊢
  have hr : cond y.1.colour.2 t (1 - t) ∈ Icc (0 : ℝ) 1 := by
    cases y.1.colour.2
    · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    · exact ht
  set r := cond y.1.colour.2 t (1 - t)
  rcases eq_or_lt_of_le hr.1 with h0 | h0
  · have h1 : y.2 = (1 - r : ℝ) * y.2 + (r : ℝ) * y.1.point := by rw [← h0]; simp
    rcases hD.partner y hy with hp | hp
    · exact absurd h (openUnitSquare_disjoint_frontier (h1 ▸ hp))
    · exact ⟨_, hp, h1, (endSegment_opposite _ _ _).symm⟩
  rcases eq_or_lt_of_le hr.2 with h1 | h1
  · exact ⟨y, hy, by rw [h1]; simp, rfl⟩
  · exact absurd h (openUnitSquare_disjoint_frontier (hD.mem_open y hy r ⟨h0, h1⟩))

/-- **The legs of a graph made of pieces at them.** -/
theorem IsMadeOf.hasLegs {G : ColouredGraph C σ U'} {𝓛 : List (Leg C × ℂ)}
    (hM : IsMadeOf G.toGraphData h (𝓛.map legPiece)) (hd : IsEmbeddedDisc σ U h)
    (hD : IsDrawing 𝓛) (hv : ∀ z ∈ frontier unitSquare, ∀ v, G.vertex v ≠ h z) :
    HasLegs G.toGraphData h unitSquare (𝓛.map Prod.fst) := by
  refine hD.isRimList.hasLegs ?_ ?_ ?_ hv
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hD.mem_frontier x hx
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact hM.isLegAt hd (p := x.2) (List.mem_map_of_mem hx)
      (fun s hs t ht h => by
        obtain ⟨y, hy, hyx, rfl⟩ := hD.exists_leg hs ht (h ▸ hD.mem_frontier x hx)
        rw [hD.eq_of_point_eq hy hx (hyx.trans h)]) (hv _ (hD.mem_frontier x hx))
  · rintro z hz (⟨v, hvz⟩ | hzs)
    · exact absurd hvz (hv z hz v)
    · obtain ⟨e, t, ht, he⟩ := mem_iUnion.1 hzs
      have hzQ := isPiece_unitSquare.frontier_subset hz
      obtain ⟨s, hs, u, hu, hue⟩ := hM.edge_mem e t ht ⟨z, hzQ, he.symm⟩
      obtain rfl := hd.injOn hzQ (hM.path_mem s hs u hu) (he.symm.trans hue)
      obtain ⟨x, hx, hxp, -⟩ := hD.exists_leg hs hu hz
      exact ⟨x.1, List.mem_map_of_mem hx, hxp⟩

omit [T2Space S] in
/-- Every edge leaves the disc. -/
theorem IsMadeOf.not_subset {G : ColouredGraph C σ U'} {𝓛 : List (Leg C × ℂ)}
    (hM : IsMadeOf G.toGraphData h (𝓛.map legPiece))
    (H : HasLegs G.toGraphData h unitSquare (𝓛.map Prod.fst)) (e : Fin G.numEdges) :
    ¬ G.edge e '' Icc 0 1 ⊆ h '' unitSquare := by
  intro hsub
  have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨s, hs, u, hu, hue⟩ := hM.edge_mem e (1 / 2) (Ioo_subset_Icc_self h2)
    (hsub ⟨_, Ioo_subset_Icc_self h2, rfl⟩)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
  obtain ⟨e', φ, -, -, -, hI, he'⟩ := hM.segment _ hs
  obtain ⟨rfl, -⟩ := eq_of_edge_eq G h2 (hI hu) (hue.trans (he' u hu).symm)
  -- the leg of the piece is on the edge
  have hr : cond x.1.colour.2 (1 : ℝ) 0 ∈ Icc (0 : ℝ) 1 := by cases x.1.colour.2 <;> simp
  have hend : (legPiece x).path (cond x.1.colour.2 1 0) = x.1.point := by
    rw [endSegment_path]
    cases x.1.colour.2 <;> simp
  obtain ⟨sm, hs'⟩ := exists_isStopMap (h := h) G
  obtain ⟨-, hT, hI'⟩ := stop_eq G isPiece_unitSquare hs' H (List.mem_map_of_mem hx) (hI hr)
    ((he' _ hr).trans (congrArg h hend))
  exact H.notMem_legStops_of_subset isPiece_unitSquare hs' hsub hI' hT

end Links5.StringNet
