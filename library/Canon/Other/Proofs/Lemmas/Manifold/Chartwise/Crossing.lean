import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Thickening
import Canon.Other.Proofs.Lemmas.Topology.CircleValuedDegree
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Crossings of the edges of a thickened graph

The progress along an edge is a map to the circle on the points of height less than one, which is
one away from the tube. In a connected thickened graph the edges off a maximal tree have loops at
height one half which cross each of them once and the others not at all.

## Main definitions

* `Canon.GraphThickening.crossing`: the map to the circle of an edge;
* `Canon.GraphThickening.graph`: the graph of nodes and edges.

## Main results

* `Canon.GraphThickening.exists_offTree`: the edges off a maximal tree and their loops.
-/

noncomputable section

open Set Metric Topology Filter
open scoped unitInterval

namespace Canon

/-- A lift to the line of a map to the circle along a path changes by `r` turns. -/
def HasTurn {X : Type*} [TopologicalSpace X] (f : X → Circle) {a b : X} (γ : Path a b)
    (r : ℝ) : Prop :=
  ∃ (c d : ℝ) (L : Path c d), (∀ s, Circle.exp (L s) = f (γ s)) ∧ d - c = 2 * Real.pi * r

namespace HasTurn

variable {X : Type*} [TopologicalSpace X] {f : X → Circle} {a b c : X} {γ : Path a b}
  {δ : Path b c} {r r' : ℝ}

/-- The turns along a path and along a following one add up. -/
theorem trans (h : HasTurn f γ r) (h' : HasTurn f δ r') : HasTurn f (γ.trans δ) (r + r') := by
  obtain ⟨c₁, d₁, L, hL, hd⟩ := h
  obtain ⟨c₂, d₂, L', hL', hd'⟩ := h'
  let L'' : Path d₁ (d₂ + (d₁ - c₂)) :=
    { toFun := fun s => L' s + (d₁ - c₂)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hex : Circle.exp (d₁ - c₂) = 1 := by
    rw [Circle.exp_sub, ← L.target, ← L'.source, hL, hL', γ.target, δ.source, div_self']
  refine ⟨c₁, d₂ + (d₁ - c₂), L.trans L'', fun s => ?_, by linarith⟩
  simp only [Path.trans_apply]
  split_ifs with h
  · exact hL _
  · change Circle.exp (L' _ + (d₁ - c₂)) = _
    rw [Circle.exp_add, hex, mul_one, hL']

/-- The turns along the reversed path are opposite. -/
theorem symm (h : HasTurn f γ r) : HasTurn f γ.symm (-r) := by
  obtain ⟨c₁, d₁, L, hL, hd⟩ := h
  exact ⟨d₁, c₁, L.symm, fun s => hL _, by linarith⟩

/-- A loop has as many turns as its degree. -/
theorem circleDegreeHom_eq {f : C(X, Circle)} {γ : Path a a} {k : ℤ} (h : HasTurn f γ k) :
    circleDegreeHom f a (FundamentalGroup.fromPath (.mk γ)) = Multiplicative.ofAdd k := by
  obtain ⟨c₁, d₁, L, hL, hd⟩ := h
  exact circleDegreeHom_of_lift f L.toContinuousMap hL (by simpa using hd)

end HasTurn

namespace GraphThickening

variable {X : Type*} [TopologicalSpace X] (T : GraphThickening X)

/-- The graph of nodes and edges. -/
def graph : SimpleGraph (Fin T.nodeCount) where
  Adj v w := ∃ i, ({T.src i, T.tgt i} : Set (Fin T.nodeCount)) = {v, w}
  symm := ⟨fun v w ⟨i, hi⟩ => ⟨i, hi.trans (pair_comm v w)⟩⟩
  loopless := ⟨fun v ⟨i, hi⟩ => T.src_ne_tgt i <| by
    have h1 : T.src i ∈ ({v, v} : Set (Fin T.nodeCount)) := hi ▸ mem_insert _ _
    have h2 : T.tgt i ∈ ({v, v} : Set (Fin T.nodeCount)) := hi ▸ mem_insert_of_mem _ rfl
    simp at h1 h2
    rw [h1, h2]⟩

/-- The points of height less than one are in stars. -/
theorem exists_mem_star {x : X} (hx : T.height x < 1) : ∃ v, x ∈ T.star v := by
  have : x ∈ ⋃ v, T.star v := by rw [T.iUnion_star]; exact hx
  simpa using this

/-- A tube lies in the stars of the two ends of its edge. -/
theorem target_subset_star (i : Fin T.edgeCount) :
    (T.tube i).target ⊆ T.star (T.src i) ∩ T.star (T.tgt i) := fun x hx =>
  (T.star_inter _ _ (T.src_ne_tgt i) x).2 ⟨i, rfl, hx⟩

/-- A point of a star is in a tube only if the node is an end of the edge. -/
theorem mem_ends_of_mem_target {i : Fin T.edgeCount} {v : Fin T.nodeCount} {x : X}
    (hx : x ∈ (T.tube i).target) (hv : x ∈ T.star v) : v = T.src i ∨ v = T.tgt i := by
  by_contra! h
  obtain ⟨j, hj, hxj⟩ := (T.star_inter v (T.src i) h.1 x).1 ⟨hv, (T.target_subset_star i hx).1⟩
  obtain rfl : j = i := by
    by_contra hne
    exact (T.disjoint_tube hne).notMem_of_mem_left hxj hx
  have : v ∈ ({T.src j, T.tgt j} : Set (Fin T.nodeCount)) := hj ▸ mem_insert _ _
  simp [h.1, h.2] at this

open Classical in
/-- The progress along an edge on the star of a node, less one at the second end, and zero on
the stars of the other nodes. -/
def shift (i : Fin T.edgeCount) (v : Fin T.nodeCount) (x : X) : ℝ :=
  if v = T.src i then T.progress i x else if v = T.tgt i then T.progress i x - 1 else 0

/-- The shifted progress is continuous on the star of its node. -/
theorem continuousOn_shift (i : Fin T.edgeCount) (v : Fin T.nodeCount) :
    ContinuousOn (T.shift i v) (T.star v) := by
  unfold shift
  split_ifs with h1 h2
  · exact (T.continuousOn_progress i).mono (h1 ▸ subset_union_left)
  · exact ((T.continuousOn_progress i).mono (h2 ▸ subset_union_right)).sub continuousOn_const
  · exact continuousOn_const

/-- Off its tube the shifted progress is zero. -/
theorem shift_eq_zero {i : Fin T.edgeCount} {v : Fin T.nodeCount} {x : X} (hv : x ∈ T.star v)
    (hx : x ∉ (T.tube i).target) : T.shift i v x = 0 := by
  unfold shift
  split_ifs with h1 h2
  · exact T.progress_src i x ⟨h1 ▸ hv, hx⟩
  · rw [T.progress_tgt i x ⟨h2 ▸ hv, hx⟩, sub_self]
  · rfl

open Classical in
/-- The map to the circle of an edge: once round along its tube and one elsewhere. -/
def crossingFun (i : Fin T.edgeCount) (x : X) : Circle :=
  if x ∈ (T.tube i).target then Circle.exp (2 * Real.pi * T.progress i x) else 1

/-- On a star the crossing is read off the shifted progress. -/
theorem crossingFun_eq {i : Fin T.edgeCount} {v : Fin T.nodeCount} {x : X} (hv : x ∈ T.star v) :
    T.crossingFun i x = Circle.exp (2 * Real.pi * T.shift i v x) := by
  by_cases hx : x ∈ (T.tube i).target
  · rw [crossingFun, if_pos hx]
    rcases T.mem_ends_of_mem_target hx hv with rfl | rfl
    · rw [shift, if_pos rfl]
    · rw [shift, if_neg (T.src_ne_tgt i).symm, if_pos rfl, mul_sub, mul_one, Circle.exp_sub,
        Circle.exp_two_pi, div_one]
  · rw [T.shift_eq_zero hv hx, crossingFun, if_neg hx, mul_zero, Circle.exp_zero]

/-- The map to the circle of an edge, on the points of height less than one. -/
def crossing (i : Fin T.edgeCount) : C(T.height ⁻¹' Iio 1, Circle) :=
  ⟨(T.height ⁻¹' Iio 1).domRestrict (T.crossingFun i), by
    refine continuousOn_iff_continuous_domRestrict.1 fun x hx => ?_
    obtain ⟨v, hv⟩ := T.exists_mem_star hx
    refine ContinuousAt.continuousWithinAt ?_
    refine ((Circle.exp.continuous.continuousAt).comp ((continuousAt_const (y := 2 * Real.pi)).mul
      ((T.continuousOn_shift i v).continuousAt ((T.isOpen_star v).mem_nhds hv)))).congr ?_
    filter_upwards [(T.isOpen_star v).mem_nhds hv] with y hy using (T.crossingFun_eq hy).symm⟩

/-- The middle point of a tube at height one half. -/
def midPoint (i : Fin T.edgeCount) : X :=
  T.tube i (EuclideanSpace.single 0 (1 / 2), 1 / 2)

theorem midPoint_source (i : Fin T.edgeCount) :
    ((EuclideanSpace.single 0 (1 / 2), 1 / 2) : EuclideanSpace ℝ (Fin 2) × ℝ) ∈
      (T.tube i).source := by
  rw [T.source_tube]
  exact ⟨by rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_eq_abs]; norm_num, by norm_num⟩

theorem midPoint_mem (i : Fin T.edgeCount) : T.midPoint i ∈ (T.tube i).target :=
  (T.tube i).map_source (T.midPoint_source i)

theorem height_midPoint (i : Fin T.edgeCount) : T.height (T.midPoint i) = 1 / 2 := by
  rw [midPoint, T.height_tube i _ (T.midPoint_source i), PiLp.norm_single, Real.norm_eq_abs]
  norm_num

theorem shift_midPoint_src (i : Fin T.edgeCount) :
    T.shift i (T.src i) (T.midPoint i) = 1 / 2 := by
  rw [shift, if_pos rfl, midPoint, T.progress_tube i _ (T.midPoint_source i)]

theorem shift_midPoint_tgt (i : Fin T.edgeCount) :
    T.shift i (T.tgt i) (T.midPoint i) = -(1 / 2) := by
  rw [shift, if_neg (T.src_ne_tgt i).symm, if_pos rfl, midPoint,
    T.progress_tube i _ (T.midPoint_source i)]
  norm_num

/-- A connected level makes the graph connected. -/
theorem graph_connected (hT : IsConnected (T.height ⁻¹' {1 / 2})) : T.graph.Connected := by
  obtain ⟨x₀, hx₀⟩ := hT.nonempty
  obtain ⟨v₀, hv₀⟩ := T.exists_mem_star (x := x₀) (by rw [hx₀]; norm_num)
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨v₀, fun w => ?_⟩
  by_contra hw
  set A := ⋃ v ∈ {v | T.graph.Reachable v₀ v}, T.star v
  set B := ⋃ v ∈ {v | ¬T.graph.Reachable v₀ v}, T.star v
  obtain ⟨z, hz, hzA, hzB⟩ := hT.isPreconnected A B (isOpen_biUnion fun v _ => T.isOpen_star v)
    (isOpen_biUnion fun v _ => T.isOpen_star v) (fun x hx => by
      obtain ⟨v, hv⟩ := T.exists_mem_star (x := x) (by rw [hx]; norm_num)
      by_cases h : T.graph.Reachable v₀ v
      · exact .inl (mem_biUnion h hv)
      · exact .inr (mem_biUnion h hv))
    ⟨x₀, hx₀, mem_biUnion (SimpleGraph.Reachable.refl _) hv₀⟩ (by
      obtain ⟨y, hy, hy'⟩ := (T.isPathConnected_level w).nonempty
      exact ⟨y, hy', mem_biUnion hw hy⟩)
  obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.1 hzA
  obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.1 hzB
  have hne : v ≠ u := fun h => hu (h ▸ hv)
  obtain ⟨i, hi, -⟩ := (T.star_inter v u hne z).1 ⟨hzv, hzu⟩
  exact hu (hv.trans (SimpleGraph.Adj.reachable (G := T.graph) ⟨i, hi⟩))

/-- In a connected thickened graph the edges off a maximal tree have, at height one half, loops
that cross each of them once and the others not at all. -/
theorem exists_offTree (hT : IsConnected (T.height ⁻¹' {1 / 2})) :
    ∃ (E : Finset (Fin T.edgeCount)) (x₀ : T.height ⁻¹' Iio 1),
      T.height x₀ = 1 / 2 ∧ E.card + T.nodeCount = T.edgeCount + 1 ∧
      (∀ v w, Relation.ReflTransGen (fun a b => ∃ i ∉ E,
        ({T.src i, T.tgt i} : Set (Fin T.nodeCount)) = {a, b}) v w) ∧
      ∀ i ∈ E, ∃ γ : Path x₀ x₀, (∀ t, T.height (γ t) = 1 / 2) ∧ ∀ j ∈ E,
        circleDegreeHom (T.crossing j) x₀ (FundamentalGroup.fromPath (.mk γ)) =
          Multiplicative.ofAdd (if i = j then 1 else 0 : ℤ) := by
  classical
  obtain ⟨G, hle, hG⟩ := (T.graph_connected hT).exists_isTree_le
  let E : Finset (Fin T.edgeCount) :=
    Finset.univ.filter fun i => ¬G.Adj (T.src i) (T.tgt i)
  have hstep : ∀ v w, G.Adj v w →
      ∃ i ∉ E, ({T.src i, T.tgt i} : Set (Fin T.nodeCount)) = {v, w} := by
    intro v w h
    obtain ⟨i, hi⟩ := hle h
    refine ⟨i, ?_, hi⟩
    rcases pair_eq_pair_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [E, h1, h2, h]
    · simp [E, h1, h2, h.symm]
  have hwalk : ∀ v w, Relation.ReflTransGen (fun a b => ∃ i ∉ E,
      ({T.src i, T.tgt i} : Set (Fin T.nodeCount)) = {a, b}) v w := fun v w =>
    Relation.ReflTransGen.mono hstep _ _
      ((SimpleGraph.reachable_iff_reflTransGen v w).1 (hG.connected v w))
  have hcard : E.card + T.nodeCount = T.edgeCount + 1 := by
    have hinj : ∀ i ∈ Finset.univ.filter fun i => G.Adj (T.src i) (T.tgt i),
        ∀ j ∈ Finset.univ.filter fun i => G.Adj (T.src i) (T.tgt i),
          s(T.src i, T.tgt i) = s(T.src j, T.tgt j) → i = j := fun i _ j _ h =>
        T.ends_injective i j <| by
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, pair_comm]
    have himg : (Finset.univ.filter fun i => G.Adj (T.src i) (T.tgt i)).image
        (fun i => s(T.src i, T.tgt i)) = G.edgeFinset := by
      ext e
      induction e using Sym2.ind with | _ v w => ?_
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      constructor
      · rintro ⟨i, hi, he⟩
        exact (SimpleGraph.mem_edgeSet G).1 (he ▸ (SimpleGraph.mem_edgeSet G).2 hi)
      · intro h
        obtain ⟨i, hiE, hi⟩ := hstep v w h
        refine ⟨i, by simpa [E] using hiE, ?_⟩
        rcases pair_eq_pair_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, Sym2.eq_swap]
    have h1 := hG.card_edgeFinset
    rw [← himg, Finset.card_image_of_injOn hinj, Fintype.card_fin] at h1
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin T.edgeCount))) fun i => G.Adj (T.src i) (T.tgt i)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    change (Finset.univ.filter fun i => ¬G.Adj (T.src i) (T.tgt i)).card + _ = _
    omega
  -- paths in one star
  have hseg : ∀ (v : Fin T.nodeCount) (a b : T.height ⁻¹' Iio 1),
      (a : X) ∈ T.star v → (b : X) ∈ T.star v → T.height a = 1 / 2 → T.height b = 1 / 2 →
      ∃ γ : Path a b, (∀ t, T.height (γ t) = 1 / 2) ∧
        ∀ j, HasTurn (T.crossing j) γ (T.shift j v b - T.shift j v a) := by
    intro v a b ha hb ha' hb'
    obtain ⟨p, hp⟩ := (T.isPathConnected_level v).joinedIn _ ⟨ha, ha'⟩ _ ⟨hb, hb'⟩
    have hp' : ∀ t, T.height (p t) = 1 / 2 := fun t => (hp t).2
    have hlt : ∀ t, p t ∈ T.height ⁻¹' Iio 1 := fun t => by
      change T.height (p t) < 1
      rw [hp' t]; norm_num
    let γ : Path a b :=
      { toFun := fun t => ⟨p t, hlt t⟩
        continuous_toFun := p.continuous.subtype_mk hlt
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    refine ⟨γ, hp', fun j => ?_⟩
    let L : Path (2 * Real.pi * T.shift j v a) (2 * Real.pi * T.shift j v b) :=
      { toFun := fun t => 2 * Real.pi * T.shift j v (p t)
        continuous_toFun :=
          continuous_const.mul ((T.continuousOn_shift j v).comp_continuous p.continuous
            fun t => (hp t).1)
        source' := by simp
        target' := by simp }
    exact ⟨_, _, L, fun s => (T.crossingFun_eq (hp s).1).symm, by ring⟩
  let m : Fin T.edgeCount → T.height ⁻¹' Iio 1 := fun i =>
    ⟨T.midPoint i, by change T.height _ < 1; rw [T.height_midPoint]; norm_num⟩
  have hzero : ∀ {i j v}, i ≠ j → T.midPoint i ∈ T.star v → T.shift j v (T.midPoint i) = 0 :=
    fun hij hv => T.shift_eq_zero hv fun h =>
      (T.disjoint_tube hij).notMem_of_mem_left (T.midPoint_mem _) h
  choose z₀ hz₀ hz₀' using fun v => (T.isPathConnected_level v).nonempty
  let z : Fin T.nodeCount → T.height ⁻¹' Iio 1 := fun v =>
    ⟨z₀ v, by change T.height _ < 1; rw [hz₀']; norm_num⟩
  obtain ⟨v₀⟩ := (T.graph_connected hT).nonempty
  -- paths along the tree cross no other edge
  have hc : ∀ v, ∃ γ : Path (z v₀) (z v), (∀ t, T.height (γ t) = 1 / 2) ∧ ∀ j ∈ E,
      HasTurn (T.crossing j) γ (T.shift j v (z v) - T.shift j v₀ (z v₀)) := by
    intro v
    induction hwalk v₀ v with
    | refl =>
      obtain ⟨γ, h1, h2⟩ := hseg v₀ (z v₀) (z v₀) (hz₀ v₀) (hz₀ v₀) (hz₀' v₀) (hz₀' v₀)
      exact ⟨γ, h1, fun j _ => h2 j⟩
    | @tail u w _ huw ih =>
      obtain ⟨k, hk, he⟩ := huw
      obtain ⟨γ, h1, h2⟩ := ih
      have hku : T.midPoint k ∈ T.star u ∧ T.midPoint k ∈ T.star w := by
        rcases pair_eq_pair_iff.1 he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [← e1, ← e2]
        · exact T.target_subset_star k (T.midPoint_mem k)
        · exact (T.target_subset_star k (T.midPoint_mem k)).symm
      obtain ⟨p, p1, p2⟩ := hseg u (z u) (m k) (hz₀ u) hku.1 (hz₀' u) (T.height_midPoint k)
      obtain ⟨q, q1, q2⟩ := hseg w (m k) (z w) hku.2 (hz₀ w) (T.height_midPoint k) (hz₀' w)
      refine ⟨(γ.trans p).trans q, fun t => ?_, fun j hj => ?_⟩
      · have := (Path.trans_range (γ.trans p) q).subset (mem_range_self t)
        rw [Path.trans_range] at this
        rcases this with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩ <;> rw [← hs]
        exacts [h1 s, p1 s, q1 s]
      · have hjk : k ≠ j := fun h => hk (h ▸ hj)
        have := ((h2 j hj).trans (p2 j)).trans (q2 j)
        rw [show ((m k : X)) = T.midPoint k from rfl, hzero hjk hku.1, hzero hjk hku.2] at this
        convert this using 1
        ring
  choose c hc1 hc2 using hc
  refine ⟨E, z v₀, hz₀' v₀, hcard, hwalk, fun i hi => ?_⟩
  obtain ⟨p, p1, p2⟩ := hseg (T.src i) (z (T.src i)) (m i) (hz₀ _)
    (T.target_subset_star i (T.midPoint_mem i)).1 (hz₀' _) (T.height_midPoint i)
  obtain ⟨q, q1, q2⟩ := hseg (T.tgt i) (m i) (z (T.tgt i))
    (T.target_subset_star i (T.midPoint_mem i)).2 (hz₀ _) (T.height_midPoint i) (hz₀' _)
  refine ⟨((c (T.src i)).trans p).trans (q.trans (c (T.tgt i)).symm), fun t => ?_, fun j hj => ?_⟩
  · have := (Path.trans_range _ _).subset (mem_range_self
      (f := ((c (T.src i)).trans p).trans (q.trans (c (T.tgt i)).symm)) t)
    rw [Path.trans_range, Path.trans_range, Path.symm_range] at this
    rcases this with (⟨s, hs⟩ | ⟨s, hs⟩) | ⟨s, hs⟩ | ⟨s, hs⟩ <;> rw [← hs]
    exacts [hc1 _ s, p1 s, q1 s, hc1 _ s]
  · refine HasTurn.circleDegreeHom_eq ?_
    have := ((hc2 _ j hj).trans (p2 j)).trans ((q2 j).trans (hc2 _ j hj).symm)
    convert this using 1
    show ((if i = j then 1 else 0 : ℤ) : ℝ) = _
    by_cases h : i = j
    · subst h
      simp only [m, T.shift_midPoint_src, T.shift_midPoint_tgt, if_true, Int.cast_one]
      ring
    · simp only [m, if_neg h, Int.cast_zero]
      rw [hzero h (T.target_subset_star i (T.midPoint_mem i)).1,
        hzero h (T.target_subset_star i (T.midPoint_mem i)).2]
      ring

end GraphThickening

end Canon
