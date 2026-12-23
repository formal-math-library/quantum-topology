/-
The local walls of a manifold with corners, and the faces of the faces of a manifold with faces.
-/
import Canon.Geometry.Manifold.Bordism.TwoBordism.Core
import Canon.Lemmas.Manifold.CornerIndex

/-!
# Walls of a manifold with corners and faces of faces

Around a point `z` of depth `k` of a smooth manifold with corners, a chart of the maximal atlas
shows a *corner box*: a neighbourhood on which exactly the `k` coordinates that vanish at `z`
can vanish.  Its strata, cut out by the set of the vanishing coordinates, are convex in the
chart, hence connected, and `z` lies in the closure of each of them.  The `k` strata on which
one coordinate vanishes are the *walls* of the box.

In a manifold with faces the point `z` lies in exactly `k` connected faces, so the `k` walls lie
in `k` different connected faces, and near `z` each connected face through `z` is the set on
which one coordinate vanishes.  A face, a union of pairwise disjoint connected faces, is
therefore one wall near each of its points, and two faces that share no connected face are two
different walls near each common point.

## Main statements

* `ChartedSpace.exists_isCornerBox`: every point has a corner box in its preferred chart.
* `ChartedSpace.IsCornerBox.injOn_closure_wallComponent`: the walls of a corner box lie in
  different connected faces, when the centre lies in as many connected faces as its depth.
* `ChartedSpace.IsCornerBox.exists_wall_of_isFace`: a face is one wall near each of its points.
* `ChartedSpace.IsFace.isClosed`: a face of a smooth manifold with corners is closed.
* `ChartedSpace.isFaceOfFace_inter_of_isFace`: in a manifold with faces, two faces that share no
  connected face meet in a face of the first.
* `ChartedSpace.isFaceOfFace_inter_iff`: two faces of a manifold with faces meet in a face of
  each if and only if no connected face lies in both; these are two forms of requirement (2)
  of an ⟨n⟩-manifold.
* `ChartedSpace.JanichStructure.not_subset_inter`: no connected face lies in two different
  faces of the list of a Jänich structure.
* `ChartedSpace.JanichStructure.ofNotSubsetInter`: the Jänich structure given by a list of
  faces that cover the boundary and pairwise share no connected face.

This file contains lemmas and the auxiliary definitions of their statements only.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace ChartedSpace

section Chart

variable {m : ℕ} {X : Type*} [TopologicalSpace X]

/-- The *box* of radius `ε` around the point `z` in the chart `e`: the points of the domain of
`e` whose image lies at distance less than `ε` from the image of `z`. -/
def cornerBox (e : OpenPartialHomeomorph X (EuclideanQuadrant m)) (z : X) (ε : ℝ) : Set X :=
  {y | y ∈ e.source ∧ dist (e y).1 (e z).1 < ε}

/-- The *stratum* of the box around `z` on which the coordinates of index in `T`, and no
others, vanish. -/
def cornerStratum (e : OpenPartialHomeomorph X (EuclideanQuadrant m)) (z : X) (ε : ℝ)
    (T : Finset (Fin m)) : Set X :=
  {y | y ∈ cornerBox e z ε ∧ ∀ p, (e y).1 p = 0 ↔ p ∈ T}

variable {e : OpenPartialHomeomorph X (EuclideanQuadrant m)} {z : X} {ε : ℝ}

/-- A box is open. -/
theorem isOpen_cornerBox : IsOpen (cornerBox e z ε) :=
  e.isOpen_inter_preimage
    (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const)

/-- A box of positive radius contains its centre. -/
theorem mem_cornerBox_self (hz : z ∈ e.source) (hε : 0 < ε) : z ∈ cornerBox e z ε :=
  ⟨hz, by rwa [dist_self]⟩

/-- The part of the quadrant that the chart carries a stratum onto, seen in the vector space:
a convex set. -/
theorem convex_stratumModel (a : EuclideanSpace ℝ (Fin m)) (ε : ℝ) (T : Finset (Fin m)) :
    Convex ℝ {v : EuclideanSpace ℝ (Fin m) |
      dist v a < ε ∧ (∀ p ∈ T, v p = 0) ∧ ∀ p ∉ T, 0 < v p} := by
  have h1 : Convex ℝ {v : EuclideanSpace ℝ (Fin m) | dist v a < ε} := convex_ball a ε
  have h2 : Convex ℝ
      {v : EuclideanSpace ℝ (Fin m) | (∀ p ∈ T, v p = 0) ∧ ∀ p ∉ T, 0 < v p} := by
    intro x hx y hy s t hs ht hst
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · simp [hx.1 p hp, hy.1 p hp]
    · have hxp := hx.2 p hp
      have hyp := hy.2 p hp
      have hval : (s • x + t • y) p = s * x p + t * y p := by simp
      rw [hval]
      rcases hs.eq_or_lt with h0 | h0
      · have ht1 : t = 1 := by rw [← h0, zero_add] at hst; exact hst
        rw [← h0, ht1]
        simpa using hyp
      · have := mul_pos h0 hxp
        have := mul_nonneg ht hyp.le
        linarith
  exact h1.inter h2

/-- Each stratum of a box is preconnected, when the ball of the quadrant that defines the box
lies in the image of the chart: the chart carries the stratum onto a convex set. -/
theorem isPreconnected_cornerStratum
    (hball : ∀ b : EuclideanQuadrant m, dist b.1 (e z).1 < ε → b ∈ e.target)
    (T : Finset (Fin m)) : IsPreconnected (cornerStratum e z ε T) := by
  set C : Set (EuclideanQuadrant m) := {b | dist b.1 (e z).1 < ε ∧ ∀ p, b.1 p = 0 ↔ p ∈ T}
    with hC
  have hind : Topology.IsInducing
      (Subtype.val : EuclideanQuadrant m → EuclideanSpace ℝ (Fin m)) :=
    Topology.IsInducing.subtypeVal
  have hCpre : IsPreconnected C := by
    rw [← hind.isPreconnected_image]
    have himg : Subtype.val '' C = {v : EuclideanSpace ℝ (Fin m) |
        dist v (e z).1 < ε ∧ (∀ p ∈ T, v p = 0) ∧ ∀ p ∉ T, 0 < v p} := by
      ext v
      constructor
      · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩
        exact ⟨hb1, fun p hp => (hb2 p).2 hp,
          fun p hp => lt_of_le_of_ne (b.2 p) fun h => hp ((hb2 p).1 h.symm)⟩
      · rintro ⟨hv1, hv2, hv3⟩
        have hnonneg : ∀ i, 0 ≤ v i := fun i => by
          by_cases hi : i ∈ T
          · exact (hv2 i hi).ge
          · exact (hv3 i hi).le
        exact ⟨⟨v, hnonneg⟩,
          ⟨hv1, fun p => ⟨fun h => by_contra fun hp => (hv3 p hp).ne' h, hv2 p⟩⟩, rfl⟩
    rw [himg]
    exact (convex_stratumModel _ _ _).isPreconnected
  have hCt : C ⊆ e.target := fun b hb => hball b hb.1
  have himage : cornerStratum e z ε T = e.symm '' C := by
    ext y
    constructor
    · rintro ⟨⟨hy, hd⟩, hT⟩
      exact ⟨e y, ⟨hd, hT⟩, e.left_inv hy⟩
    · rintro ⟨b, ⟨hb1, hb2⟩, rfl⟩
      have hbt := hball b hb1
      refine ⟨⟨e.map_target hbt, ?_⟩, ?_⟩
      · rw [e.right_inv hbt]
        exact hb1
      · rw [e.right_inv hbt]
        exact hb2
  rw [himage]
  exact hCpre.image _ (e.continuousOn_symm.mono hCt)

/-- A point of the box at which the coordinates of index in `T` vanish is a limit of points of
the stratum of `T`: push the other vanishing coordinates inwards. -/
theorem mem_closure_cornerStratum
    (hball : ∀ b : EuclideanQuadrant m, dist b.1 (e z).1 < ε → b ∈ e.target)
    {T : Finset (Fin m)} {y : X} (hy : y ∈ cornerBox e z ε) (hT : ∀ p ∈ T, (e y).1 p = 0) :
    y ∈ closure (cornerStratum e z ε T) := by
  classical
  set w : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun p => if (e y).1 p = 0 ∧ p ∉ T then (1 : ℝ) else 0 with hw
  have hw0 : ∀ p, 0 ≤ w p := fun p => by
    simp only [hw, PiLp.toLp_apply]
    split_ifs <;> norm_num
  let f : ℝ → EuclideanQuadrant m := fun t =>
    ⟨(e y).1 + max t 0 • w, fun i => by
      have h1 := (e y).2 i
      have h2 : 0 ≤ max t 0 * w i := mul_nonneg (le_max_right _ _) (hw0 i)
      simpa using add_nonneg h1 h2⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hf0 : f 0 = e y := by
    apply EuclideanQuadrant.ext
    simp [f]
  have htend : Tendsto f (𝓝[>] 0) (𝓝 (e y)) := by
    have h := (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [hf0] at h
  set C : Set (EuclideanQuadrant m) := {b | dist b.1 (e z).1 < ε ∧ ∀ p, b.1 p = 0 ↔ p ∈ T}
    with hC
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ∈ C := by
    have hd : ∀ᶠ t in 𝓝[>] (0 : ℝ), dist (f t).1 (e z).1 < ε := by
      have hc : Continuous fun t => dist (f t).1 (e z).1 :=
        (continuous_subtype_val.comp hf).dist continuous_const
      have h0 : dist (f 0).1 (e z).1 < ε := by
        rw [hf0]
        exact hy.2
      exact nhdsWithin_le_nhds (hc.continuousAt.eventually_lt continuousAt_const h0)
    filter_upwards [hd, self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    refine ⟨ht, fun p => ?_⟩
    have hval : (f t).1 p = (e y).1 p + t * w p := by
      simp [f, max_eq_left ht0'.le]
    rw [hval]
    by_cases hp : p ∈ T
    · have hwp : w p = 0 := by simp [hw, hp]
      simp [hwp, hT p hp, hp]
    · by_cases h0 : (e y).1 p = 0
      · have hwp : w p = 1 := by simp [hw, hp, h0]
        simp [hwp, h0, hp, ht0'.ne']
      · have hwp : w p = 0 := by simp [hw, h0]
        simp [hwp, h0, hp]
  have hmem : e y ∈ closure C := mem_closure_of_frequently_of_tendsto hev.frequently htend
  have himage : e.symm '' C ⊆ cornerStratum e z ε T := by
    rintro _ ⟨b, ⟨hb1, hb2⟩, rfl⟩
    have hbt := hball b hb1
    refine ⟨⟨e.map_target hbt, ?_⟩, ?_⟩
    · rw [e.right_inv hbt]
      exact hb1
    · rw [e.right_inv hbt]
      exact hb2
  have h := mem_closure_image (e.continuousAt_symm (e.map_source hy.1)) hmem
  rw [e.left_inv hy.1] at h
  exact closure_mono himage h

end Chart

section Walls

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]
  [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X]

/-- A *corner box* at `z`: a chart `e` of the maximal atlas around `z` and a radius `ε > 0` such
that the ball of radius `ε` of the quadrant around the image of `z` lies in the image of the
chart, and no coordinate vanishes on it that does not vanish at the image of `z`. -/
structure IsCornerBox (e : OpenPartialHomeomorph X (EuclideanQuadrant m)) (z : X) (ε : ℝ) :
    Prop where
  mem_maximalAtlas : e ∈ IsManifold.maximalAtlas (modelWithCornersEuclideanQuadrant m) ∞ X
  mem_source : z ∈ e.source
  pos : 0 < ε
  mem_target : ∀ b : EuclideanQuadrant m, dist b.1 (e z).1 < ε → b ∈ e.target
  ne_zero : ∀ b : EuclideanQuadrant m, dist b.1 (e z).1 < ε →
    ∀ p, (e z).1 p ≠ 0 → b.1 p ≠ 0

/-- Every point of a manifold with corners has a corner box in its preferred chart. -/
theorem exists_isCornerBox (z : X) :
    ∃ ε, IsCornerBox (chartAt (EuclideanQuadrant m) z) z ε := by
  set e := chartAt (EuclideanQuadrant m) z with he
  have hz : z ∈ e.source := mem_chart_source _ z
  have hind : Topology.IsInducing
      (Subtype.val : EuclideanQuadrant m → EuclideanSpace ℝ (Fin m)) :=
    Topology.IsInducing.subtypeVal
  have h1 : e.target ∈ 𝓝 (e z) := e.open_target.mem_nhds (e.map_source hz)
  have h2 : ∀ᶠ b in 𝓝 (e z), ∀ p : Fin m, (e z).1 p ≠ 0 → b.1 p ≠ 0 := by
    rw [Filter.eventually_all]
    intro p
    by_cases hp : (e z).1 p = 0
    · exact Filter.Eventually.of_forall fun b h => absurd hp h
    · have hc : ContinuousAt (fun b : EuclideanQuadrant m => b.1 p) (e z) :=
        ((EuclideanSpace.proj p).continuous.comp continuous_subtype_val).continuousAt
      exact (hc.eventually_ne hp).mono fun b hb _ => hb
  have h3 := Filter.inter_mem h1 h2
  rw [hind.nhds_eq_comap, Filter.mem_comap] at h3
  obtain ⟨u, hu, hsub⟩ := h3
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  exact ⟨ε, IsManifold.chart_mem_maximalAtlas z, hz, hε, fun b hb => (hsub (hball hb)).1,
    fun b hb => (hsub (hball hb)).2⟩

/-- The component of the set of the points of depth `1` that holds the wall of index `p` of a
corner box: the wall is the stratum on which the coordinate of index `p` alone vanishes. -/
def wallComponent (e : OpenPartialHomeomorph X (EuclideanQuadrant m)) (z : X) (ε : ℝ)
    (p : Fin m) : Set X :=
  ⋃ y ∈ cornerStratum e z ε {p}, connectedComponentIn {x : X | cornerIndex (m := m) x = 1} y

namespace IsCornerBox

variable {e : OpenPartialHomeomorph X (EuclideanQuadrant m)} {z : X} {ε : ℝ}

/-- In the domain of the chart of a corner box the depth is the number of vanishing
coordinates. -/
theorem cornerIndex_eq_card (hB : IsCornerBox e z ε) {y : X} (hy : y ∈ e.source) :
    cornerIndex (m := m) y = (Finset.univ.filter fun p : Fin m => (e y).1 p = 0).card :=
  OpenPartialHomeomorph.cornerIndex_eq_of_mem_maximalAtlas (by simp)
    (IsManifold.chart_mem_maximalAtlas y) hB.mem_maximalAtlas (mem_chart_source _ y) hy

/-- The points of the stratum of `T` have depth the number of elements of `T`. -/
theorem cornerIndex_eq_card_of_mem (hB : IsCornerBox e z ε) {T : Finset (Fin m)} {y : X}
    (hy : y ∈ cornerStratum e z ε T) : cornerIndex (m := m) y = T.card := by
  rw [hB.cornerIndex_eq_card hy.1.1]
  congr 1
  ext p
  simp [hy.2 p]

omit [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X] in
/-- A coordinate that vanishes at a point of the box vanishes at its centre. -/
theorem apply_eq_zero (hB : IsCornerBox e z ε) {y : X} (hy : y ∈ cornerBox e z ε) {p : Fin m}
    (hp : (e y).1 p = 0) : (e z).1 p = 0 := by
  by_contra h
  exact hB.ne_zero (e y) hy.2 p h hp

/-- In a corner box the depth is at most the depth of the centre. -/
theorem cornerIndex_le (hB : IsCornerBox e z ε) {y : X} (hy : y ∈ cornerBox e z ε) :
    cornerIndex (m := m) y ≤ cornerIndex (m := m) z := by
  rw [hB.cornerIndex_eq_card hy.1, hB.cornerIndex_eq_card hB.mem_source]
  refine Finset.card_le_card fun p hp => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  exact hB.apply_eq_zero hy hp

/-- The points of a wall have depth `1`. -/
theorem wall_subset (hB : IsCornerBox e z ε) (p : Fin m) :
    cornerStratum e z ε {p} ⊆ {x : X | cornerIndex (m := m) x = 1} := fun y hy => by
  show cornerIndex (m := m) y = 1
  rw [hB.cornerIndex_eq_card_of_mem hy, Finset.card_singleton]

/-- The component of a wall is the component of each of its points. -/
theorem wallComponent_eq (hB : IsCornerBox e z ε) {p : Fin m} {y : X}
    (hy : y ∈ cornerStratum e z ε {p}) :
    wallComponent e z ε p = connectedComponentIn {x : X | cornerIndex (m := m) x = 1} y := by
  have hpre := isPreconnected_cornerStratum hB.mem_target {p}
  apply subset_antisymm
  · intro x hx
    obtain ⟨y', hy', hx⟩ := mem_iUnion₂.1 hx
    have hsub := hpre.subset_connectedComponentIn hy' (hB.wall_subset p)
    rw [connectedComponentIn_eq (hsub hy)] at hx
    exact hx
  · intro x hx
    exact mem_biUnion hy hx

/-- A wall lies in its component. -/
theorem wall_subset_wallComponent (hB : IsCornerBox e z ε) (p : Fin m) :
    cornerStratum e z ε {p} ⊆ wallComponent e z ε p := by
  intro y hy
  rw [hB.wallComponent_eq hy]
  exact mem_connectedComponentIn (hB.wall_subset p hy)

omit [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X] in
/-- The centre of a corner box is a limit of points of each of its walls. -/
theorem mem_closure_wall (hB : IsCornerBox e z ε) {p : Fin m} (hp : (e z).1 p = 0) :
    z ∈ closure (cornerStratum e z ε {p}) :=
  mem_closure_cornerStratum hB.mem_target (mem_cornerBox_self hB.mem_source hB.pos)
    fun q hq => by rwa [Finset.mem_singleton.1 hq]

omit [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X] in
/-- The walls of a corner box are not empty. -/
theorem wall_nonempty (hB : IsCornerBox e z ε) {p : Fin m} (hp : (e z).1 p = 0) :
    (cornerStratum e z ε {p}).Nonempty :=
  closure_nonempty_iff.1 ⟨z, hB.mem_closure_wall hp⟩

/-- The closure of the component of a wall is a connected face through the centre. -/
theorem closure_wallComponent_mem (hB : IsCornerBox e z ε) {p : Fin m} (hp : (e z).1 p = 0) :
    closure (wallComponent e z ε p) ∈ connectedFaces (m := m) X ∧
      z ∈ closure (wallComponent e z ε p) := by
  obtain ⟨y, hy⟩ := hB.wall_nonempty hp
  exact ⟨⟨y, hB.wall_subset p hy, by rw [hB.wallComponent_eq hy]⟩,
    closure_mono (hB.wall_subset_wallComponent p) (hB.mem_closure_wall hp)⟩

/-- A component of the set of the points of depth `1` that meets a corner box is the component
of one of its walls. -/
theorem exists_wallComponent_eq (hB : IsCornerBox e z ε) {x : X}
    (hmeet : (connectedComponentIn {x : X | cornerIndex (m := m) x = 1} x ∩
      cornerBox e z ε).Nonempty) :
    ∃ p, (e z).1 p = 0 ∧
      connectedComponentIn {x : X | cornerIndex (m := m) x = 1} x = wallComponent e z ε p := by
  obtain ⟨y, hyC, hyU⟩ := hmeet
  have hyF : y ∈ {x : X | cornerIndex (m := m) x = 1} := connectedComponentIn_subset _ _ hyC
  have hy1 : cornerIndex (m := m) y = 1 := hyF
  rw [hB.cornerIndex_eq_card hyU.1, Finset.card_eq_one] at hy1
  obtain ⟨p, hp⟩ := hy1
  have hyp : y ∈ cornerStratum e z ε {p} := ⟨hyU, fun q => by rw [← hp]; simp⟩
  have hp0 : (e y).1 p = 0 := (hyp.2 p).2 (Finset.mem_singleton_self p)
  exact ⟨p, hB.apply_eq_zero hyU hp0, by
    rw [hB.wallComponent_eq hyp, connectedComponentIn_eq hyC]⟩

/-- A connected face that meets a corner box is the closure of the component of one of its
walls. -/
theorem exists_eq_closure_wallComponent (hB : IsCornerBox e z ε) {F : Set X}
    (hF : F ∈ connectedFaces (m := m) X) (hmeet : (F ∩ cornerBox e z ε).Nonempty) :
    ∃ p, (e z).1 p = 0 ∧ F = closure (wallComponent e z ε p) := by
  obtain ⟨x, -, rfl⟩ := hF
  rw [closure_inter_open_nonempty_iff isOpen_cornerBox] at hmeet
  obtain ⟨p, hp, h⟩ := hB.exists_wallComponent_eq hmeet
  exact ⟨p, hp, by rw [h]⟩

/-- **The walls of a corner box lie in different connected faces**, when its centre lies in as
many connected faces as its depth. -/
theorem injOn_closure_wallComponent (hB : IsCornerBox e z ε)
    (hfaces : {F ∈ connectedFaces (m := m) X | z ∈ F}.encard = cornerIndex (m := m) z) :
    Set.InjOn (fun p => closure (wallComponent e z ε p)) {p : Fin m | (e z).1 p = 0} := by
  have hfin : ({p : Fin m | (e z).1 p = 0}).Finite := Set.toFinite _
  apply hfin.injOn_of_encard_image_eq
  have himg : (fun p => closure (wallComponent e z ε p)) '' {p : Fin m | (e z).1 p = 0} =
      {F ∈ connectedFaces (m := m) X | z ∈ F} := by
    ext F
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hB.closure_wallComponent_mem hp
    · rintro ⟨hF, hzF⟩
      obtain ⟨p, hp, rfl⟩ := hB.exists_eq_closure_wallComponent hF
        ⟨z, hzF, mem_cornerBox_self hB.mem_source hB.pos⟩
      exact ⟨p, hp, rfl⟩
  rw [himg, hfaces, hB.cornerIndex_eq_card hB.mem_source, ← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext p
  simp

/-- **The trace of the connected face of a wall on a corner box** is the set on which the
coordinate of the wall vanishes. -/
theorem mem_closure_wallComponent_iff (hB : IsCornerBox e z ε)
    (hfaces : {F ∈ connectedFaces (m := m) X | z ∈ F}.encard = cornerIndex (m := m) z)
    {p : Fin m} (hp : (e z).1 p = 0) {y : X} (hy : y ∈ cornerBox e z ε) :
    y ∈ closure (wallComponent e z ε p) ↔ (e y).1 p = 0 := by
  constructor
  · intro hyK
    by_contra hne
    have hV : IsOpen {y' | y' ∈ e.source ∧ (dist (e y').1 (e z).1 < ε ∧ (e y').1 p ≠ 0)} :=
      e.isOpen_inter_preimage
        ((isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).inter
          (isOpen_ne_fun ((EuclideanSpace.proj p).continuous.comp continuous_subtype_val)
            continuous_const))
    obtain ⟨y', hy'V, hy'K⟩ := mem_closure_iff.1 hyK _ hV ⟨hy.1, hy.2, hne⟩
    have hy'U : y' ∈ cornerBox e z ε := ⟨hy'V.1, hy'V.2.1⟩
    obtain ⟨y0, hy0⟩ := hB.wall_nonempty hp
    rw [hB.wallComponent_eq hy0] at hy'K
    have hy'F : y' ∈ {x : X | cornerIndex (m := m) x = 1} := connectedComponentIn_subset _ _ hy'K
    have hy'1 : cornerIndex (m := m) y' = 1 := hy'F
    rw [hB.cornerIndex_eq_card hy'V.1, Finset.card_eq_one] at hy'1
    obtain ⟨q, hq⟩ := hy'1
    have hy'q : y' ∈ cornerStratum e z ε {q} := ⟨hy'U, fun r => by rw [← hq]; simp⟩
    have hq0 : (e y').1 q = 0 := (hy'q.2 q).2 (Finset.mem_singleton_self q)
    have hqp : q ≠ p := fun h => hy'V.2.2 (h ▸ hq0)
    have hcomp : wallComponent e z ε q = wallComponent e z ε p := by
      rw [hB.wallComponent_eq hy'q, hB.wallComponent_eq hy0]
      exact (connectedComponentIn_eq hy'K).symm
    exact hqp (hB.injOn_closure_wallComponent hfaces (hB.apply_eq_zero hy'U hq0) hp
      (by simp only [hcomp]))
  · intro h0
    exact closure_mono (hB.wall_subset_wallComponent p)
      (mem_closure_cornerStratum hB.mem_target hy fun q hq => by rwa [Finset.mem_singleton.1 hq])

/-- **A face is one wall near each of its points**: in a corner box around a point `z` of a face
`S` of a manifold with faces, `S` is the set on which one coordinate vanishes, and it contains
the connected face of that wall. -/
theorem exists_wall_of_isFace (hB : IsCornerBox e z ε)
    (hfaces : {F ∈ connectedFaces (m := m) X | z ∈ F}.encard = cornerIndex (m := m) z)
    {S : Set X} (hS : IsFace (m := m) X S) (hz : z ∈ S) :
    ∃ p, (e z).1 p = 0 ∧ closure (wallComponent e z ε p) ⊆ S ∧
      ∀ y ∈ cornerBox e z ε, y ∈ S ↔ (e y).1 p = 0 := by
  obtain ⟨𝓕, h𝓕, hdisj, rfl⟩ := hS
  obtain ⟨F, hF, hzF⟩ := hz
  obtain ⟨p, hp, rfl⟩ := hB.exists_eq_closure_wallComponent (h𝓕 hF)
    ⟨z, hzF, mem_cornerBox_self hB.mem_source hB.pos⟩
  refine ⟨p, hp, subset_sUnion_of_mem hF, fun y hy => ⟨?_, fun h0 =>
    ⟨_, hF, (hB.mem_closure_wallComponent_iff hfaces hp hy).2 h0⟩⟩⟩
  rintro ⟨F', hF', hyF'⟩
  obtain ⟨q, hq, rfl⟩ := hB.exists_eq_closure_wallComponent (h𝓕 hF') ⟨y, hyF', hy⟩
  have hzq := (hB.closure_wallComponent_mem hq).2
  have hEq : closure (wallComponent e z ε q) = closure (wallComponent e z ε p) := by
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hF' hF hne) hzq hzF
  rw [hEq] at hyF'
  exact (hB.mem_closure_wallComponent_iff hfaces hp hy).1 hyF'

/-- A face that does not contain the centre of a corner box does not meet the box. -/
theorem disjoint_of_isFace (hB : IsCornerBox e z ε) {S : Set X} (hS : IsFace (m := m) X S)
    (hz : z ∉ S) : Disjoint S (cornerBox e z ε) := by
  rw [Set.disjoint_left]
  rintro y hyS hyU
  obtain ⟨𝓕, h𝓕, -, rfl⟩ := hS
  obtain ⟨F, hF, hyF⟩ := hyS
  obtain ⟨p, hp, rfl⟩ := hB.exists_eq_closure_wallComponent (h𝓕 hF) ⟨y, hyF, hyU⟩
  exact hz ⟨_, hF, (hB.closure_wallComponent_mem hp).2⟩

/-- **Two faces without a common connected face are two different walls** near each of their
common points: in a corner box around `z`, the points of depth `2` of their intersection form a
stratum, which is preconnected and has `z` in its closure; and when `z` has depth `2`, every
point of depth `2` of the box lies in the second face. -/
theorem inter_of_isFace (hB : IsCornerBox e z ε)
    (hfaces : {F ∈ connectedFaces (m := m) X | z ∈ F}.encard = cornerIndex (m := m) z)
    {S S' : Set X} (hS : IsFace (m := m) X S) (hS' : IsFace (m := m) X S') (hz : z ∈ S)
    (hz' : z ∈ S') (hno : ∀ F ∈ connectedFaces (m := m) X, ¬F ⊆ S ∩ S') :
    IsPreconnected
        {y | y ∈ cornerBox e z ε ∧ y ∈ S ∧ y ∈ S' ∧ cornerIndex (m := m) y = 2} ∧
      z ∈ closure
        {y | y ∈ cornerBox e z ε ∧ y ∈ S ∧ y ∈ S' ∧ cornerIndex (m := m) y = 2} ∧
      (cornerIndex (m := m) z = 2 → ∀ y ∈ cornerBox e z ε,
        cornerIndex (m := m) y = 2 → y ∈ S') := by
  obtain ⟨p, hp, hpS, hpiff⟩ := hB.exists_wall_of_isFace hfaces hS hz
  obtain ⟨q, hq, hqS, hqiff⟩ := hB.exists_wall_of_isFace hfaces hS' hz'
  have hpq : p ≠ q := by
    rintro rfl
    exact hno _ (hB.closure_wallComponent_mem hp).1 (subset_inter hpS hqS)
  have hset : {y | y ∈ cornerBox e z ε ∧ y ∈ S ∧ y ∈ S' ∧ cornerIndex (m := m) y = 2} =
      cornerStratum e z ε {p, q} := by
    ext y
    constructor
    · rintro ⟨hyU, hyS, hyS', hy2⟩
      have h1 := (hpiff y hyU).1 hyS
      have h2 := (hqiff y hyU).1 hyS'
      rw [hB.cornerIndex_eq_card hyU.1] at hy2
      have hsub : ({p, q} : Finset (Fin m)) ⊆
          Finset.univ.filter fun r : Fin m => (e y).1 r = 0 := by
        intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · simpa using h1
        · simpa using h2
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hy2, Finset.card_pair hpq])
      refine ⟨hyU, fun r => ?_⟩
      rw [heq]
      simp
    · intro hy
      have h1 : (e y).1 p = 0 := (hy.2 p).2 (by simp)
      have h2 : (e y).1 q = 0 := (hy.2 q).2 (by simp)
      exact ⟨hy.1, (hpiff y hy.1).2 h1, (hqiff y hy.1).2 h2, by
        rw [hB.cornerIndex_eq_card_of_mem hy, Finset.card_pair hpq]⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hset]
    exact isPreconnected_cornerStratum hB.mem_target _
  · rw [hset]
    refine mem_closure_cornerStratum hB.mem_target (mem_cornerBox_self hB.mem_source hB.pos) ?_
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq
  · intro hz2 y hyU hy2
    refine (hqiff y hyU).2 ?_
    have hzset : (Finset.univ.filter fun r : Fin m => (e z).1 r = 0) = {p, q} := by
      symm
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro r hr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · simpa using hp
        · simpa using hq
      · rw [← hB.cornerIndex_eq_card hB.mem_source, hz2, Finset.card_pair hpq]
    have hysub : (Finset.univ.filter fun r : Fin m => (e y).1 r = 0) ⊆ {p, q} := by
      rw [← hzset]
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hB.apply_eq_zero hyU hr
    have hyeq := Finset.eq_of_subset_of_card_le hysub (by
      rw [← hB.cornerIndex_eq_card hyU.1, hy2, Finset.card_pair hpq])
    have hmem : q ∈ (Finset.univ.filter fun r : Fin m => (e y).1 r = 0) := by
      rw [hyeq]
      simp
    simpa using hmem

end IsCornerBox

/-- A face of a smooth manifold with corners is a closed set. -/
theorem IsFace.isClosed {S : Set X} (hS : IsFace (m := m) X S) : IsClosed S := by
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_contra hzS
  obtain ⟨ε, hB⟩ := exists_isCornerBox (m := m) z
  obtain ⟨y, hyU, hyS⟩ := mem_closure_iff.1 hz _ isOpen_cornerBox
    (mem_cornerBox_self hB.mem_source hB.pos)
  exact Set.disjoint_left.1 (hB.disjoint_of_isFace hS hzS) hyS hyU

/-- **Two faces of a manifold with faces that share no connected face meet in a face of the
first.** Let `X` be a manifold with faces: a smooth manifold with corners each point of which
lies in as many connected faces as its depth. If `S` and `S'` are faces of `X` and no connected
face of `X` lies in both, then `S ∩ S'` is a union of pairwise disjoint connected faces of the
face `S`: closures of components of the set of the points of `S` of depth `2`. -/
theorem isFaceOfFace_inter_of_isFace
    (hfaces : ∀ x : X,
      {F ∈ connectedFaces (m := m) X | x ∈ F}.encard = cornerIndex (m := m) x)
    {S S' : Set X} (hS : IsFace (m := m) X S) (hS' : IsFace (m := m) X S')
    (hno : ∀ F ∈ connectedFaces (m := m) X, ¬F ⊆ S ∩ S') :
    IsFaceOfFace (m := m) X S (S ∩ S') := by
  choose ε hB using fun z : X => exists_isCornerBox (m := m) z
  -- the box `U z` around `z`, and the points `W z` of depth `2` of `S ∩ S'` in it
  set U : X → Set X := fun z => cornerBox (chartAt (EuclideanQuadrant m) z) z (ε z) with hU
  set S₂ : Set X := {y | y ∈ S ∧ cornerIndex (m := m) y = 2} with hS₂
  set W : X → Set X :=
    fun z => {y | y ∈ U z ∧ y ∈ S ∧ y ∈ S' ∧ cornerIndex (m := m) y = 2} with hW
  have hUopen : ∀ z, IsOpen (U z) := fun z => isOpen_cornerBox
  have hzU : ∀ z, z ∈ U z := fun z => mem_cornerBox_self (hB z).mem_source (hB z).pos
  have hWS₂ : ∀ z, W z ⊆ S₂ := fun z u hu => ⟨hu.2.1, hu.2.2.2⟩
  have hlocal : ∀ z, z ∈ S → z ∈ S' → IsPreconnected (W z) ∧ z ∈ closure (W z) ∧
      (cornerIndex (m := m) z = 2 → ∀ y ∈ U z, cornerIndex (m := m) y = 2 → y ∈ S') :=
    fun z hz hz' => (hB z).inter_of_isFace (hfaces z) hS hS' hz hz' hno
  -- the component in `S₂` of a point of `S'` stays in `S'`
  have hcomp : ∀ x, x ∈ S₂ → x ∈ S' → connectedComponentIn S₂ x ⊆ S' := by
    intro x hxS₂ hxS'
    set O₁ : Set X := ⋃ z ∈ {z | z ∈ S₂ ∧ z ∈ S'}, U z with hO₁
    set O₂ : Set X := ⋃ z ∈ {z | z ∈ S₂ ∧ z ∉ S'}, U z with hO₂
    have hO₁open : IsOpen O₁ := isOpen_biUnion fun z _ => hUopen z
    have hO₂open : IsOpen O₂ := isOpen_biUnion fun z _ => hUopen z
    have h1 : ∀ y, y ∈ S₂ → y ∈ O₁ → y ∈ S' := by
      intro y hyS₂ hyO
      obtain ⟨z, hz, hyU⟩ := mem_iUnion₂.1 hyO
      exact (hlocal z hz.1.1 hz.2).2.2 hz.1.2 y hyU hyS₂.2
    have h2 : ∀ y, y ∈ O₂ → y ∉ S' := by
      intro y hyO hyS'
      obtain ⟨z, hz, hyU⟩ := mem_iUnion₂.1 hyO
      exact Set.disjoint_left.1 ((hB z).disjoint_of_isFace hS' hz.2) hyS' hyU
    have hsub : connectedComponentIn S₂ x ⊆ S₂ := connectedComponentIn_subset _ _
    have hcover : connectedComponentIn S₂ x ⊆ O₁ ∪ O₂ := by
      intro y hy
      by_cases hyS' : y ∈ S'
      · exact Or.inl
          (mem_biUnion (show y ∈ {z | z ∈ S₂ ∧ z ∈ S'} from ⟨hsub hy, hyS'⟩) (hzU y))
      · exact Or.inr
          (mem_biUnion (show y ∈ {z | z ∈ S₂ ∧ z ∉ S'} from ⟨hsub hy, hyS'⟩) (hzU y))
    have hempty : connectedComponentIn S₂ x ∩ (O₁ ∩ O₂) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro y ⟨hy, hy1, hy2⟩
      exact h2 y hy2 (h1 y (hsub hy) hy1)
    rcases isPreconnected_iff_subset_of_disjoint.1 isPreconnected_connectedComponentIn O₁ O₂
      hO₁open hO₂open hcover hempty with h | h
    · exact fun y hy => h1 y (hsub hy) (h hy)
    · exact absurd hxS' (h2 x (h (mem_connectedComponentIn hxS₂)))
  have hGsub : ∀ x, x ∈ S₂ → x ∈ S' →
      closure (connectedComponentIn S₂ x) ⊆ S ∩ S' := by
    intro x hxS₂ hxS'
    refine closure_minimal (fun y hy => ⟨?_, hcomp x hxS₂ hxS' hy⟩)
      (hS.isClosed.inter hS'.isClosed)
    have hyS₂ : y ∈ S₂ := connectedComponentIn_subset _ _ hy
    exact hyS₂.1
  refine ⟨{G | ∃ x, x ∈ S₂ ∧ x ∈ S' ∧ G = closure (connectedComponentIn S₂ x)},
    ?_, ?_, ?_⟩
  · rintro G ⟨x, hxS₂, -, rfl⟩
    exact ⟨x, hxS₂.1, hxS₂.2, rfl⟩
  · rintro G ⟨x, hxS₂, hxS', rfl⟩ G' ⟨x', hx'S₂, hx'S', rfl⟩ hne
    rw [Function.onFun, id, id, Set.disjoint_left]
    intro z hzG hzG'
    apply hne
    have hzS := hGsub x hxS₂ hxS' hzG
    obtain ⟨hpre, -, -⟩ := hlocal z hzS.1 hzS.2
    obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.1 hzG _ (hUopen z) (hzU z)
    obtain ⟨y', hy'U, hy'C⟩ := mem_closure_iff.1 hzG' _ (hUopen z) (hzU z)
    have hyS₂ : y ∈ S₂ := connectedComponentIn_subset _ _ hyC
    have hy'S₂ : y' ∈ S₂ := connectedComponentIn_subset _ _ hy'C
    have hyW : y ∈ W z := ⟨hyU, hyS₂.1, hcomp x hxS₂ hxS' hyC, hyS₂.2⟩
    have hy'W : y' ∈ W z := ⟨hy'U, hy'S₂.1, hcomp x' hx'S₂ hx'S' hy'C, hy'S₂.2⟩
    have hy'y : y' ∈ connectedComponentIn S₂ y :=
      hpre.subset_connectedComponentIn hyW (hWS₂ z) hy'W
    rw [connectedComponentIn_eq hyC, connectedComponentIn_eq hy'C, connectedComponentIn_eq hy'y]
  · apply subset_antisymm
    · rintro z ⟨hzS, hzS'⟩
      obtain ⟨hpre, hzcl, -⟩ := hlocal z hzS hzS'
      obtain ⟨x, hxW⟩ := closure_nonempty_iff.1 ⟨z, hzcl⟩
      refine mem_sUnion.2 ⟨_, ⟨x, hWS₂ z hxW, hxW.2.2.1, rfl⟩, ?_⟩
      exact closure_mono (hpre.subset_connectedComponentIn hxW (hWS₂ z)) hzcl
    · apply sUnion_subset
      rintro G ⟨x, hxS₂, hxS', rfl⟩
      exact hGsub x hxS₂ hxS'

/-- **The two forms of requirement (2) of an ⟨n⟩-manifold agree.** In a manifold with faces
`X`, two faces `S` and `S'` meet in a face of `S` and of `S'` if and only if no connected face of
`X` lies in both of them. -/
theorem isFaceOfFace_inter_iff
    (hfaces : ∀ x : X,
      {F ∈ connectedFaces (m := m) X | x ∈ F}.encard = cornerIndex (m := m) x)
    {S S' : Set X} (hS : IsFace (m := m) X S) (hS' : IsFace (m := m) X S') :
    IsFaceOfFace (m := m) X S (S ∩ S') ∧ IsFaceOfFace (m := m) X S' (S ∩ S') ↔
      ∀ F ∈ connectedFaces (m := m) X, ¬F ⊆ S ∩ S' := by
  constructor
  · rintro ⟨⟨𝓖, h𝓖, -, hG⟩, -⟩ F ⟨x, hx1, rfl⟩ hsub
    have hx : x ∈ S ∩ S' := hsub (subset_closure (mem_connectedComponentIn hx1))
    rw [hG] at hx
    obtain ⟨G, hGmem, hxG⟩ := hx
    obtain ⟨x₀, -, -, rfl⟩ := h𝓖 hGmem
    obtain ⟨ε, hB⟩ := exists_isCornerBox (m := m) x
    obtain ⟨y, hyU, hyC⟩ := mem_closure_iff.1 hxG _ isOpen_cornerBox
      (mem_cornerBox_self hB.mem_source hB.pos)
    have hy : y ∈ {y | y ∈ S ∧ cornerIndex (m := m) y = 2} :=
      connectedComponentIn_subset _ _ hyC
    have hle := hB.cornerIndex_le hyU
    rw [hy.2, hx1] at hle
    exact absurd hle (by decide)
  · intro hno
    refine ⟨isFaceOfFace_inter_of_isFace hfaces hS hS' hno, ?_⟩
    have h := isFaceOfFace_inter_of_isFace hfaces hS' hS fun F hF hsub =>
      hno F hF (by rwa [inter_comm])
    rwa [inter_comm] at h

end Walls

section Janich

variable {m n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanQuadrant m) X]

/-- In a Jänich structure no connected face of `X` lies in two different faces of the list:
such a face has a point of depth `1`, and the points common to two faces of the list have depth
at least `2`. -/
theorem JanichStructure.not_subset_inter (J : JanichStructure (m := m) X n) (i j : Fin n)
    (hij : i ≠ j) : ∀ F ∈ connectedFaces (m := m) X, ¬F ⊆ J.face i ∩ J.face j :=
  haveI := J.isManifold
  (isFaceOfFace_inter_iff J.encard_connectedFaces (J.isFace i) (J.isFace j)).1
    (J.isFaceOfFace_inter i j hij)

/-- The Jänich structure on a manifold with faces `X` given by a list of faces that cover the
boundary and of which no two share a connected face of `X`: any two of them then meet in a face
of each, by `ChartedSpace.isFaceOfFace_inter_iff`. -/
def JanichStructure.ofNotSubsetInter
    [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X] (face : Fin n → Set X)
    (encard_connectedFaces : ∀ x : X,
      {F ∈ connectedFaces (m := m) X | x ∈ F}.encard = cornerIndex (m := m) x)
    (isFace : ∀ i, IsFace (m := m) X (face i))
    (iUnion_face : ⋃ i, face i = (modelWithCornersEuclideanQuadrant m).boundary X)
    (not_subset_inter :
      ∀ i j, i ≠ j → ∀ F ∈ connectedFaces (m := m) X, ¬F ⊆ face i ∩ face j) :
    JanichStructure (m := m) X n where
  face := face
  encard_connectedFaces := encard_connectedFaces
  isFace := isFace
  iUnion_face := iUnion_face
  isFaceOfFace_inter i j hij :=
    (isFaceOfFace_inter_iff encard_connectedFaces (isFace i) (isFace j)).2
      (not_subset_inter i j hij)

@[simp]
theorem JanichStructure.ofNotSubsetInter_face
    [IsManifold (modelWithCornersEuclideanQuadrant m) ∞ X] (face : Fin n → Set X)
    (encard_connectedFaces : ∀ x : X,
      {F ∈ connectedFaces (m := m) X | x ∈ F}.encard = cornerIndex (m := m) x)
    (isFace : ∀ i, IsFace (m := m) X (face i))
    (iUnion_face : ⋃ i, face i = (modelWithCornersEuclideanQuadrant m).boundary X)
    (not_subset_inter :
      ∀ i j, i ≠ j → ∀ F ∈ connectedFaces (m := m) X, ¬F ⊆ face i ∩ face j) :
    (JanichStructure.ofNotSubsetInter face encard_connectedFaces isFace iUnion_face
      not_subset_inter).face = face :=
  rfl

end Janich

end ChartedSpace
