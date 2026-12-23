/-
A simple curve is isotopic to the curve of an itinerary or to a loop in one face.
-/
import Canon.Lemmas.MarkedSurface.ArcCurve.EdgeClosure
import Canon.Lemmas.MarkedSurface.ArcCurve.Returns
import Canon.Lemmas.MarkedSurface.ArcCurve.Tame
import Canon.Lemmas.MarkedSurface.DiskTangle.Arcs
import Canon.Lemmas.MarkedSurface.GeneralPosition.Main
import Canon.Lemmas.MarkedSurface.Numbering.Product
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Topology.Order.IntermediateValue

/-!
# From simple curves to itineraries

The closed interior edges of an ideal triangulation form a curve diagram.  A simple curve between
marked points can be moved into general position with it; then it crosses the edges finitely
often and at each crossing passes from one side of the edge to the other, so it is the curve of
an itinerary, or a loop inside one face.

## Main results

* `exists_tendsto_of_finite_fibre`: lifting limits through a map with a finite fibre.
* `MarkedSurface.finite_preimage_discMap`: the fibres of a face disc are finite.
* `MarkedSurface.not_both_of_transversal_crossing`: a crossing changes the side.
* `MarkedSurface.exists_carrier_eq_or_isFaceLoop`: a transversal curve is cut into an itinerary.
* `MarkedSurface.exists_itinerary_or_isFaceLoop`: the theorem.
-/

open Set Metric Topology Filter Surface Surface.TriangleDisc
open scoped Manifold unitInterval

/-- A map into a compact set whose image under a map with a finite fibre tends to a point has a
limit in the fibre, along a filter with a basis of connected sets on which it is continuous. -/
theorem exists_tendsto_of_finite_fibre {X Y A : Type*} [MetricSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace A] {ψ : X → Y} {s : Set X} (hs : IsCompact s)
    (hψ : ContinuousOn ψ s) {y : Y} (hfin : (s ∩ ψ ⁻¹' {y}).Finite) {l : Filter A} [l.NeBot]
    (hl : ∀ t ∈ l, ∃ t' ∈ l, t' ⊆ t ∧ IsPreconnected t') {z : A → X} {D : Set A} (hD : D ∈ l)
    (hz : ContinuousOn z D) (hzs : MapsTo z D s) (hlim : Tendsto (ψ ∘ z) l (𝓝 y)) :
    ∃ w ∈ s, ψ w = y ∧ Tendsto z l (𝓝 w) := by
  -- eventually within any distance of the fibre
  have hnear : ∀ ε > 0, ∀ᶠ a in l, ∃ w ∈ s ∩ ψ ⁻¹' {y}, dist (z a) w < ε := by
    intro ε hε
    have hc : IsCompact (s \ ⋃ w ∈ s ∩ ψ ⁻¹' {y}, ball w ε) :=
      hs.diff (isOpen_biUnion fun _ _ => isOpen_ball)
    have hy : y ∉ ψ '' (s \ ⋃ w ∈ s ∩ ψ ⁻¹' {y}, ball w ε) := by
      rintro ⟨x, ⟨hxs, hxU⟩, hxy⟩
      exact hxU (mem_biUnion ⟨hxs, hxy⟩ (mem_ball_self hε))
    filter_upwards [hD, hlim.eventually ((hc.image_of_continuousOn
      (hψ.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds hy)] with a haD ha
    have hmem : z a ∈ ⋃ w ∈ s ∩ ψ ⁻¹' {y}, ball w ε :=
      by_contra fun h => ha (mem_image_of_mem ψ ⟨hzs haD, h⟩)
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hmem
    exact ⟨w, hw, hzw⟩
  -- the points of the fibre are apart
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ w ∈ s ∩ ψ ⁻¹' {y}, ∀ w' ∈ s ∩ ψ ⁻¹' {y}, w ≠ w' →
      2 * ε < dist w w' := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ w ∈ s ∩ ψ ⁻¹' {y}, ∀ w' ∈ s ∩ ψ ⁻¹' {y}, w ≠ w' →
        2 * ε < dist w w' := by
      rw [eventually_all_finite hfin]
      intro w _
      rw [eventually_all_finite hfin]
      intro w' _
      by_cases hne : w = w'
      · exact Eventually.of_forall fun _ h => absurd hne h
      · refine (eventually_nhdsWithin_of_eventually_nhds ?_).mono fun _ h _ => h
        exact ((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).eventually
          (eventually_lt_nhds (dist_pos.2 hne))
    obtain ⟨ε, hε, hε0⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε0, hε⟩
  obtain ⟨t, ht, htsub, htc⟩ := hl _ (inter_mem hD (hnear ε hε))
  obtain ⟨a₀, ha₀⟩ := Filter.nonempty_of_mem ht
  obtain ⟨w, hw, hzw⟩ := (htsub ha₀).2
  have hball : z '' t ⊆ ball w ε := by
    refine ((htc.image z (hz.mono fun a ha => (htsub ha).1))).subset_left_of_subset_union
      isOpen_ball (isOpen_biUnion fun w' (_ : w' ∈ (s ∩ ψ ⁻¹' {y}) \ {w}) => isOpen_ball)
      (v := ⋃ w' ∈ (s ∩ ψ ⁻¹' {y}) \ {w}, ball w' ε) ?_ ?_
      ⟨z a₀, mem_image_of_mem z ha₀, hzw⟩
    · rw [disjoint_left]
      intro x hx hx'
      obtain ⟨w', hw', hxw'⟩ := mem_iUnion₂.1 hx'
      have := hsep w hw w' hw'.1 (Ne.symm hw'.2)
      linarith [dist_triangle_left w w' x, mem_ball.1 hx, mem_ball.1 hxw']
    · rintro _ ⟨a, ha, rfl⟩
      obtain ⟨w', hw', hd⟩ := (htsub ha).2
      by_cases e : w' = w
      · exact Or.inl (e ▸ hd)
      · exact Or.inr (mem_biUnion (show w' ∈ (s ∩ ψ ⁻¹' {y}) \ {w} from ⟨hw', e⟩) hd)
  refine ⟨w, hw.1, hw.2, Metric.tendsto_nhds.2 fun δ hδ => ?_⟩
  filter_upwards [ht, hnear (min δ ε) (lt_min hδ hε)] with a ha ⟨w', hw', hd⟩
  have e : w' = w := by
    by_contra e
    have := hsep w hw w' hw' (Ne.symm e)
    linarith [dist_triangle_left w w' (z a), mem_ball.1 (hball (mem_image_of_mem z ha)),
      hd.trans_le (min_le_right δ ε)]
  exact e ▸ hd.trans_le (min_le_left δ ε)

namespace MarkedSurface

variable {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K] {P : Set K} {F ι : Type*}
  {T : Surface.IdealTriangulation {x : K // x ∉ P} F ι}

/-- A point has finitely many preimages in one closed face disc. -/
theorem finite_preimage_discMap (hP : P.Finite) (f : F) (y : K) :
    (closedBall (0 : ℂ) 1 ∩ discMap T f ⁻¹' {y}).Finite := by
  have h1 : {z ∈ ball (0 : ℂ) 1 | discMap T f z = y}.Subsingleton := fun z hz w hw =>
    (eq_of_discMap_eq_of_mem_ball hP hz.1 (ball_subset_closedBall hw.1)
      (hz.2.trans hw.2.symm)).2
  have h2 : ∀ k : Fin 3,
      {z | ∃ t ∈ Ioo (0 : ℝ) 1, z = sideArc k t ∧ discMap T f z = y}.Subsingleton := by
    rintro k _ ⟨t, ht, rfl, e⟩ _ ⟨s, hs, rfl, e'⟩
    rcases (discMap_sideArc_eq_iff ht.1 ht.2 hs.1 hs.2).1 (e.trans e'.symm) with
      ⟨-, rfl⟩ | ⟨hne, -⟩
    · rfl
    · exact absurd rfl hne
  refine ((h1.finite.union (finite_range corner)).union
    (finite_iUnion fun k => (h2 k).finite)).subset ?_
  rintro z ⟨hz, hzy⟩
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hz) with hn | hn
  · by_cases hc : z ∈ range corner
    · exact Or.inl (Or.inr hc)
    · obtain ⟨k, t, ht, rfl⟩ := exists_eq_sideArc (mem_sphere_zero_iff_norm.2 hn)
      refine Or.inr (mem_iUnion.2 ⟨k, t, ⟨lt_of_le_of_ne ht.1 fun e => hc ?_,
        lt_of_le_of_ne ht.2 fun e => hc ?_⟩, rfl, hzy⟩)
      · exact ⟨k, by rw [← e, sideArc_zero]⟩
      · exact ⟨k + 1, by rw [e, sideArc_one]⟩
  · exact Or.inl (Or.inl ⟨mem_ball_zero_iff.2 hn, hzy⟩)

variable [ChartedSpace (EuclideanHalfSpace 2) K]

omit [T2Space K] [CompactSpace K] in
/-- A point with a planar chart is no boundary point. -/
theorem notMem_boundary_of_planarChart (e : OpenPartialHomeomorph K ℂ) {x : K}
    (hx : x ∈ e.source) : x ∉ (𝓡∂ 2).boundary K := by
  intro hb
  obtain ⟨e', hxe', h0⟩ := exists_halfPlanarChart_of_mem_boundary hb
  exact (im_pos_of_planarChart e' e hxe' hx).ne' (by rw [h0, Complex.zero_im])

omit [CompactSpace K] in
/-- The images of the open faces cover the points off the marked points, the boundary and the
interior edges. -/
theorem exists_mem_image_ball (hP : P.Finite) {x : K} (hxP : x ∉ P)
    (hxB : x ∉ (𝓡∂ 2).boundary K)
    (hxD : ∀ e, ¬ T.IsBoundaryEdge e → x ∉ Subtype.val '' T.edgeSet e) :
    ∃ f, x ∈ discMap T f '' ball (0 : ℂ) 1 := by
  obtain ⟨f, z, hz, hzc, rfl⟩ := exists_discMap_eq (T := T) hxP
  rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hz) with hn | hn
  · obtain ⟨k, t, ht, rfl⟩ := exists_eq_sideArc (mem_sphere_zero_iff_norm.2 hn)
    have h0 : 0 < t := lt_of_le_of_ne ht.1 fun e => hzc ⟨k, by rw [← e, sideArc_zero]⟩
    have h1 : t < 1 := lt_of_le_of_ne ht.2 fun e => hzc ⟨k + 1, by rw [e, sideArc_one]⟩
    refine absurd (discMap_sideArc_mem_edgeSet f k h0 h1) (hxD _ fun hb => hxB ?_)
    exact (discMap_sideArc_mem_boundary_iff hP f k h0 h1).2 hb
  · exact ⟨f, z, mem_ball_zero_iff.2 hn, rfl⟩

omit [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- A map into one open face lifts continuously to the open disc. -/
theorem exists_preimage_ball (hP : P.Finite) {A : Type*} [TopologicalSpace A] {f : F} {g : A → K}
    {J : Set A} (hg : ContinuousOn g J) (hJ : MapsTo g J (discMap T f '' ball (0 : ℂ) 1)) :
    ∃ z : A → ℂ, ContinuousOn z J ∧ MapsTo z J (ball (0 : ℂ) 1) ∧
      ∀ t ∈ J, discMap T f (z t) = g t := by
  refine ⟨fun t => Function.invFunOn (discMap T f) (ball 0 1) (g t), ?_,
    fun t ht => Function.invFunOn_mem (hJ ht), fun t ht => Function.invFunOn_eq (hJ ht)⟩
  rw [_root_.continuousOn_iff']
  intro U hU
  obtain ⟨V, hV, hVeq⟩ := (_root_.continuousOn_iff'.1 hg) _
    (isOpen_image_discMap (T := T) hP f (hU.inter isOpen_ball) inter_subset_right)
  refine ⟨V, hV, ?_⟩
  rw [← hVeq]
  ext t
  simp only [mem_inter_iff, mem_preimage]
  refine ⟨fun ⟨h, ht⟩ => ⟨⟨_, ⟨h, Function.invFunOn_mem (hJ ht)⟩,
    Function.invFunOn_eq (hJ ht)⟩, ht⟩, fun ⟨⟨w, hw, e⟩, ht⟩ => ⟨?_, ht⟩⟩
  obtain ⟨-, e'⟩ := eq_of_discMap_eq_of_mem_ball hP hw.2
    (ball_subset_closedBall (Function.invFunOn_mem (hJ ht)))
    (e.trans (Function.invFunOn_eq (hJ ht)).symm)
  exact e' ▸ hw.1

omit [T2Space K] [CompactSpace K] [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- A point of an edge is a point of an open side of each of its faces. -/
theorem exists_discMap_sideArc_eq {f : F} {k : Fin 3} {x : K}
    (hx : x ∈ Subtype.val '' T.edgeSet (T.side f k)) :
    ∃ t ∈ Ioo (0 : ℝ) 1, discMap T f (sideArc k t) = x := by
  rw [← FareySet.range_edgeArc, ← range_comp] at hx
  obtain ⟨t, rfl⟩ := hx
  exact ⟨t, t.2, discMap_sideArc f k t.2.1 t.2.2⟩

omit [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- An edge does not meet the open faces. -/
theorem notMem_image_ball_of_mem_edgeSet (hP : P.Finite) {e : ι} {x : K}
    (hx : x ∈ Subtype.val '' T.edgeSet e) (f : F) : x ∉ discMap T f '' ball (0 : ℂ) 1 := by
  obtain ⟨f', k, rfl⟩ := T.side_surjective e
  obtain ⟨t, ht, rfl⟩ := exists_discMap_sideArc_eq hx
  rintro ⟨z, hz, hzx⟩
  obtain ⟨-, rfl⟩ := eq_of_discMap_eq_of_mem_ball hP hz
    (sphere_subset_closedBall (sideArc_mem_sphere k (Ioo_subset_Icc_self ht))) hzx
  exact (mem_ball_zero_iff.1 hz).ne
    (mem_sphere_zero_iff_norm.1 (sideArc_mem_sphere k (Ioo_subset_Icc_self ht)))

omit [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- A connected set covered by open faces lies in the one face which contains one of its
points. -/
theorem subset_image_ball_of_isPreconnected (hP : P.Finite) {U : Set K} (hU : IsPreconnected U)
    (hUf : ∀ y ∈ U, ∃ h, y ∈ discMap T h '' ball (0 : ℂ) 1) {y : K} (hy : y ∈ U) {h : F}
    (hyh : y ∈ discMap T h '' ball (0 : ℂ) 1) : U ⊆ discMap T h '' ball (0 : ℂ) 1 := by
  refine hU.subset_left_of_subset_union (isOpen_image_discMap hP h isOpen_ball subset_rfl)
    (v := ⋃ h₁ ∈ {h₁ | h₁ ≠ h}, discMap T h₁ '' ball (0 : ℂ) 1)
    (isOpen_biUnion fun h₁ _ => isOpen_image_discMap hP h₁ isOpen_ball subset_rfl)
    ?_ (fun y hy => ?_) ⟨y, hy, hyh⟩
  · rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ hy'
    obtain ⟨h₁, hne, b, hb, e⟩ := mem_iUnion₂.1 hy'
    exact hne (eq_of_discMap_eq_of_mem_ball hP hb (ball_subset_closedBall ha) e).1
  · obtain ⟨h₁, hy₁⟩ := hUf y hy
    by_cases e : h₁ = h
    · exact Or.inl (e ▸ hy₁)
    · exact Or.inr (mem_biUnion (show h₁ ∈ {h₁ | h₁ ≠ h} from e) hy₁)

omit [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- **A connected part of one open face lies at one preimage.**  Points of the open disc of
face discs which are close to preimages of a point and have their images in a connected set off
the edges, all of whose preimages in these two discs are close to such preimages, are close to
the same preimage. -/
theorem eq_of_mem_connected_part (hP : P.Finite) {f g : F} {W : Set ℂ} {ε : ℝ}
    (hsep : ∀ v ∈ W, ∀ v' ∈ W, v ≠ v' → 2 * ε < dist v v') {U : Set K} (hU : IsPreconnected U)
    (hUf : ∀ y ∈ U, ∃ h, y ∈ discMap T h '' ball (0 : ℂ) 1)
    (hUW : ∀ h, h = f ∨ h = g → ∀ q ∈ ball (0 : ℂ) 1, discMap T h q ∈ U → ∃ v ∈ W, dist q v < ε)
    {h h' : F} (hh : h = f ∨ h = g) {v v' q q' : ℂ} (hv : v ∈ W) (hv' : v' ∈ W)
    (hq : q ∈ ball (0 : ℂ) 1) (hq' : q' ∈ ball (0 : ℂ) 1) (hqv : dist q v < ε)
    (hqv' : dist q' v' < ε) (hqU : discMap T h q ∈ U) (hqU' : discMap T h' q' ∈ U) :
    (h, v) = (h', v') := by
  -- one face carries the part
  have hone : U ⊆ discMap T h '' ball (0 : ℂ) 1 :=
    subset_image_ball_of_isPreconnected hP hU hUf hqU (mem_image_of_mem _ hq)
  obtain ⟨z, hzc, hzb, hzU⟩ := exists_preimage_ball (T := T) (g := id) hP continuousOn_id hone
  obtain ⟨e₁, e₃⟩ : h' = h ∧ q' = z (discMap T h' q') :=
    eq_of_discMap_eq_of_mem_ball hP hq' (ball_subset_closedBall (hzb hqU')) (hzU _ hqU').symm
  rw [e₃] at hqv'
  have e₂ : q = z (discMap T h q) :=
    (eq_of_discMap_eq_of_mem_ball hP hq (ball_subset_closedBall (hzb hqU)) (hzU _ hqU).symm).2
  subst e₁
  refine Prod.ext rfl ?_
  by_contra hne
  have hsub : z '' U ⊆ ball v ε := by
    refine (hU.image z hzc).subset_left_of_subset_union isOpen_ball
      (v := ⋃ v₁ ∈ W \ {v}, ball v₁ ε) (isOpen_biUnion fun _ _ => isOpen_ball) ?_ ?_
      ⟨_, mem_image_of_mem z hqU, by rw [← e₂]; exact hqv⟩
    · rw [disjoint_left]
      intro y hy hy'
      obtain ⟨v₁, hv₁, hy₁⟩ := mem_iUnion₂.1 hy'
      have := hsep v hv v₁ hv₁.1 (Ne.symm hv₁.2)
      linarith [dist_triangle_left v v₁ y, mem_ball.1 hy, mem_ball.1 hy₁]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨v₁, hv₁, hd⟩ := hUW h' hh (z y) (hzb hy) ((hzU y hy).symm ▸ hy)
      by_cases e : v₁ = v
      · exact Or.inl (e ▸ hd)
      · exact Or.inr (mem_biUnion (show v₁ ∈ W \ {v} from ⟨hv₁, e⟩) hd)
  have := hsep v hv v' hv' hne
  linarith [dist_triangle_left v v' (z (discMap T h' q')),
    mem_ball.1 (hsub (mem_image_of_mem z hqU'))]

/-- **A crossing changes the side.**  Let a path cross the interior edge of the side `k` of the
face `f` in a chart in which the interior edges `D` are the real and the path the imaginary axis.
Then it does not run in the open face of `f` next to that side both before and after. -/
theorem not_both_of_transversal_crossing (hP : P.Finite) {D L : Set K} {g : ℝ → K}
    (hD : ∀ e, ¬ T.IsBoundaryEdge e → Subtype.val '' T.edgeSet e ⊆ D)
    (hDe' : ∀ y ∈ D, y ∉ P → ∃ e, y ∈ Subtype.val '' T.edgeSet e)
    {a b t₀ : ℝ} (ha : a < t₀) (hb : t₀ < b) (hgc : ContinuousOn g (Icc a b))
    (hgi : InjOn g (Icc a b)) (hgL : MapsTo g (Icc a b) L)
    (e : OpenPartialHomeomorph K ℂ) (hxe : g t₀ ∈ e.source) (hx0 : e (g t₀) = 0)
    (hDe : e '' (D ∩ e.source) = {z | z.im = 0} ∩ e.target)
    (hLe : e '' (L ∩ e.source) = {z | z.re = 0} ∩ e.target)
    {f : F} {k : Fin 3} {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hwx : discMap T f (sideArc k s) = g t₀) {z z' : ℝ → ℂ}
    (hz : MapsTo z (Ioo a t₀) (ball (0 : ℂ) 1)) (hz' : MapsTo z' (Ioo t₀ b) (ball (0 : ℂ) 1))
    (hzg : ∀ t ∈ Ioo a t₀, discMap T f (z t) = g t)
    (hlim : Tendsto z (𝓝[<] t₀) (𝓝 (sideArc k s)))
    (hlim' : Tendsto z' (𝓝[>] t₀) (𝓝 (sideArc k s))) :
    ¬ ∀ t ∈ Ioo t₀ b, discMap T f (z' t) = g t := by
  intro hzg'
  rw [image_inter_source_eq_iff] at hDe hLe
  set x := g t₀
  set w := sideArc k s with hw
  have hwb : w ∈ closedBall (0 : ℂ) 1 :=
    sphere_subset_closedBall (sideArc_mem_sphere k (Ioo_subset_Icc_self hs))
  have hxP : x ∉ P := fun h =>
    sideArc_notMem_range_corner k hs.1 hs.2 ((discMap_mem_iff hP hwb).1 (hwx.symm ▸ h))
  have hxB := notMem_boundary_of_planarChart e hxe
  -- the partner of the crossed side
  obtain ⟨f₂, l, hne, hside⟩ :
      ∃ (f₂ : F) (l : Fin 3), (f₂, l) ≠ (f, k) ∧ T.side f₂ l = T.side f k := by
    by_contra hcon
    push Not at hcon
    refine hxB (hwx ▸ (discMap_sideArc_mem_boundary_iff hP f k hs.1 hs.2).2
      ⟨(f, k), rfl, fun q hq => ?_⟩)
    by_contra hne
    exact hcon q.1 q.2 hne hq
  set w₂ := sideArc l (1 - s) with hw₂
  have hs₂ : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hw₂b : w₂ ∈ closedBall (0 : ℂ) 1 :=
    sphere_subset_closedBall (sideArc_mem_sphere l (Ioo_subset_Icc_self hs₂))
  have hw₂x : discMap T f₂ w₂ = x := by
    rw [← hwx]
    exact ((discMap_sideArc_eq_iff hs.1 hs.2 hs₂.1 hs₂.2).2
      (Or.inr ⟨hne.symm, hside.symm, rfl⟩)).symm
  -- separated preimages
  set W : Set ℂ := closedBall (0 : ℂ) 1 ∩ discMap T f ⁻¹' {x} ∪
    closedBall (0 : ℂ) 1 ∩ discMap T f₂ ⁻¹' {x} with hWdef
  have hWfin : W.Finite := (finite_preimage_discMap hP f x).union (finite_preimage_discMap hP f₂ x)
  obtain ⟨ε, hε, hsep⟩ : ∃ ε > 0, ∀ v ∈ W, ∀ v' ∈ W, v ≠ v' → 2 * ε < dist v v' := by
    have h : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v ∈ W, ∀ v' ∈ W, v ≠ v' → 2 * ε < dist v v' := by
      rw [eventually_all_finite hWfin]
      intro v _
      rw [eventually_all_finite hWfin]
      intro v' _
      by_cases hne : v = v'
      · exact Eventually.of_forall fun _ h => absurd hne h
      · refine (eventually_nhdsWithin_of_eventually_nhds ?_).mono fun _ h _ => h
        exact ((continuous_const_mul (2 : ℝ)).tendsto' 0 0 (mul_zero _)).eventually
          (eventually_lt_nhds (dist_pos.2 hne))
    obtain ⟨ε, hε, hε0⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨ε, hε0, hε⟩
  -- a small square
  have hfar : ∀ h, h = f ∨ h = f₂ → ∀ᶠ y in 𝓝 x, ∀ q ∈ closedBall (0 : ℂ) 1,
      discMap T h q = y → ∃ v ∈ W, dist q v < ε := by
    intro h hh
    have hc : IsCompact (closedBall (0 : ℂ) 1 \ ⋃ v ∈ W, ball v ε) :=
      (isCompact_closedBall 0 1).diff (isOpen_biUnion fun _ _ => isOpen_ball)
    have hy : x ∉ discMap T h '' (closedBall (0 : ℂ) 1 \ ⋃ v ∈ W, ball v ε) := by
      rintro ⟨q, ⟨hqb, hqU⟩, hqx⟩
      refine hqU (mem_biUnion (x := q) ?_ (mem_ball_self hε))
      rcases hh with rfl | rfl
      exacts [Or.inl ⟨hqb, hqx⟩, Or.inr ⟨hqb, hqx⟩]
    filter_upwards [(hc.image_of_continuousOn ((continuousOn_discMap hP h).mono
      sdiff_subset)).isClosed.isOpen_compl.mem_nhds hy] with y hy q hq hqy
    obtain ⟨v, hv, hd⟩ := mem_iUnion₂.1 (by_contra fun hU => hy ⟨q, ⟨hq, hU⟩, hqy⟩ :
      q ∈ ⋃ v ∈ W, ball v ε)
    exact ⟨v, hv, hd⟩
  obtain ⟨r, hr, hrball⟩ : ∃ r > 0, ∀ c ∈ ball (0 : ℂ) r, c ∈ e.target ∧ e.symm c ∉ P ∧
      ∀ h, h = f ∨ h = f₂ → ∀ q ∈ closedBall (0 : ℂ) 1, discMap T h q = e.symm c →
        ∃ v ∈ W, dist q v < ε := by
    have hev : ∀ᶠ y in 𝓝 x, y ∉ P ∧ ∀ h, h = f ∨ h = f₂ → ∀ q ∈ closedBall (0 : ℂ) 1,
        discMap T h q = y → ∃ v ∈ W, dist q v < ε := by
      filter_upwards [hP.isClosed.isOpen_compl.mem_nhds hxP, hfar f (Or.inl rfl),
        hfar f₂ (Or.inr rfl)] with y h1 h2 h3
      exact ⟨h1, fun h hh => hh.elim (fun e' => e' ▸ h2) fun e' => e' ▸ h3⟩
    have ht : Tendsto e.symm (𝓝 (0 : ℂ)) (𝓝 x) := by
      have h1 := (e.continuousAt_symm (e.map_source hxe)).tendsto
      rwa [e.left_inv hxe, hx0] at h1
    obtain ⟨r, hr, hsub⟩ := Metric.eventually_nhds_iff.1
      ((eventually_mem_set.2 (e.open_target.mem_nhds (hx0 ▸ e.map_source hxe))).and
        (ht.eventually hev))
    exact ⟨r, hr, fun c hc => hsub (mem_ball.1 hc)⟩
  -- the two halves of the square
  have hone : ∀ A : Set ℂ, Convex ℝ A → A ⊆ ball 0 r → (∀ c ∈ A, c.im ≠ 0) →
      ∀ h h', (h = f ∨ h = f₂) → ∀ v ∈ W, ∀ v' ∈ W, ∀ q ∈ ball (0 : ℂ) 1, ∀ q' ∈ ball (0 : ℂ) 1,
        dist q v < ε → dist q' v' < ε → discMap T h q ∈ e.symm '' A →
          discMap T h' q' ∈ e.symm '' A → (h, v) = (h', v') := by
    intro A hA hAr hA0 h h' hh v hv v' hv' q hq q' hq'
    refine eq_of_mem_connected_part (f := f) (g := f₂) hP hsep
      (hA.isPreconnected.image _ (e.continuousOn_symm.mono fun c hc => (hrball c (hAr hc)).1))
      ?_ ?_ hh hv hv' hq hq'
    · rintro _ ⟨c, hc, rfl⟩
      obtain ⟨hct, hcP, -⟩ := hrball c (hAr hc)
      refine exists_mem_image_ball hP hcP
        (notMem_boundary_of_planarChart e (e.map_target hct)) fun ed hed hmem => hA0 c hc ?_
      have h1 : (e (e.symm c)).im = 0 := (hDe _ (e.map_target hct)).1 (hD ed hed hmem)
      rwa [e.right_inv hct] at h1
    · rintro h₁ hh₁ q₁ hq₁ ⟨c, hc, hc'⟩
      exact (hrball c (hAr hc)).2.2 h₁ hh₁ q₁ (ball_subset_closedBall hq₁) hc'.symm
  set up : Set ℂ := ball 0 r ∩ {c | 0 < c.im} with hup
  set down : Set ℂ := ball 0 r ∩ {c | c.im < 0} with hdown
  have hconvu : Convex ℝ up :=
    (convex_ball 0 r).inter (convex_halfSpace_im_gt 0)
  have hconvd : Convex ℝ down := (convex_ball 0 r).inter (convex_halfSpace_im_lt 0)
  -- the partner comes to one half at least
  obtain ⟨q₂, hq₂, hq₂v, hq₂U⟩ : ∃ q ∈ ball (0 : ℂ) 1, dist q w₂ < ε ∧
      discMap T f₂ q ∈ e.symm '' up ∪ e.symm '' down := by
    have hcl : w₂ ∈ closure (ball (0 : ℂ) 1) := by rwa [closure_ball _ one_ne_zero]
    have : (𝓝[ball (0 : ℂ) 1] w₂).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have ht : Tendsto (discMap T f₂) (𝓝[ball (0 : ℂ) 1] w₂) (𝓝 x) := by
      rw [← hw₂x]
      exact ((continuousOn_discMap hP f₂) w₂ hw₂b).mono_left
        (nhdsWithin_mono _ ball_subset_closedBall)
    have hev : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ ball 0 r :=
      (eventually_mem_set.2 (e.open_source.mem_nhds hxe)).and
        ((e.continuousAt hxe).tendsto.eventually (by rw [hx0]; exact ball_mem_nhds 0 hr))
    obtain ⟨q, ⟨hyS, hyr⟩, hqd, hqb⟩ := ((ht.eventually hev).and
      ((eventually_mem_set.2 (nhdsWithin_le_nhds (ball_mem_nhds w₂ hε))).and
        self_mem_nhdsWithin)).exists
    refine ⟨q, hqb, mem_ball.1 hqd, ?_⟩
    have hyP : discMap T f₂ q ∉ P := by
      rw [← e.left_inv hyS]
      exact (hrball _ hyr).2.1
    rcases lt_trichotomy (e (discMap T f₂ q)).im 0 with h | h | h
    · exact Or.inr ⟨_, ⟨hyr, h⟩, e.left_inv hyS⟩
    · obtain ⟨ed, hed⟩ := hDe' _ ((hDe _ hyS).2 h) hyP
      exact absurd ⟨q, hqb, rfl⟩ (notMem_image_ball_of_mem_edgeSet hP hed f₂)
    · exact Or.inl ⟨_, ⟨hyr, h⟩, e.left_inv hyS⟩
  -- the path changes the half
  obtain ⟨δ, hδ, hδsub⟩ : ∃ δ > 0, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      t ∈ Icc a b ∧ g t ∈ e.source ∧ e (g t) ∈ ball 0 r := by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ ball 0 r :=
      (eventually_mem_set.2 (e.open_source.mem_nhds hxe)).and
        ((e.continuousAt hxe).tendsto.eventually (by rw [hx0]; exact ball_mem_nhds 0 hr))
    have hga : ContinuousAt g t₀ := hgc.continuousAt (Icc_mem_nhds ha hb)
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1
      ((eventually_mem_set.2 (Icc_mem_nhds ha hb)).and (hga.tendsto.eventually h1))
    refine ⟨δ / 2, half_pos hδ, fun t ht => h ?_⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  set φ : ℝ → ℝ := fun t => (e (g t)).im with hφ
  have hφc : ContinuousOn φ (Icc (t₀ - δ) (t₀ + δ)) :=
    Complex.continuous_im.comp_continuousOn (e.continuousOn.comp
      (hgc.mono fun t ht => (hδsub t ht).1) fun t ht => (hδsub t ht).2.1)
  have hφi : InjOn φ (Icc (t₀ - δ) (t₀ + δ)) := by
    intro t ht t' ht' h
    refine hgi (hδsub t ht).1 (hδsub t' ht').1 (e.injOn (hδsub t ht).2.1 (hδsub t' ht').2.1
      (Complex.ext ?_ h))
    have h1 : (e (g t)).re = 0 := (hLe _ (hδsub t ht).2.1).1 (hgL (hδsub t ht).1)
    have h2 : (e (g t')).re = 0 := (hLe _ (hδsub t' ht').2.1).1 (hgL (hδsub t' ht').1)
    rw [h1, h2]
  have hφ0 : φ t₀ = 0 := by simp [hφ, show e (g t₀) = 0 from hx0]
  obtain ⟨t₁, ht₁, hd₁⟩ : ∃ t, t ∈ Ioo (max a (t₀ - δ)) t₀ ∧ dist (z t) w < ε :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsLT (max_lt ha (by linarith)))).and
      (hlim.eventually (eventually_mem_set.2 (ball_mem_nhds w hε)))).exists
  obtain ⟨t₂, ht₂, hd₂⟩ : ∃ t, t ∈ Ioo t₀ (min b (t₀ + δ)) ∧ dist (z' t) w < ε :=
    ((eventually_mem_set.2 (Ioo_mem_nhdsGT (lt_min hb (by linarith)))).and
      (hlim'.eventually (eventually_mem_set.2 (ball_mem_nhds w hε)))).exists
  have h₁ : t₁ ∈ Ioo a t₀ ∧ t₁ ∈ Icc (t₀ - δ) (t₀ + δ) :=
    ⟨⟨(le_max_left _ _).trans_lt ht₁.1, ht₁.2⟩,
      ((le_max_right _ _).trans_lt ht₁.1).le, by linarith [ht₁.2]⟩
  have h₂ : t₂ ∈ Ioo t₀ b ∧ t₂ ∈ Icc (t₀ - δ) (t₀ + δ) :=
    ⟨⟨ht₂.1, ht₂.2.trans_le (min_le_left _ _)⟩, by linarith [ht₂.1],
      (ht₂.2.trans_le (min_le_right _ _)).le⟩
  have hmem₁ : ∀ A, e (g t₁) ∈ A → discMap T f (z t₁) ∈ e.symm '' A := fun A hA => by
    rw [hzg t₁ h₁.1]
    exact ⟨_, hA, e.left_inv (hδsub t₁ h₁.2).2.1⟩
  have hmem₂ : ∀ A, e (g t₂) ∈ A → discMap T f (z' t₂) ∈ e.symm '' A := fun A hA => by
    rw [hzg' t₂ h₂.1]
    exact ⟨_, hA, e.left_inv (hδsub t₂ h₂.2).2.1⟩
  have hb₁ := (hδsub t₁ h₁.2).2.2
  have hb₂ := (hδsub t₂ h₂.2).2.2
  have hwW : w ∈ W := Or.inl ⟨hwb, hwx⟩
  have hw₂W : w₂ ∈ W := Or.inr ⟨hw₂b, hw₂x⟩
  have hdiff : (f, w) ≠ (f₂, w₂) := fun h => by
    obtain ⟨rfl, e'⟩ := Prod.mk.inj h
    exact hne (Prod.ext rfl (sideArc_eq_sideArc hs.1 hs.2 e').1.symm)
  have hu0 : ∀ c ∈ up, c.im ≠ 0 := fun c hc => hc.2.ne'
  have hd0 : ∀ c ∈ down, c.im ≠ 0 := fun c hc => hc.2.ne
  have keyu : ∀ q ∈ ball (0 : ℂ) 1, dist q w < ε → discMap T f q ∈ e.symm '' up →
      discMap T f₂ q₂ ∉ e.symm '' up := fun q hq hd hU h =>
    hdiff (hone up hconvu inter_subset_left hu0 f f₂ (Or.inl rfl) w hwW w₂ hw₂W q hq q₂ hq₂ hd
      hq₂v hU h)
  have keyd : ∀ q ∈ ball (0 : ℂ) 1, dist q w < ε → discMap T f q ∈ e.symm '' down →
      discMap T f₂ q₂ ∉ e.symm '' down := fun q hq hd hU h =>
    hdiff (hone down hconvd inter_subset_left hd0 f f₂ (Or.inl rfl) w hwW w₂ hw₂W q hq q₂ hq₂ hd
      hq₂v hU h)
  have ht₀ : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  rcases hφc.strictMonoOn_of_injOn_Icc' (by linarith) hφi with hm | hm
  · have i₁ : (e (g t₁)).im < 0 := hφ0 ▸ hm h₁.2 ht₀ h₁.1.2
    have i₂ : 0 < (e (g t₂)).im := hφ0 ▸ hm ht₀ h₂.2 h₂.1.1
    exact hq₂U.elim (keyu _ (hz' h₂.1) hd₂ (hmem₂ up ⟨hb₂, i₂⟩))
      (keyd _ (hz h₁.1) hd₁ (hmem₁ down ⟨hb₁, i₁⟩))
  · have i₁ : 0 < (e (g t₁)).im := hφ0 ▸ hm h₁.2 ht₀ h₁.1.2
    have i₂ : (e (g t₂)).im < 0 := hφ0 ▸ hm ht₀ h₂.2 h₂.1.1
    exact hq₂U.elim (keyu _ (hz h₁.1) hd₁ (hmem₁ up ⟨hb₁, i₁⟩))
      (keyd _ (hz' h₂.1) hd₂ (hmem₂ down ⟨hb₂, i₂⟩))

omit [ChartedSpace (EuclideanHalfSpace 2) K] in
/-- A finite set of times between `0` and `1` in increasing order, with `0` before and `1`
behind. -/
theorem exists_strictMonoOn_times {A : Set ℝ} (hA : A.Finite) (hA' : A ⊆ Ioo (0 : ℝ) 1) :
    ∃ (n : ℕ) (τ : ℕ → ℝ), τ 0 = 0 ∧ τ (n + 1) = 1 ∧ StrictMonoOn τ (Iic (n + 1)) ∧
      τ '' Icc 1 n = A := by
  obtain ⟨n, hn⟩ : ∃ n, hA.toFinset.card = n := ⟨_, rfl⟩
  set e := hA.toFinset.orderEmbOfFin hn with he
  have heA : ∀ i, e i ∈ A := fun i =>
    hA.mem_toFinset.1 (hA.toFinset.orderEmbOfFin_mem hn i)
  set τ : ℕ → ℝ := fun i =>
    if i = 0 then 0 else if h : i - 1 < n then e ⟨i - 1, h⟩ else 1 with hτ
  have hτe : ∀ i (h : i < n), τ (i + 1) = e ⟨i, h⟩ := fun i h => by
    simp [hτ, h]
  have hτ1 : τ (n + 1) = 1 := by simp [hτ]
  refine ⟨n, τ, by simp [hτ], hτ1, fun i hi j hj hij => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hjn : j ≤ n := Nat.le_of_succ_le_succ hj
    rcases eq_or_ne i 0 with rfl | hi0
    · rcases eq_or_lt_of_le hjn with rfl | hjn'
      · simp [hτ]
      · rw [hτe j hjn', show τ 0 = 0 by simp [hτ]]
        exact (hA' (heA _)).1
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
      have hin : i < n := by omega
      rw [hτe i hin]
      rcases eq_or_lt_of_le hjn with rfl | hjn'
      · rw [hτ1]
        exact (hA' (heA _)).2
      · rw [hτe j hjn']
        exact e.strictMono (Fin.mk_lt_mk.2 (by omega))
  · ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hi.1)
      rw [hτe i hi.2]
      exact heA _
    · intro hx
      obtain ⟨⟨i, hi⟩, rfl⟩ : x ∈ range e := by
        rw [he, Finset.range_orderEmbOfFin]
        exact hA.mem_toFinset.2 hx
      exact ⟨i + 1, ⟨by omega, by omega⟩, hτe i hi⟩

/-- **A curve crossing the edges transversally is the curve of an itinerary** or a loop in one
face, when it is simple and runs between marked points, off them and the boundary in between. -/
theorem exists_carrier_eq_or_isFaceLoop (hP : P.Finite) {D : Set K}
    (hD : ∀ e, ¬ T.IsBoundaryEdge e → Subtype.val '' T.edgeSet e ⊆ D)
    (hDe' : ∀ y ∈ D, y ∉ P → ∃ e, y ∈ Subtype.val '' T.edgeSet e)
    {g : ℝ → K} (hgc : Continuous g) (h0 : g 0 ∈ P) (h1 : g 1 ∈ P)
    (hgP : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∉ P)
    (hgB : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∉ (𝓡∂ 2).boundary K) (hgi : InjOn g (Ioo (0 : ℝ) 1))
    (hfin : (Ioo (0 : ℝ) 1 ∩ g ⁻¹' D).Finite)
    (hcross : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ D → ∃ e : OpenPartialHomeomorph K ℂ, g t ∈ e.source ∧
      e (g t) = 0 ∧ e '' (D ∩ e.source) = {z | z.im = 0} ∩ e.target ∧
      e '' (g '' Icc 0 1 ∩ e.source) = {z | z.re = 0} ∩ e.target) :
    (∃ Q : Itinerary T, Q.carrier = g '' Icc 0 1) ∨ IsFaceLoop T (g '' Icc 0 1) := by
  classical
  obtain ⟨n, τ, hτ0, hτ1, hmono, hτA⟩ := exists_strictMonoOn_times hfin inter_subset_left
  have hmem : ∀ i, 1 ≤ i → i ≤ n → τ i ∈ Ioo (0 : ℝ) 1 ∧ g (τ i) ∈ D := fun i hi hi' => by
    have : τ i ∈ Ioo (0 : ℝ) 1 ∩ g ⁻¹' D := hτA ▸ ⟨i, ⟨hi, hi'⟩, rfl⟩
    exact this
  have hlt : ∀ i, i ≤ n → τ i < τ (i + 1) := fun i hi =>
    hmono (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) (Nat.lt_succ_self i)
  have hle : ∀ i j, i ≤ j → j ≤ n + 1 → τ i ≤ τ j := fun i j hij hj =>
    hmono.monotoneOn (mem_Iic.2 (hij.trans hj)) (mem_Iic.2 hj) hij
  have hIcc : ∀ i, i ≤ n + 1 → τ i ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨hτ0 ▸ hle 0 i i.zero_le hi, hτ1 ▸ hle i (n + 1) hi le_rfl⟩
  have hsub : ∀ i, i ≤ n → Ioo (τ i) (τ (i + 1)) ⊆ Ioo (0 : ℝ) 1 := fun i hi t ht =>
    ⟨(hIcc i (by omega)).1.trans_lt ht.1, ht.2.trans_le (hIcc (i + 1) (by omega)).2⟩
  have hgap : ∀ i, i ≤ n → ∀ t ∈ Ioo (τ i) (τ (i + 1)), g t ∉ D := by
    intro i hi t ht hD'
    obtain ⟨j, ⟨-, hjn⟩, rfl⟩ : t ∈ τ '' Icc 1 n := hτA.symm ▸ ⟨hsub i hi ht, hD'⟩
    have h1 := (hmono.lt_iff_lt (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega))).1 ht.1
    have h2 := (hmono.lt_iff_lt (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega))).1 ht.2
    omega
  -- each piece runs in one open face
  have hpiece : ∀ i ≤ n, ∃ f, ∃ z : ℝ → ℂ, ContinuousOn z (Ioo (τ i) (τ (i + 1))) ∧
      MapsTo z (Ioo (τ i) (τ (i + 1))) (ball 0 1) ∧
      ∀ t ∈ Ioo (τ i) (τ (i + 1)), discMap T f (z t) = g t := by
    intro i hi
    obtain ⟨m, hm⟩ := nonempty_Ioo.2 (hlt i hi)
    have hfaces : ∀ y ∈ g '' Ioo (τ i) (τ (i + 1)), ∃ h, y ∈ discMap T h '' ball (0 : ℂ) 1 := by
      rintro _ ⟨t, ht, rfl⟩
      exact exists_mem_image_ball hP (hgP t (hsub i hi ht)) (hgB t (hsub i hi ht))
        fun e he h => hgap i hi t ht (hD e he h)
    obtain ⟨f, hf⟩ := hfaces _ (mem_image_of_mem g hm)
    have hUf := subset_image_ball_of_isPreconnected hP
      (isPreconnected_Ioo.image g hgc.continuousOn) hfaces (mem_image_of_mem g hm) hf
    exact ⟨f, exists_preimage_ball hP hgc.continuousOn
      fun t ht => hUf (mem_image_of_mem g ht)⟩
  obtain ⟨f₀, -⟩ := hpiece 0 n.zero_le
  have : Nonempty F := ⟨f₀⟩
  choose! face z hzc hzb hzg using hpiece
  -- their limits
  have hlim : ∀ i ≤ n, ∀ l : Filter ℝ, l.NeBot → Ioo (τ i) (τ (i + 1)) ∈ l →
      (∀ t ∈ l, ∃ t' ∈ l, t' ⊆ t ∧ IsPreconnected t') → ∀ a, l ≤ 𝓝 a →
      ∃ w ∈ closedBall (0 : ℂ) 1, discMap T (face i) w = g a ∧ Tendsto (z i) l (𝓝 w) := by
    intro i hi l hl hJ hconn a ha
    refine exists_tendsto_of_finite_fibre (isCompact_closedBall 0 1)
      (continuousOn_discMap hP (face i)) (finite_preimage_discMap hP (face i) (g a)) hconn hJ
      (hzc i hi) ((hzb i hi).mono_right ball_subset_closedBall) ?_
    exact ((hgc.tendsto a).mono_left ha).congr'
      (mem_of_superset hJ fun t ht => (hzg i hi t ht).symm)
  have hright : ∀ i ≤ n, ∃ w ∈ closedBall (0 : ℂ) 1, discMap T (face i) w = g (τ i) ∧
      Tendsto (z i) (𝓝[>] τ i) (𝓝 w) := fun i hi =>
    hlim i hi _ inferInstance (Ioo_mem_nhdsGT (hlt i hi)) (fun t ht => by
      obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 ht
      exact ⟨_, Ioo_mem_nhdsGT hu, hu', isPreconnected_Ioo⟩) _ nhdsWithin_le_nhds
  have hleft : ∀ i ≤ n, ∃ w ∈ closedBall (0 : ℂ) 1, discMap T (face i) w = g (τ (i + 1)) ∧
      Tendsto (z i) (𝓝[<] τ (i + 1)) (𝓝 w) := fun i hi =>
    hlim i hi _ inferInstance (Ioo_mem_nhdsLT (hlt i hi)) (fun t ht => by
      obtain ⟨u, hu, hu'⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 ht
      exact ⟨_, Ioo_mem_nhdsLT hu, hu', isPreconnected_Ioo⟩) _ nhdsWithin_le_nhds
  choose! start hsb hsg hst using hright
  choose! finish hfb hfg hft using hleft
  -- where the limits lie
  have hpos : ∀ i, i ≤ n + 1 → ∀ f, ∀ w ∈ closedBall (0 : ℂ) 1, discMap T f w = g (τ i) →
      ((i = 0 ∨ i = n + 1) → w ∈ range corner) ∧
        (1 ≤ i → i ≤ n → ∃ (k : Fin 3) (s : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ w = sideArc k s) := by
    intro i hi f w hw hwg
    refine ⟨fun h => (discMap_mem_iff (T := T) (f := f) hP hw).1 ?_, fun h1i hin => ?_⟩
    · rcases h with rfl | rfl
      · rwa [hwg, hτ0]
      · rwa [hwg, hτ1]
    obtain ⟨ht, htD⟩ := hmem i h1i hin
    have hwc : w ∉ range corner := fun hc =>
      hgP _ ht (hwg ▸ (discMap_mem_iff hP hw).2 hc)
    obtain ⟨e, he⟩ := hDe' _ htD (hgP _ ht)
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.1 hw) with hn | hn
    · obtain ⟨k, s, hs, rfl⟩ := exists_eq_sideArc (mem_sphere_zero_iff_norm.2 hn)
      exact ⟨k, s, ⟨lt_of_le_of_ne hs.1 fun e => hwc ⟨k, by rw [← e, sideArc_zero]⟩,
        lt_of_le_of_ne hs.2 fun e => hwc ⟨k + 1, by rw [e, sideArc_one]⟩⟩, rfl⟩
    · exact absurd ⟨w, mem_ball_zero_iff.2 hn, hwg⟩
        (notMem_image_ball_of_mem_edgeSet hP he f)
  have hnorm : ∀ i, i ≤ n + 1 → ∀ f, ∀ w ∈ closedBall (0 : ℂ) 1, discMap T f w = g (τ i) →
      w ∉ ball (0 : ℂ) 1 := by
    intro i hi f w hw hwg hwb
    obtain ⟨hc, hs⟩ := hpos i hi f w hw hwg
    by_cases h : i = 0 ∨ i = n + 1
    · obtain ⟨k, rfl⟩ := hc h
      exact (mem_ball_zero_iff.1 hwb).ne (norm_corner k)
    · push Not at h
      obtain ⟨k, s, hks, rfl⟩ := hs (by omega) (by omega)
      exact (mem_ball_zero_iff.1 hwb).ne
        (mem_sphere_zero_iff_norm.1 (sideArc_mem_sphere k (Ioo_subset_Icc_self hks)))
  -- the pieces up to their ends
  set α : ℕ → ℝ → ℂ := fun i => extendFrom (Ioo (τ i) (τ (i + 1))) (z i)
  have hαc : ∀ i ≤ n, ContinuousOn (α i) (Icc (τ i) (τ (i + 1))) := fun i hi =>
    continuousOn_Icc_extendFrom_Ioo (hzc i hi) (hst i hi) (hft i hi)
  have hα0 : ∀ i ≤ n, α i (τ i) = start i := fun i hi =>
    eq_lim_at_left_extendFrom_Ioo (hlt i hi) (hst i hi)
  have hα1 : ∀ i ≤ n, α i (τ (i + 1)) = finish i := fun i hi =>
    eq_lim_at_right_extendFrom_Ioo (hlt i hi) (hft i hi)
  have hαz : ∀ i ≤ n, ∀ t ∈ Ioo (τ i) (τ (i + 1)), α i t = z i t := fun i hi t ht =>
    extendFrom_eq (subset_closure ht) ((hzc i hi) t ht)
  have hαg : ∀ i ≤ n, ∀ t ∈ Icc (τ i) (τ (i + 1)), discMap T (face i) (α i t) = g t := by
    intro i hi t ht
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · rw [hα0 i hi, hsg i hi]
    · rw [hα1 i hi, hfg i hi]
    · rw [hαz i hi t ht', hzg i hi t ht']
  have hαball : ∀ i ≤ n, ∀ t ∈ Icc (τ i) (τ (i + 1)), α i t ∈ ball (0 : ℂ) 1 →
      t ∈ Ioo (τ i) (τ (i + 1)) := by
    intro i hi t ht hb
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact absurd hb (hα0 i hi ▸ hnorm i (by omega) _ _ (hsb i hi) (hsg i hi))
    · exact absurd hb (hα1 i hi ▸ hnorm (i + 1) (by omega) _ _ (hfb i hi) (hfg i hi))
    · exact ht'
  have hαdisc : ∀ i ≤ n, α i '' Icc (τ i) (τ (i + 1)) ⊆
      ball (0 : ℂ) 1 ∪ {start i, finish i} := by
    rintro i hi _ ⟨t, ht, rfl⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
    · exact Or.inr (Or.inl (hα0 i hi))
    · exact Or.inr (Or.inr (hα1 i hi))
    · exact Or.inl ((hαz i hi t ht').symm ▸ hzb i hi ht')
  have hcarrier : ⋃ i ≤ n, discMap T (face i) '' (α i '' Icc (τ i) (τ (i + 1))) =
      g '' Icc 0 1 := by
    refine subset_antisymm (iUnion₂_subset fun i hi => ?_) ?_
    · rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨t, ⟨(hIcc i (by omega)).1.trans ht.1, ht.2.trans (hIcc (i + 1) (by omega)).2⟩,
        (hαg i hi t ht).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      set i := Nat.findGreatest (fun i => τ i ≤ t) n
      have hi : i ≤ n := Nat.findGreatest_le n
      have h1 : τ i ≤ t :=
        Nat.findGreatest_spec (P := fun i => τ i ≤ t) n.zero_le (hτ0.symm ▸ ht.1)
      have h2 : t ≤ τ (i + 1) := by
        rcases eq_or_lt_of_le hi with e | e
        · rw [e, hτ1]
          exact ht.2
        · exact (not_le.1 (Nat.findGreatest_is_greatest
            (P := fun j => τ j ≤ t) (Nat.lt_succ_self i) e)).le
      exact mem_iUnion₂.2 ⟨i, hi, _, mem_image_of_mem (α i) ⟨h1, h2⟩, hαg i hi t ⟨h1, h2⟩⟩
  -- interior times are told apart
  have heq : ∀ i ≤ n, ∀ s ∈ Icc (τ i) (τ (i + 1)), ∀ t ∈ Icc (τ i) (τ (i + 1)),
      α i s = α i t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    intro i hi s hs t ht h
    have hg : g s = g t := by rw [← hαg i hi s hs, h, hαg i hi t ht]
    have hs' : s ∈ Icc (0 : ℝ) 1 :=
      ⟨(hIcc i (by omega)).1.trans hs.1, hs.2.trans (hIcc (i + 1) (by omega)).2⟩
    have ht' : t ∈ Icc (0 : ℝ) 1 :=
      ⟨(hIcc i (by omega)).1.trans ht.1, ht.2.trans (hIcc (i + 1) (by omega)).2⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs' with rfl | rfl | hs' <;>
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht' with rfl | rfl | ht'
    all_goals first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      | exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      | exact Or.inl (hgi hs' ht' hg)
      | exact absurd (by rwa [hg] at h0) (hgP _ ‹_›)
      | exact absurd (by rwa [← hg] at h0) (hgP _ ‹_›)
      | exact absurd (by rwa [hg] at h1) (hgP _ ‹_›)
      | exact absurd (by rwa [← hg] at h1) (hgP _ ‹_›)
  by_cases hloop : n = 0 ∧ start 0 = finish 0
  · -- a loop in one face
    obtain ⟨rfl, hsf⟩ := hloop
    obtain ⟨k, hk⟩ := (hpos 0 (by omega) _ _ (hsb 0 le_rfl) (hsg 0 le_rfl)).1 (Or.inl rfl)
    have hτ01 : Icc (τ 0) (τ (0 + 1)) = Icc (0 : ℝ) 1 := by rw [hτ0, hτ1]
    refine Or.inr ⟨face 0, α 0 '' Icc 0 1, k, ?_, ?_, ?_, ?_⟩
    · rw [show α 0 '' Icc (0 : ℝ) 1 = range fun t : I => α 0 t by
        rw [← Subtype.range_coe (s := Icc (0 : ℝ) 1), ← range_comp]; rfl]
      refine isJordanCurve_range_of_loop (((hτ01 ▸ hαc 0 le_rfl)).domRestrict) ?_ fun s t h => ?_
      · show α 0 ((0 : I) : ℝ) = α 0 ((1 : I) : ℝ)
        rw [Icc.coe_zero, Icc.coe_one, ← hτ0, hα0 0 le_rfl, hsf, ← hτ1]
        exact (hα1 0 le_rfl).symm
      · have h' := heq 0 le_rfl s (hτ01.symm ▸ s.2) t (hτ01.symm ▸ t.2) h
        rcases h' with h' | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (Subtype.ext h')
        · exact Or.inr (Or.inl ⟨Subtype.ext ha, Subtype.ext hb⟩)
        · exact Or.inr (Or.inr ⟨Subtype.ext ha, Subtype.ext hb⟩)
    · rw [← hτ01]
      refine (hαdisc 0 le_rfl).trans (union_subset_union_right _ ?_)
      rw [← hsf, ← hk, insert_eq_of_mem (mem_singleton _)]
    · exact ⟨0, left_mem_Icc.2 zero_le_one, by rw [hk, ← hα0 0 le_rfl, hτ0]⟩
    · rw [← hcarrier, ← hτ01]
      exact subset_antisymm (iUnion₂_subset fun i hi => by rw [Nat.le_zero.1 hi])
        (subset_iUnion₂_of_subset 0 le_rfl subset_rfl)
  · refine Or.inl ⟨{
      n := n
      face := face
      start := start
      finish := finish
      arc := fun i => α i '' Icc (τ i) (τ (i + 1))
      isArc := fun i hi => ?_
      subset_disc := hαdisc
      start_mem := (hpos 0 (by omega) _ _ (hsb 0 n.zero_le) (hsg 0 n.zero_le)).1 (Or.inl rfl)
      finish_mem := (hpos (n + 1) le_rfl _ _ (hfb n le_rfl) (hfg n le_rfl)).1 (Or.inr rfl)
      exists_link := fun i hi => ?_
      inter_subset := fun i hi j hj hij hf => ?_
      crossing_injective := fun i hi j hj h => ?_ }, hcarrier⟩
    · -- an arc
      rw [← hα0 i hi, ← hα1 i hi]
      refine Jordan.IsArc.of_Icc (hlt i hi) (hαc i hi) fun s hs t ht h => ?_
      have key : ∀ s t, s ∈ Icc (τ i) (τ (i + 1)) → t ∈ Icc (τ i) (τ (i + 1)) →
          α i s = α i t → s = 0 → t = 1 → False := by
        rintro s t hs ht h rfl rfl
        have hi0 : i = 0 := by
          by_contra hne
          linarith [(hmem i (by omega) hi).1.1, hs.1]
        subst hi0
        have hn : n = 0 := by
          by_contra hne
          linarith [(hmem 1 le_rfl (by omega)).1.2, ht.2]
        subst hn
        refine hloop ⟨rfl, ?_⟩
        rw [← hα0 0 le_rfl, ← hα1 0 le_rfl, hτ0, hτ1]
        exact h
      rcases heq i hi s hs t ht h with e | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact e
      · exact (key s t hs ht h ha hb).elim
      · exact (key t s ht hs h.symm hb ha).elim
    · -- a crossing changes the side
      obtain ⟨ht, htD⟩ := hmem (i + 1) (by omega) (by omega)
      obtain ⟨k, s, hs, hk⟩ :=
        (hpos (i + 1) (by omega) _ _ (hfb i (by omega)) (hfg i (by omega))).2 (by omega) (by omega)
      obtain ⟨l, s', hs', hl⟩ :=
        (hpos (i + 1) (by omega) _ _ (hsb (i + 1) (by omega)) (hsg (i + 1) (by omega))).2
          (by omega) (by omega)
      have hglue : discMap T (face i) (sideArc k s) =
          discMap T (face (i + 1)) (sideArc l s') := by
        rw [← hk, ← hl, hfg i (by omega), hsg (i + 1) (by omega)]
      rcases (discMap_sideArc_eq_iff hs.1 hs.2 hs'.1 hs'.2).1 hglue with
        ⟨hpair, rfl⟩ | ⟨hne, hside, rfl⟩
      · exfalso
        obtain ⟨hf, rfl⟩ := Prod.mk.inj hpair
        obtain ⟨e, he, he0, heD, heL⟩ := hcross _ ht htD
        obtain ⟨a, ha⟩ := nonempty_Ioo.2 (hlt i (by omega))
        obtain ⟨b, hb⟩ := nonempty_Ioo.2 (hlt (i + 1) (by omega))
        have hab : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun t ht' =>
          ⟨(hsub i (by omega) ha).1.trans_le ht'.1,
            ht'.2.trans_lt (hsub (i + 1) (by omega) hb).2⟩
        refine not_both_of_transversal_crossing (T := T) (z := z i) (z' := z (i + 1)) hP hD hDe'
          ha.2 hb.1 hgc.continuousOn (hgi.mono hab)
          (fun t ht' => mem_image_of_mem g (Ioo_subset_Icc_self (hab ht'))) e he he0 heD heL
          hs (by rw [← hk, hfg i (by omega)])
          (fun t ht' => hzb i (by omega) ⟨ha.1.trans ht'.1, ht'.2⟩)
          (fun t ht' => hzb (i + 1) (by omega) ⟨ht'.1, ht'.2.trans hb.2⟩)
          (fun t ht' => hzg i (by omega) t ⟨ha.1.trans ht'.1, ht'.2⟩)
          (hk ▸ hft i (by omega)) (hl ▸ hst (i + 1) (by omega)) fun t ht' => ?_
        rw [hf]
        exact hzg (i + 1) (by omega) t ⟨ht'.1, ht'.2.trans hb.2⟩
      · exact ⟨k, l, s, hs.1, hs.2, hne, hside, hk, hl⟩
    · -- pieces in one face
      rintro x ⟨⟨s, hs, rfl⟩, t, ht, hts⟩
      by_contra hsph
      have hcb : α i s ∈ closedBall (0 : ℂ) 1 := by
        rcases hαdisc i hi (mem_image_of_mem _ hs) with h | h | h
        · exact ball_subset_closedBall h
        · exact h ▸ hsb i hi
        · exact (mem_singleton_iff.1 h) ▸ hfb i hi
      have hb : α i s ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2
        (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hcb) fun e =>
          hsph (mem_sphere_zero_iff_norm.2 e))
      have hs' := hαball i hi s hs hb
      have ht' := hαball j hj t ht (hts.symm ▸ hb)
      have hst' : s = t := hgi (hsub i hi hs') (hsub j hj ht')
        (by rw [← hαg i hi s hs, ← hαg j hj t ht, hts, hf])
      subst hst'
      rcases lt_or_gt_of_ne hij with h | h
      · linarith [hs'.2, ht'.1, hle (i + 1) j h (by omega)]
      · linarith [ht'.2, hs'.1, hle (j + 1) i h (by omega)]
    · have := hgi (hmem (i + 1) (by omega) (by omega)).1 (hmem (j + 1) (by omega) (by omega)).1
        (by rw [← hfg i (le_of_lt hi), ← hfg j (le_of_lt hj)]; exact h)
      exact Nat.succ_injective ((hmono.injOn (mem_Iic.2 (by omega)) (mem_Iic.2 (by omega)) this))

/-- **A simple curve is isotopic to the curve of an itinerary or to a loop in one face.**  The
curve runs between marked points and avoids them and the boundary in between; the isotopy fixes
the marked points. -/
theorem exists_itinerary_or_isFaceLoop [Finite ι] (hP : P.Finite) {γ : I → K}
    (hγ : Continuous γ) (h0 : γ 0 ∈ P) (h1 : γ 1 ∈ P)
    (hinj : ∀ s t, γ s = γ t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0))
    (hint : ∀ t, t ≠ 0 → t ≠ 1 → γ t ∉ P ∧ γ t ∉ (𝓡∂ 2).boundary K) :
    (∃ Q : Itinerary T, AmbientIsotopic P (range γ) Q.carrier) ∨
      ∃ C, IsFaceLoop T C ∧ AmbientIsotopic P (range γ) C := by
  classical
  -- the closed interior edges
  have hedge : ∀ e : {e : ι // ¬ T.IsBoundaryEdge e}, ∃ c : I → K, Continuous c ∧
      range c = closure (Subtype.val '' T.edgeSet e.1) ∧ c 0 ∈ P ∧ c 1 ∈ P ∧
      (∀ s t, c s = c t → s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) ∧
      ∀ t, t ≠ 0 → t ≠ 1 → c t ∈ Subtype.val '' T.edgeSet e.1 := by
    rintro ⟨e, he⟩
    obtain ⟨f, k, rfl⟩ := T.side_surjective e
    obtain ⟨c, hc, hr, hc0, hc1, hci, hcu⟩ := T.exists_path_closure_edgeArc hP f k
    refine ⟨c, hc, hr, hc0, hc1, hci, fun t n0 n1 => ?_⟩
    rw [hcu t n0 n1, ← FareySet.range_edgeArc]
    exact mem_image_of_mem _ (mem_range_self _)
  choose c hc hcr hc0 hc1 hci hcu using hedge
  have hcP : ∀ e t, t ≠ 0 → t ≠ 1 → c e t ∉ P ∧ c e t ∉ (𝓡∂ 2).boundary K := by
    intro e t n0 n1
    obtain ⟨x, hx, hxt⟩ := hcu e t n0 n1
    rw [← hxt]
    exact ⟨x.2, T.notMem_boundary_of_mem_edgeSet hP e.2 hx⟩
  have hcend : ∀ e y, y ∈ range (c e) → y ∉ P → y ∈ Subtype.val '' T.edgeSet e.1 := by
    rintro e _ ⟨t, rfl⟩ hy
    exact hcu e t (fun h => hy (h ▸ hc0 e)) fun h => hy (h ▸ hc1 e)
  have hK : IsCurveDiagram P (⋃ e, range (c e)) := by
    refine isCurveDiagram_iUnion_range hc hc0 hc1 hci hcP fun e e' hne y hy => ?_
    by_contra hyP
    obtain ⟨x, hx, rfl⟩ := hcend e y hy.1 hyP
    obtain ⟨x', hx', hxx'⟩ := hcend e' _ hy.2 hyP
    rw [Subtype.val_inj] at hxx'
    exact disjoint_left.1 (T.edgeSet_disjoint (fun h => hne (Subtype.ext h))) hx (hxx' ▸ hx')
  set D := ⋃ e, range (c e) with hDdef
  -- general position
  obtain ⟨L', ⟨h, hhc, hh0, hhP, rfl⟩, htrans, -⟩ :=
    exists_ambientIsotopic_inGeneralPosition hP hK (isCurveDiagram_range hγ h0 h1 hinj hint)
  set g : ℝ → K := fun t => h 1 (γ (projIcc 0 1 zero_le_one t)) with hg
  have hgc : Continuous g := (h 1).continuous.comp (hγ.comp continuous_projIcc)
  have hgI : ∀ t : I, g t = h 1 (γ t) := fun t => by simp only [hg, projIcc_val]
  have hgim : g '' Icc 0 1 = h 1 '' range γ := by
    ext y
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, mem_range_self _, rfl⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨t, t.2, hgI t⟩
  have hP' : ∀ x, h 1 x ∈ P → x ∈ P := fun x hx => (h 1).injective (hhP 1 _ hx) ▸ hx
  have hB' : ∀ x, h 1 x ∈ (𝓡∂ 2).boundary K → x ∈ (𝓡∂ 2).boundary K := fun x hx => by
    rw [← TopManifold.boundary_eq_modelBoundary] at hx ⊢
    rw [← TopManifold.preimage_boundary (h 1)]
    exact hx
  have hne : ∀ t ∈ Ioo (0 : ℝ) 1,
      projIcc 0 1 zero_le_one t ≠ 0 ∧ projIcc 0 1 zero_le_one t ≠ 1 := fun t ht => by
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self ht)]
    exact ⟨fun e => ht.1.ne' (congrArg Subtype.val e), fun e => ht.2.ne (congrArg Subtype.val e)⟩
  have hgP : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∉ P := fun t ht hp =>
    (hint _ (hne t ht).1 (hne t ht).2).1 (hP' _ hp)
  have hgi : InjOn g (Ioo (0 : ℝ) 1) := by
    intro s hs t ht hst
    rcases hinj _ _ ((h 1).injective hst) with e | ⟨e, -⟩ | ⟨e, -⟩
    · have := congrArg Subtype.val e
      rwa [projIcc_of_mem _ (Ioo_subset_Icc_self hs),
        projIcc_of_mem _ (Ioo_subset_Icc_self ht)] at this
    · exact absurd e (hne s hs).1
    · exact absurd e (hne s hs).2
  have hfin : (D ∩ h 1 '' range γ).Finite := by
    refine (hK.isCompact.inter ((isCompact_range hγ).image (h 1).continuous)).finite ?_
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro p hp
    obtain ⟨U, hU, hUp⟩ : ∃ U ∈ 𝓝 p, D ∩ h 1 '' range γ ∩ U = {p} := by
      by_cases hpP : p ∈ P
      · exact htrans.2 p hp hpP
      obtain ⟨e, hpe, hp0, heD, heL⟩ := htrans.1 p hp hpP
      refine ⟨e.source, e.open_source.mem_nhds hpe, ?_⟩
      rw [image_inter_source_eq_iff] at heD heL
      refine subset_antisymm (fun y hy => e.injOn hy.2 hpe ?_)
        (singleton_subset_iff.2 ⟨hp, hpe⟩)
      rw [hp0]
      exact Complex.ext ((heL y hy.2).1 hy.1.2) ((heD y hy.2).1 hy.1.1)
    obtain ⟨O, hOU, hO, hpO⟩ := _root_.mem_nhds_iff.1 hU
    refine ⟨O, hO, subset_antisymm (fun y hy => ?_) (singleton_subset_iff.2 ⟨hpO, hp⟩)⟩
    exact hUp ▸ ⟨hy.2, hOU hy.1⟩
  have hcases := exists_carrier_eq_or_isFaceLoop (T := T) (D := D) hP
    (fun e he => subset_closure.trans ((hcr ⟨e, he⟩).symm.subset.trans
      (subset_iUnion (fun e => range (c e)) ⟨e, he⟩)))
    (fun y hy hyP => by
      obtain ⟨e, he⟩ := mem_iUnion.1 hy
      exact ⟨e.1, hcend e y he hyP⟩)
    hgc (by rw [show g 0 = h 1 (γ 0) from hgI 0, hhP 1 _ h0]; exact h0)
    (by rw [show g 1 = h 1 (γ 1) from hgI 1, hhP 1 _ h1]; exact h1) hgP
    (fun t ht hb => (hint _ (hne t ht).1 (hne t ht).2).2 (hB' _ hb)) hgi
    ((Finite.of_finite_image (f := g) (hfin.subset fun y => by
      rintro ⟨t, ⟨ht, htD⟩, rfl⟩
      exact ⟨htD, _, mem_range_self _, rfl⟩)) (hgi.mono inter_subset_left))
    (fun t ht htD => by
      obtain ⟨e, he, he0, heD, heL⟩ :=
        htrans.1 (g t) ⟨htD, _, mem_range_self _, rfl⟩ (hgP t ht)
      exact ⟨e, he, he0, heD, hgim.symm ▸ heL⟩)
  rw [hgim] at hcases
  have hiso : AmbientIsotopic P (range γ) (h 1 '' range γ) := ⟨h, hhc, hh0, hhP, rfl⟩
  rcases hcases with ⟨Q, hQ⟩ | hloop
  · exact Or.inl ⟨Q, hQ.symm ▸ hiso⟩
  · exact Or.inr ⟨_, hloop, hiso⟩

end MarkedSurface
