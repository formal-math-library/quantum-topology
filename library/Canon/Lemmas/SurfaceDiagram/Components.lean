/-
Connected components of a compact subset of a surface that is locally an arc, a crossing or the
end of an arc.
-/
import Canon.Skein.SurfaceDiagram
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Components of a link diagram on a surface

The curves of a link diagram on a surface form a compact subset `K` which near each of its points
is, in local coordinates, a line, two crossing lines, or a ray that ends on the boundary.  This
file proves the point-set facts about the connected components of such a set: `K` is locally
connected, its components are relatively open and closed, there are finitely many of them, a
union of components can be removed without changing the rest, and a homeomorphism of the surface
carries components to components.

## Main results

* `Skein.SurfaceDiagram.exists_isOpen_isConnected_inter`: local connectedness of `K`.
* `Skein.SurfaceDiagram.exists_isOpen_connectedComponentIn_eq`: components are relatively open.
* `Skein.SurfaceDiagram.isClosed_connectedComponentIn`: components are closed in the surface.
* `Skein.SurfaceDiagram.finite_components`: there are finitely many components.
* `Skein.SurfaceDiagram.isCompact_diff_sUnion`, `Skein.SurfaceDiagram.exists_isOpen_diff_sUnion`,
  `Skein.SurfaceDiagram.connectedComponentIn_diff_sUnion`: removing a set of components.
* `Skein.SurfaceDiagram.connectedComponentIn_image_homeomorph`: a homeomorphism maps components
  to components.
* `Skein.SurfaceDiagram.connectedComponentIn_union_left`: the components of a union of two
  disjoint closed sets, the first of them connected.
-/

open scoped Manifold Topology
open Set

open scoped ContDiff

namespace Skein

namespace SurfaceDiagram

section Topology

variable {X : Type*} [TopologicalSpace X] {K : Set X}

/-- If every point of `K` has an open neighbourhood that meets `K` in a preconnected set, then
every connected component of `K` is relatively open in `K`. -/
theorem exists_isOpen_connectedComponentIn_eq_of_isPreconnected
    (h : ∀ p ∈ K, ∃ V, IsOpen V ∧ p ∈ V ∧ IsPreconnected (K ∩ V)) (p : X) :
    ∃ W, IsOpen W ∧ connectedComponentIn K p = K ∩ W := by
  choose! V hVo hpV hVc using h
  refine ⟨⋃ q ∈ connectedComponentIn K p, V q,
    isOpen_biUnion fun q hq => hVo q (connectedComponentIn_subset K p hq), ?_⟩
  apply Subset.antisymm
  · intro q hq
    have hqK := connectedComponentIn_subset K p hq
    exact ⟨hqK, mem_biUnion hq (hpV q hqK)⟩
  · rintro x ⟨hxK, hxW⟩
    obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.1 hxW
    have hqK := connectedComponentIn_subset K p hq
    rw [connectedComponentIn_eq hq]
    exact (hVc q hqK).subset_connectedComponentIn ⟨hqK, hpV q hqK⟩ inter_subset_left ⟨hxK, hxq⟩

/-- The connected components of a closed set are closed. -/
theorem isClosed_connectedComponentIn_of_isClosed (hK : IsClosed K) (p : X) :
    IsClosed (connectedComponentIn K p) := by
  by_cases hp : p ∈ K
  · rw [connectedComponentIn_eq_image hp]
    exact hK.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hp]
    exact isClosed_empty

/-- Every connected component of a compact subset of a Hausdorff space, such as the set of curves
of a link diagram on a surface, is closed in the whole space. -/
theorem isClosed_connectedComponentIn [T2Space X] (hK : IsCompact K) (p : X) :
    IsClosed (connectedComponentIn K p) :=
  isClosed_connectedComponentIn_of_isClosed hK.isClosed p

/-- A compact set each of whose points has an open neighbourhood meeting it in a preconnected
set has finitely many connected components. -/
theorem finite_components_of_isPreconnected (hK : IsCompact K)
    (h : ∀ p ∈ K, ∃ V, IsOpen V ∧ p ∈ V ∧ IsPreconnected (K ∩ V)) :
    {C | ∃ p ∈ K, C = connectedComponentIn K p}.Finite := by
  have hW := exists_isOpen_connectedComponentIn_eq_of_isPreconnected h
  choose W hWo hW using hW
  obtain ⟨t, htK, htfin, hcover⟩ := hK.elim_finite_subcover_image (b := K) (c := W)
    (fun p _ => hWo p) (fun p hp => mem_biUnion hp
      (by have := mem_connectedComponentIn hp; rw [hW p] at this; exact this.2))
  refine (htfin.image (connectedComponentIn K)).subset ?_
  rintro C ⟨p, hp, rfl⟩
  obtain ⟨q, hqt, hpq⟩ := mem_iUnion₂.1 (hcover hp)
  have hpq' : p ∈ connectedComponentIn K q := by rw [hW q]; exact ⟨hp, hpq⟩
  exact ⟨q, hqt, connectedComponentIn_eq hpq'⟩

/-- If every point of `K` has an open neighbourhood that meets `K` in a preconnected set, then
a union of connected components of `K` is relatively open in `K`. -/
theorem exists_isOpen_sUnion_eq_of_isPreconnected
    (h : ∀ p ∈ K, ∃ V, IsOpen V ∧ p ∈ V ∧ IsPreconnected (K ∩ V)) {S : Set (Set X)}
    (hS : ∀ C ∈ S, ∃ p ∈ K, C = connectedComponentIn K p) :
    ∃ O, IsOpen O ∧ ⋃₀ S = K ∩ O := by
  refine ⟨⋃₀ {W | IsOpen W ∧ K ∩ W ∈ S}, isOpen_sUnion fun W hW => hW.1, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨C, hC, hxC⟩
    obtain ⟨p, -, rfl⟩ := hS C hC
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_connectedComponentIn_eq_of_isPreconnected h p
    rw [hW] at hxC hC
    exact ⟨hxC.1, W, ⟨hWo, hC⟩, hxC.2⟩
  · rintro x ⟨hxK, W, ⟨-, hW⟩, hxW⟩
    exact ⟨K ∩ W, hW, hxK, hxW⟩

/-- A point of `K` outside a union of connected components of `K` has its whole component
outside that union. -/
theorem disjoint_connectedComponentIn_sUnion {S : Set (Set X)}
    (hS : ∀ C ∈ S, ∃ p ∈ K, C = connectedComponentIn K p) {q : X} (hq : q ∈ K \ ⋃₀ S) :
    Disjoint (connectedComponentIn K q) (⋃₀ S) := by
  rw [Set.disjoint_left]
  rintro x hxq ⟨C, hC, hxC⟩
  obtain ⟨p, -, rfl⟩ := hS C hC
  refine hq.2 ⟨_, hC, ?_⟩
  rw [connectedComponentIn_eq hxC, ← connectedComponentIn_eq hxq]
  exact mem_connectedComponentIn hq.1

/-- Removing a union of connected components from `K` does not change the component of a
remaining point. -/
theorem connectedComponentIn_diff_sUnion {S : Set (Set X)}
    (hS : ∀ C ∈ S, ∃ p ∈ K, C = connectedComponentIn K p) {q : X} (hq : q ∈ K \ ⋃₀ S) :
    connectedComponentIn (K \ ⋃₀ S) q = connectedComponentIn K q := by
  apply Subset.antisymm (connectedComponentIn_mono q sdiff_subset)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hq.1)
    (subset_sdiff.2 ⟨connectedComponentIn_subset K q, disjoint_connectedComponentIn_sUnion hS hq⟩)

/-- In the union of two disjoint closed sets, the first of them connected, the connected
component of a point of the first set is the first set. -/
theorem connectedComponentIn_union_left {K L : Set X} (hK : IsPreconnected K) (hKc : IsClosed K)
    (hLc : IsClosed L) (hd : Disjoint K L) {p : X} (hp : p ∈ K) :
    connectedComponentIn (K ∪ L) p = K := by
  apply Subset.antisymm
  · intro x hx
    rcases connectedComponentIn_subset _ _ hx with hxK | hxL
    · exact hxK
    · exfalso
      have hpc : p ∈ connectedComponentIn (K ∪ L) p := mem_connectedComponentIn (Or.inl hp)
      obtain ⟨y, -, hyK, hyL⟩ := isPreconnected_closed_iff.1
        (isPreconnected_connectedComponentIn (x := p) (F := K ∪ L)) K L hKc hLc
        (connectedComponentIn_subset _ _) ⟨p, hpc, hp⟩ ⟨x, hx, hxL⟩
      exact Set.disjoint_left.1 hd hyK hyL
  · exact hK.subset_connectedComponentIn hp subset_union_left

/-- A closed subset of `K` that is relatively open in `K` contains the connected component in `K`
of each of its points. -/
theorem connectedComponentIn_subset_of_inter_eq {K C O : Set X} (hC : IsClosed C) (hO : IsOpen O)
    (h : K ∩ O = C) {c : X} (hc : c ∈ C) : connectedComponentIn K c ⊆ C := by
  intro x hx
  by_contra hxC
  have hcK : c ∈ K ∩ O := h ▸ hc
  obtain ⟨y, hy, hyO, hyC⟩ := (isPreconnected_connectedComponentIn (x := c) (F := K)) O Cᶜ hO
    hC.isOpen_compl (fun z hz => by
      by_cases hzC : z ∈ C
      · exact Or.inl (h ▸ hzC : z ∈ K ∩ O).2
      · exact Or.inr hzC)
    ⟨c, mem_connectedComponentIn hcK.1, hcK.2⟩ ⟨x, hx, hxC⟩
  exact hyC (h ▸ ⟨connectedComponentIn_subset K c hy, hyO⟩)

/-- A homeomorphism carries the connected components of a set to those of its image. -/
theorem connectedComponentIn_image_homeomorph {Y : Type*} [TopologicalSpace Y] (φ : X ≃ₜ Y)
    (K : Set X) (p : X) :
    connectedComponentIn (φ '' K) (φ p) = φ '' connectedComponentIn K p := by
  by_cases hp : p ∈ K
  · exact (φ.image_connectedComponentIn hp).symm
  · rw [connectedComponentIn_eq_empty hp, image_empty, connectedComponentIn_eq_empty]
    rwa [φ.injective.mem_set_image]

end Topology

section Models

/-- A set of a real normed space that is star-shaped about the origin is locally connected at the
origin: every neighbourhood of `0` contains an open one meeting the set in a connected set. -/
theorem exists_isConnected_inter_of_starConvex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Set E} (hM : StarConvex ℝ 0 M) (h0 : (0 : E) ∈ M) {N : Set E}
    (hN : N ∈ 𝓝 (0 : E)) :
    ∃ B, IsOpen B ∧ (0 : E) ∈ B ∧ B ⊆ N ∧ IsConnected (M ∩ B) := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  refine ⟨Metric.ball 0 ε, Metric.isOpen_ball, Metric.mem_ball_self hε, hεN, ?_⟩
  have hstar : StarConvex ℝ 0 (M ∩ Metric.ball 0 ε) :=
    hM.inter ((convex_ball 0 ε).starConvex (Metric.mem_ball_self hε))
  exact (hstar.isPathConnected ⟨h0, Metric.mem_ball_self hε⟩).isConnected

/-- The first coordinate axis of the plane is star-shaped about the origin. -/
theorem starConvex_axis : StarConvex ℝ 0 {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by
  rw [starConvex_zero_iff]
  intro x hx a _ _
  simp only [mem_ofPred_eq] at hx ⊢
  simp [hx]

/-- The union of the two coordinate axes of the plane is star-shaped about the origin. -/
theorem starConvex_cross :
    StarConvex ℝ 0 {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∨ x 1 = 0} := by
  rw [starConvex_zero_iff]
  intro x hx a _ _
  simp only [mem_ofPred_eq] at hx ⊢
  rcases hx with hx | hx
  · left; simp [hx]
  · right; simp [hx]

/-- The closed ray of the plane on which the first coordinate is nonnegative and the second
vanishes is star-shaped about the origin. -/
theorem starConvex_ray :
    StarConvex ℝ 0 {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0} := by
  rw [starConvex_zero_iff]
  intro x hx a ha _
  simp only [mem_ofPred_eq] at hx ⊢
  exact ⟨by simpa using mul_nonneg ha hx.1, by simp [hx.2]⟩

/-- The ray of the closed half-plane on which the second coordinate vanishes is locally connected
at its end point. -/
theorem exists_isConnected_halfSpace_ray_inter {N : Set (EuclideanHalfSpace 2)}
    (hN : N ∈ 𝓝 (0 : EuclideanHalfSpace 2)) :
    ∃ B, IsOpen B ∧ (0 : EuclideanHalfSpace 2) ∈ B ∧ B ⊆ N ∧
      IsConnected ({z : EuclideanHalfSpace 2 | z.1 1 = 0} ∩ B) := by
  obtain ⟨u, hu, huN⟩ := mem_nhds_subtype _ _ _ |>.1 hN
  obtain ⟨B, hBo, h0B, hBu, hBc⟩ := exists_isConnected_inter_of_starConvex starConvex_ray
    (by simp) hu
  refine ⟨Subtype.val ⁻¹' B, hBo.preimage continuous_subtype_val, h0B,
    (preimage_mono hBu).trans huN, ?_⟩
  have himg : Subtype.val '' ({z : EuclideanHalfSpace 2 | z.1 1 = 0} ∩ Subtype.val ⁻¹' B) =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0} ∩ B := by
    ext x
    constructor
    · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
      exact ⟨⟨z.2, hz⟩, hzB⟩
    · rintro ⟨⟨hx0, hx1⟩, hxB⟩
      exact ⟨⟨x, hx0⟩, ⟨hx1, hxB⟩, rfl⟩
  rw [← himg] at hBc
  exact ⟨(image_nonempty.1 hBc.nonempty),
    (Topology.IsInducing.subtypeVal.isPreconnected_image).1 hBc.isPreconnected⟩

end Models

section Chart

variable {X : Type*} [TopologicalSpace X]

/-- Local connectedness passes through a chart: if a chart `e` around `p` carries `K` to a model
set `M` that is locally connected at `e p`, then every neighbourhood of `p` contains an open one
meeting `K` in a connected set. -/
theorem exists_isOpen_isConnected_inter_of_chart {E : Type*} [TopologicalSpace E] {K : Set X}
    {M : Set E} (e : OpenPartialHomeomorph X E) {p : X} (hp : p ∈ e.source)
    (hKe : e '' (K ∩ e.source) = M ∩ e.target)
    (hM : ∀ N ∈ 𝓝 (e p), ∃ B, IsOpen B ∧ e p ∈ B ∧ B ⊆ N ∧ IsConnected (M ∩ B))
    {U : Set X} (hU : U ∈ 𝓝 p) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsConnected (K ∩ V) := by
  have hN : e.target ∩ e.symm ⁻¹' (U ∩ e.source) ∈ 𝓝 (e p) := by
    have h1 : e.target ∈ 𝓝 (e p) := e.open_target.mem_nhds (e.map_source hp)
    have h2 : e.symm ⁻¹' (U ∩ e.source) ∈ 𝓝 (e p) := by
      apply (e.continuousAt_symm (e.map_source hp)).preimage_mem_nhds
      rw [e.left_inv hp]
      exact Filter.inter_mem hU (e.open_source.mem_nhds hp)
    exact Filter.inter_mem h1 h2
  obtain ⟨B, hBo, hpB, hBN, hBc⟩ := hM _ hN
  refine ⟨e.source ∩ e ⁻¹' B, e.isOpen_inter_preimage hBo, ⟨hp, hpB⟩, ?_, ?_⟩
  · rintro x ⟨hx, hxB⟩
    have := (hBN hxB).2
    simp only [mem_preimage, e.left_inv hx] at this
    exact this.1
  · have himg : K ∩ (e.source ∩ e ⁻¹' B) = e.symm '' (M ∩ B) := by
      ext x
      constructor
      · rintro ⟨hxK, hxs, hxB⟩
        have hex : e x ∈ M ∩ e.target := hKe ▸ mem_image_of_mem e ⟨hxK, hxs⟩
        exact ⟨e x, ⟨hex.1, hxB⟩, e.left_inv hxs⟩
      · rintro ⟨y, ⟨hyM, hyB⟩, rfl⟩
        have hyt : y ∈ e.target := (hBN hyB).1
        have hy : y ∈ e '' (K ∩ e.source) := hKe ▸ ⟨hyM, hyt⟩
        obtain ⟨x, ⟨hxK, hxs⟩, rfl⟩ := hy
        rw [e.left_inv hxs]
        exact ⟨hxK, hxs, hyB⟩
    rw [himg]
    exact hBc.image _ (e.continuousOn_symm.mono fun y hy => (hBN hy.2).1)

end Chart

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] {K : Set F}

/-- The curves of a link diagram satisfy the hypothesis of the lemmas of this file: near each of
its points the carrier is an arc, a crossing with some marked pair of corners, or the end of an
arc. -/
theorem exists_isCrossingAt_of_local_model [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} (D : SurfaceDiagram B) :
    ∀ p ∈ D.carrier, IsArcAt D.carrier p ∨ (∃ m, IsCrossingAt D.carrier p m) ∨
      IsEndAt D.carrier p :=
  fun p hp => (D.local_model p hp).imp id (Or.imp (fun h => ⟨_, h⟩) id)

/-- A subset of a surface that near each of its points is an arc, a crossing or the end of an arc
is locally connected: every neighbourhood of a point `p` of `K` contains an open neighbourhood of
`p` that meets `K` in a connected set. -/
theorem exists_isOpen_isConnected_inter
    (hK : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) {p : F} (hp : p ∈ K)
    {U : Set F} (hU : U ∈ 𝓝 p) :
    ∃ V, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ IsConnected (K ∩ V) := by
  rcases hK p hp with ⟨e, -, hpe, he0, hKe⟩ | ⟨m, e, -, hpe, he0, hKe, -⟩ | ⟨e, -, hpe, he0, hKe⟩
  · refine exists_isOpen_isConnected_inter_of_chart e hpe hKe ?_ hU
    rw [he0]
    exact fun N hN => exists_isConnected_inter_of_starConvex starConvex_axis (by simp) hN
  · refine exists_isOpen_isConnected_inter_of_chart e hpe hKe ?_ hU
    rw [he0]
    exact fun N hN => exists_isConnected_inter_of_starConvex starConvex_cross (by simp) hN
  · refine exists_isOpen_isConnected_inter_of_chart e hpe hKe ?_ hU
    rw [he0]
    exact fun N hN => exists_isConnected_halfSpace_ray_inter hN

/-- Every point of a subset of a surface that is locally an arc, a crossing or the end of an arc
has an open neighbourhood meeting the subset in a preconnected set. -/
theorem exists_isOpen_isPreconnected_inter
    (hK : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) :
    ∀ p ∈ K, ∃ V, IsOpen V ∧ p ∈ V ∧ IsPreconnected (K ∩ V) := by
  intro p hp
  obtain ⟨V, hVo, hpV, -, hVc⟩ := exists_isOpen_isConnected_inter hK hp Filter.univ_mem
  exact ⟨V, hVo, hpV, hVc.isPreconnected⟩

/-- Every connected component of a subset of a surface that is locally an arc, a crossing or the
end of an arc is relatively open in that subset. -/
theorem exists_isOpen_connectedComponentIn_eq
    (hK : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) (p : F) :
    ∃ W, IsOpen W ∧ connectedComponentIn K p = K ∩ W :=
  exists_isOpen_connectedComponentIn_eq_of_isPreconnected (exists_isOpen_isPreconnected_inter hK) p

/-- A compact subset of a surface that is locally an arc, a crossing or the end of an arc has
finitely many connected components. -/
theorem finite_components (hKc : IsCompact K)
    (hK : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) :
    {C | ∃ p ∈ K, C = connectedComponentIn K p}.Finite :=
  finite_components_of_isPreconnected hKc (exists_isOpen_isPreconnected_inter hK)

/-- Removing a set of connected components from a compact subset of a surface that is locally an
arc, a crossing or the end of an arc leaves a compact set. -/
theorem isCompact_diff_sUnion (hKc : IsCompact K)
    (hK : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) {S : Set (Set F)}
    (hS : ∀ C ∈ S, ∃ p ∈ K, C = connectedComponentIn K p) :
    IsCompact (K \ ⋃₀ S) := by
  obtain ⟨O, hO, hSO⟩ :=
    exists_isOpen_sUnion_eq_of_isPreconnected (exists_isOpen_isPreconnected_inter hK) hS
  rw [hSO, sdiff_self_inter]
  exact hKc.diff hO

/-- After removing a set of connected components from a subset of a surface that is locally an
arc, a crossing or the end of an arc, every remaining point has an open neighbourhood in which
nothing was removed. -/
theorem exists_isOpen_diff_sUnion
    (hK : ∀ p ∈ K, IsArcAt K p ∨ (∃ m, IsCrossingAt K p m) ∨ IsEndAt K p) {S : Set (Set F)}
    (hS : ∀ C ∈ S, ∃ p ∈ K, C = connectedComponentIn K p) {q : F} (hq : q ∈ K \ ⋃₀ S) :
    ∃ U, IsOpen U ∧ q ∈ U ∧ (K \ ⋃₀ S) ∩ U = K ∩ U := by
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_connectedComponentIn_eq hK q
  have hqW : q ∈ W := by
    have := mem_connectedComponentIn hq.1
    rw [hW] at this
    exact this.2
  refine ⟨W, hWo, hqW, Subset.antisymm (inter_subset_inter_left _ sdiff_subset) ?_⟩
  rintro x hx
  refine ⟨⟨hx.1, fun hxS => ?_⟩, hx.2⟩
  have hdisj := disjoint_connectedComponentIn_sUnion hS hq
  rw [hW] at hdisj
  exact Set.disjoint_left.1 hdisj hx hxS

end SurfaceDiagram

end Skein
