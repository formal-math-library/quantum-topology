import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.Complex
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc
import Canon.Other.Proofs.Lemmas.Manifold.SmoothComplex.Existence
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Dual thickenings with small stars in two homeomorphic manifolds

Given a homeomorphism of compact connected smooth three-manifolds there is a triangulation of
the first so fine that the open stars of both thickened skeleta, and their images, lie in charts.

## Main results

* `Canon.exists_subordinate_complex`
* `Canon.exists_dualProduct`
-/

noncomputable section

open Set Metric Topology Geometry
open scoped Manifold ContDiff

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A point of an open set has a smooth chart inside it onto the whole space. -/
theorem exists_chart_target_univ {W : Set N} (hW : IsOpen W) {p : N} (hp : p ∈ W) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, φ.target = univ ∧ p ∈ φ.source ∧
      φ.source ⊆ W := by
  set V := EuclideanSpace ℝ (Fin 3)
  set c := chartAt V p
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' W) := c.isOpen_inter_preimage_symm hW
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (c p) ⟨mem_chart_target V p, by
    simpa [c, c.left_inv (mem_chart_source V p)] using hp⟩
  set B := OpenPartialHomeomorph.univBall (c p) r
  have hB : B.target = ball (c p) r := OpenPartialHomeomorph.univBall_target (c p) hr
  have hBs : ∀ q, B q ∈ c.target ∩ c.symm ⁻¹' W := fun q ↦
    hball (hB ▸ B.map_source (by simp [B]))
  set φ := c.trans B.symm
  have ht : φ.target = univ := eq_univ_of_forall fun q ↦ ⟨by simp [B], (hBs q).1⟩
  refine ⟨φ, φ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, ht, ⟨mem_chart_source V p, ?_⟩, ?_⟩
  · refine ContMDiffOn.comp (t := ball (c p) r) ?_
      ((contMDiffOn_chart (I := 𝓡 3)).mono fun x hx ↦ hx.1) fun x hx ↦ hB ▸ hx.2
    exact (OpenPartialHomeomorph.contDiffOn_univBall_symm (n := (⊤ : ℕ∞))).contMDiffOn
  · rw [ht]
    exact contMDiffOn_chart_symm.comp
      ((OpenPartialHomeomorph.contDiff_univBall (n := (⊤ : ℕ∞))).contMDiff.contMDiffOn)
      fun q _ ↦ (hBs q).1
  · change c p ∈ B.target
    rw [hB]
    exact mem_ball_self hr
  · intro x hx
    have hx' : c x ∈ ball (c p) r := hB ▸ hx.2
    simpa [c.left_inv hx.1] using (hball hx').2

variable [T2Space N] [Nonempty N] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Nonempty N] in
/-- Two points of a manifold: every point has a closed set around one of them off it. -/
theorem exists_disjoint_nhds_of_manifold (p₀ : N) :
    ∃ (A₁ A₂ : Set N) (x₁ x₂ : N), IsClosed A₁ ∧ IsClosed A₂ ∧ A₁ ∈ 𝓝 x₁ ∧ A₂ ∈ 𝓝 x₂ ∧
      Disjoint A₁ A₂ := by
  obtain ⟨φ, -, ht, -, -⟩ := exists_chart_target_univ isOpen_univ (mem_univ p₀)
  have hne : φ.symm 0 ≠ φ.symm (EuclideanSpace.single 0 1) := fun h ↦ by
    have := φ.symm.injOn (by simp [ht]) (by simp [ht]) h
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) this
  obtain ⟨U₁, U₂, hU₁, hU₂, h₁, h₂, hd⟩ := t2_separation hne
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨A₁, hA₁, hAc₁, hAU₁⟩ := exists_mem_nhds_isClosed_subset (hU₁.mem_nhds h₁)
  obtain ⟨A₂, hA₂, hAc₂, hAU₂⟩ := exists_mem_nhds_isClosed_subset (hU₂.mem_nhds h₂)
  exact ⟨A₁, A₂, _, _, hAc₁, hAc₂, hA₁, hA₂, hd.mono hAU₁ hAU₂⟩

omit [NormedSpace ℝ E] in
/-- A compact set that covers a manifold has a radius on which charts onto the whole space are
defined and leave out a ball of that radius. -/
theorem exists_radius_chart {X : Set E} (hX : IsCompact X) (g : X ≃ₜ N) :
    ∃ δ > 0, ∀ a : X, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, φ.target = univ ∧
      (∀ y : X, dist y a < δ → g y ∈ φ.source) ∧
      ∃ z : X, ∀ y : X, dist y z < δ → g y ∉ φ.source := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  obtain ⟨A₁, A₂, x₁, x₂, hc₁, hc₂, hn₁, hn₂, hd⟩ :=
    exists_disjoint_nhds_of_manifold (Classical.arbitrary N)
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1
    (g.continuous.continuousAt.preimage_mem_nhds (x := g.symm x₁) (by simpa using hn₁))
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhds_iff.1
    (g.continuous.continuousAt.preimage_mem_nhds (x := g.symm x₂) (by simpa using hn₂))
  have hchart : ∀ p : N, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, φ.target = univ ∧
      p ∈ φ.source ∧ (φ.source ⊆ A₁ᶜ ∨ φ.source ⊆ A₂ᶜ) := fun p ↦ by
    by_cases hp : p ∈ A₁
    · obtain ⟨φ, h, h', h'', hsub⟩ :=
        exists_chart_target_univ hc₂.isOpen_compl (hd.notMem_of_mem_left hp)
      exact ⟨φ, h, h', h'', Or.inr hsub⟩
    · obtain ⟨φ, h, h', h'', hsub⟩ := exists_chart_target_univ hc₁.isOpen_compl hp
      exact ⟨φ, h, h', h'', Or.inl hsub⟩
  choose φ hφ hφt hφp hφA using hchart
  obtain ⟨δ₀, hδ₀, hleb⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set X)) isCompact_univ
    (fun p : N ↦ g.continuous.isOpen_preimage _ (φ p).open_source)
    fun x _ ↦ mem_iUnion.2 ⟨g x, hφp (g x)⟩
  refine ⟨min δ₀ (min r₁ r₂), lt_min hδ₀ (lt_min hr₁ hr₂), fun a ↦ ?_⟩
  obtain ⟨p, hp⟩ := hleb a (mem_univ a)
  refine ⟨φ p, hφ p, hφt p, fun y hy ↦ hp (hy.trans_le (min_le_left _ _)), ?_⟩
  rcases hφA p with h | h
  · exact ⟨g.symm x₁, fun y hy hys ↦ h hys
      (hb₁ (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))))⟩
  · exact ⟨g.symm x₂, fun y hy hys ↦ h hys
      (hb₂ (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _))))⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [Nonempty N] in
/-- A point of a star is close to every vertex of its face in a fine complex. -/
theorem dist_le_of_mem_faceStar [DecidableEq E] {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    {ε : ℝ} (hmesh : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ∀ y ∈ convexHull ℝ (s : Set E), dist x y ≤ ε)
    {s : Finset E} {a : E} (ha : a ∈ s) {x : K.space} (hx : x ∈ faceStar hK s) :
    dist (x : E) a ≤ ε := by
  obtain ⟨u, hu, hxu⟩ := SimplicialComplex.mem_space_iff.1 x.2
  exact hmesh u hu _ hxu _
    (subset_convexHull ℝ _ (Finset.mem_coe.2 (subset_of_faceWeight_pos hK hu hxu hx ha)))

omit [T2Space N] [Nonempty N] in
/-- In a fine complex both skeleta are subordinate. -/
theorem isSubordinate_map_of_dist_le [FiniteDimensional ℝ E] [DecidableEq E]
    {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hM : IsClosedTopologicalManifold 3 K.space) (g : K.space ≃ₜ N) {δ ε : ℝ}
    (hcharts : ∀ a : K.space, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, φ.target = univ ∧
      (∀ y : K.space, dist y a < δ → g y ∈ φ.source) ∧
      ∃ z : K.space, ∀ y : K.space, dist y z < δ → g y ∉ φ.source)
    (hε : ε < δ) (hmesh : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ∀ y ∈ convexHull ℝ (s : Set E), dist x y ≤ ε) :
    ((lowerThickening hK hM).map g).IsSubordinate ∧
      ((upperThickening hK hM).map g).IsSubordinate := by
  have key : ∀ s ∈ K.faces, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, φ.target = univ ∧
      g '' faceStar hK s ⊆ φ.source ∧
      (∃ x ∉ φ.source, (lowerThickening hK hM).height (g.symm x) = 1) ∧
      ∃ x ∉ φ.source, (upperThickening hK hM).height (g.symm x) = 1 := by
    intro s hs
    obtain ⟨a, ha⟩ := K.nonempty_of_mem_faces hs
    obtain ⟨φ, hφ, hφt, hin, z, hout⟩ := hcharts
      ⟨a, K.convexHull_subset_space hs (subset_convexHull ℝ _ (Finset.mem_coe.2 ha))⟩
    refine ⟨φ, hφ, hφt, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact hin y ((dist_le_of_mem_faceStar hK hmesh ha hy).trans_lt hε)
    obtain ⟨u, hu, hzu⟩ := SimplicialComplex.mem_space_iff.1 z.2
    obtain ⟨q, hq, huq⟩ := exists_topFace_superset_of_closed hK hM u hu
    have hzq := convexHull_mono (Finset.coe_subset.2 huq) hzu
    obtain ⟨⟨y₁, hy₁, h₁⟩, y₂, hy₂, h₂⟩ := exists_height_eq_one hK hM hq
    have hqK := ((mem_topFaces hK).1 hq).1
    exact ⟨⟨g y₁, hout y₁ ((hmesh q hqK _ hy₁ _ hzq).trans_lt hε), by rwa [g.symm_apply_apply]⟩,
      g y₂, hout y₂ ((hmesh q hqK _ hy₂ _ hzq).trans_lt hε), by rwa [g.symm_apply_apply]⟩
  constructor
  · intro v
    obtain ⟨φ, hφ, ht, hs, h, -⟩ :=
      key _ ((mem_sideFaces hK).1 ((sideFaces hK 1).equivFin.symm v).2).1
    exact ⟨φ, hφ, ht, hs, h⟩
  · intro v
    obtain ⟨φ, hφ, ht, hs, -, h⟩ :=
      key _ ((mem_sideFaces hK).1 ((sideFaces hK 3).equivFin.symm v).2).1
    exact ⟨φ, hφ, ht, hs, h⟩

omit [T2Space N] [Nonempty N] [NormedSpace ℝ E] [IsManifold (𝓡 3) ∞ N] in
/-- Small charts on a set are small charts on an equal one. -/
theorem charts_of_eq {X Y : Set E} (hXY : Y = X) (g : X ≃ₜ N) {δ : ℝ}
    (hg : ∀ a : X, ∃ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, c.target = univ ∧
      (∀ y : X, dist y a < δ → g y ∈ c.source) ∧
      ∃ z : X, ∀ y : X, dist y z < δ → g y ∉ c.source) :
    ∀ a : Y, ∃ c ∈ IsManifold.maximalAtlas (𝓡 3) ∞ N, c.target = univ ∧
      (∀ y : Y, dist y a < δ → ((Homeomorph.setCongr hXY).trans g) y ∈ c.source) ∧
      ∃ z : Y, ∀ y : Y, dist y z < δ → ((Homeomorph.setCongr hXY).trans g) y ∉ c.source := by
  subst hXY
  exact hg

omit [T2Space N] [Nonempty N] in
/-- Mapping twice is mapping by the composite. -/
theorem GraphThickening.IsSubordinate.map_map {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T : GraphThickening X} {φ : X ≃ₜ Y} {h : Y ≃ₜ N}
    (hT : (T.map (φ.trans h)).IsSubordinate) : ((T.map φ).map h).IsSubordinate := by
  intro v
  obtain ⟨c, hc, ht, hs, x, hx, hx1⟩ := hT v
  refine ⟨c, hc, ht, ?_, x, hx, hx1⟩
  change h '' (φ '' T.star v) ⊆ c.source
  rw [image_image]
  exact hs

variable {M M' : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace M'] [T2Space M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M']

/-- For two homeomorphic compact connected smooth three-manifolds there is a triangulation of the
first in which both thickened skeleta and their images have small stars. -/
theorem exists_subordinate_complex (h : M ≃ₜ M') :
    ∃ (m : ℕ) (K : SimplicialComplex ℝ (Fin m → ℝ)) (hK : K.faces.Finite)
      (hM : IsClosedTopologicalManifold 3 K.space) (φ : K.space ≃ₜ M),
      ((lowerThickening hK hM).map φ).IsSubordinate ∧
      ((upperThickening hK hM).map φ).IsSubordinate ∧
      (((lowerThickening hK hM).map φ).map h).IsSubordinate ∧
      (((upperThickening hK hM).map φ).map h).IsSubordinate := by
  have : Nonempty M' := (inferInstance : Nonempty M).map h
  obtain ⟨m, K₀, f, hf, hcov⟩ := exists_isSmoothComplex_covering (M := M) isCompact_univ
  have hsurj : f '' K₀.space = univ := univ_subset_iff.1 (hcov.trans interior_subset)
  have : CompactSpace K₀.space := isCompact_iff_compactSpace.1 hf.isCompact_space
  have hbij : Function.Bijective fun y : K₀.space ↦ f y :=
    ⟨fun a b hab ↦ Subtype.ext (hf.injOn a.2 b.2 hab), fun x ↦ by
      obtain ⟨y, hy, rfl⟩ := hsurj.superset (mem_univ x)
      exact ⟨⟨y, hy⟩, rfl⟩⟩
  let φ₀ : K₀.space ≃ₜ M := (continuousOn_iff_continuous_domRestrict.1
    hf.continuousOn).homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
  obtain ⟨δ₁, hδ₁, hc₁⟩ := exists_radius_chart hf.isCompact_space φ₀
  obtain ⟨δ₂, hδ₂, hc₂⟩ := exists_radius_chart hf.isCompact_space (φ₀.trans h)
  obtain ⟨K, hK, hsub, hmesh⟩ :=
    exists_isSubdivision_dist_le hf.finite (half_pos (lt_min hδ₁ hδ₂))
  let φ : K.space ≃ₜ M := (Homeomorph.setCongr hsub.space_eq).trans φ₀
  have : CompactSpace K.space := φ.symm.compactSpace
  have : SecondCountableTopology K.space := inferInstance
  have hM : IsClosedTopologicalManifold 3 K.space :=
    ⟨inferInstance, inferInstance, inferInstance, eq_univ_of_forall fun x ↦ by
      obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), φ x ∈ e.source :=
        ⟨_, mem_chart_source _ (φ x)⟩
      exact ⟨φ.toOpenPartialHomeomorph.trans e, by simpa using he⟩⟩
  refine ⟨m, K, hK, hM, φ, ?_⟩
  have hlt : min δ₁ δ₂ / 2 < min δ₁ δ₂ := half_lt_self (lt_min hδ₁ hδ₂)
  obtain ⟨h₁, h₂⟩ := isSubordinate_map_of_dist_le hK hM φ (charts_of_eq hsub.space_eq φ₀ hc₁)
    (hlt.trans_le (min_le_left _ _)) hmesh
  obtain ⟨h₃, h₄⟩ := isSubordinate_map_of_dist_le hK hM (φ.trans h) (charts_of_eq hsub.space_eq
    (φ₀.trans h) hc₂)
    (hlt.trans_le (min_le_right _ _)) hmesh
  exact ⟨h₁, h₂, h₃.map_map, h₄.map_map⟩

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- In a triangulated connected closed three-manifold the set between the two thickened skeleta is
their common middle level times the line, the middle level is connected, and the two skeleta have
equal cycle ranks, at least two. -/
theorem exists_dualProduct {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {K : SimplicialComplex ℝ E} (hK : K.faces.Finite)
    (hM : IsClosedTopologicalManifold 3 K.space) (φ : K.space ≃ₜ M) :
    let T := (lowerThickening hK hM).map φ
    let T' := (upperThickening hK hM).map φ
    ∃ e : {x // T.height x = 1 / 2} × ℝ → M, IsOpenEmbedding e ∧
      range e = T.height ⁻¹' Ioo 0 1 ∧
      (∃ g : ℝ → ℝ, StrictMono g ∧ ∀ a t, T.height (e (a, t)) = g t) ∧
      IsPathConnected (T.height ⁻¹' {1 / 2}) ∧
      T.edgeCount + T'.nodeCount = T'.edgeCount + T.nodeCount ∧
      T.nodeCount + 1 ≤ T.edgeCount := by
  classical
  have : ConnectedSpace K.space := φ.symm.surjective.connectedSpace φ.symm.continuous
  obtain ⟨e, he, hr, -, hh⟩ := exists_joinProduct hK (exists_topFace_superset_of_closed hK hM)
  let lev : {x // ((lowerThickening hK hM).map φ).height x = 1 / 2} ≃ₜ
      {x : K.space // sideHeight hK 1 x = 1 / 2} := φ.symm.subtype fun _ ↦ Iff.rfl
  refine ⟨fun p ↦ φ (e (lev p.1, p.2)),
    φ.isOpenEmbedding.comp (he.comp (lev.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding),
    ?_, ⟨Real.sigmoid, Real.sigmoid_strictMono, fun a t ↦ ?_⟩, ?_, ?_, ?_⟩
  · rw [show (fun p : _ × ℝ ↦ φ (e (lev p.1, p.2))) =
      φ ∘ e ∘ lev.prodCongr (Homeomorph.refl ℝ) from rfl, range_comp,
      (lev.prodCongr (Homeomorph.refl ℝ)).surjective.range_comp, hr, φ.image_eq_preimage_symm]
    rfl
  · change sideHeight hK 1 (φ.symm (φ _)) = _
    rw [φ.symm_apply_apply]
    exact hh _ t
  · have := (isPathConnected_middleLevel hK hM).image φ.continuous
    rwa [φ.image_eq_preimage_symm] at this
  · change (lowerThickening hK hM).edgeCount + (upperThickening hK hM).nodeCount =
      (upperThickening hK hM).edgeCount + (lowerThickening hK hM).nodeCount
    rw [lowerThickening_edgeCount, upperThickening_edgeCount]
    omega
  · change (lowerThickening hK hM).nodeCount + 1 ≤ (lowerThickening hK hM).edgeCount
    rw [lowerThickening_edgeCount]
    have := (topFaces_three_nonempty hK hM.isTopologicalManifoldWithBoundary).card_pos
    omega

end Canon
