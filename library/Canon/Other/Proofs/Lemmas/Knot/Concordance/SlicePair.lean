import Canon.Other.Proofs.Knot.Concordance.HomologyBall
import Canon.Other.Proofs.Knot.Concordance.TopologicallySlice
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.FlatBox
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TrivialTwist
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The pair of a four-manifold and a locally flat disc

Charts of a manifold with boundary give every point boxes: neighbourhoods that are products of
intervals in coordinates. For a locally flat surface the boxes may be taken flat for it, and they
restrict to flat boxes for the boundary of the surface in the boundary of the manifold. A slice
disc is a compact, path connected copy of the convex disc and meets the boundary in a circle.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.hasConvexNhds`
* `Canon.IsTopologicalManifoldWithBoundary.hasConvexNhds_boundary`
* `Canon.IsLocallyFlatSurface.hasFlatBoxes`
* `Canon.IsLocallyFlatSurface.hasFlatBoxes_boundary`
* `Canon.IsIntegralHomologyFourBall.isPointAcyclic`
-/

noncomputable section

open Set Topology Filter Metric

namespace Canon

variable {X : Type*} [TopologicalSpace X] {n : ℕ} [NeZero n]

/-- The coordinates of a half-space chart. -/
def chartCoord (e : OpenPartialHomeomorph X (EuclideanHalfSpace n)) (x : X) : Fin n → ℝ :=
  fun i ↦ (e x).1 i

/-- Chart coordinates are continuous on the source. -/
lemma continuousOn_chartCoord (e : OpenPartialHomeomorph X (EuclideanHalfSpace n)) :
    ContinuousOn (chartCoord e) e.source :=
  (continuous_pi fun i ↦ (EuclideanSpace.proj i).continuous.comp
    continuous_subtype_val).comp_continuousOn e.continuousOn

/-- Chart coordinates are injective on the source. -/
lemma injOn_chartCoord (e : OpenPartialHomeomorph X (EuclideanHalfSpace n)) :
    InjOn (chartCoord e) e.source :=
  fun _ hx _ hy h ↦ e.injOn hx hy (Subtype.ext (PiLp.ext (congrFun h)))

/-- A point of the source of a half-space chart lies on the boundary when its first coordinate
vanishes. -/
lemma mem_manifoldBoundary_iff_chartCoord (e : OpenPartialHomeomorph X (EuclideanHalfSpace n))
    {x : X} (hx : x ∈ e.source) : x ∈ manifoldBoundary n X ↔ chartCoord e x 0 = 0 := by
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hx, mem_manifoldBoundary_halfSpace_iff]
  rfl

/-- Each point of the source of a half-space chart has arbitrarily small open neighbourhoods on
which the coordinates are a homeomorphism onto a product of intervals, each a neighbourhood of
the coordinate of the point except possibly the first. -/
theorem exists_box (e : OpenPartialHomeomorph X (EuclideanHalfSpace n)) {x : X}
    (hx : x ∈ e.source) {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ V ⊆ e.source ∧
      ∃ (J : Fin n → Set ℝ) (e' : V ≃ₜ Set.univ.pi J), (∀ i, Convex ℝ (J i)) ∧
        (∀ i, i ≠ 0 → J i ∈ 𝓝 (chartCoord e x i)) ∧
        ∀ y : V, (e' y : Fin n → ℝ) = chartCoord e y := by
  obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.1 hU
  have hS : IsOpen (e '' (e.source ∩ W)) := e.isOpen_image_source_inter hW
  obtain ⟨O, hO, hOS⟩ := isOpen_induced_iff.1 hS
  have hxO : (e x).1 ∈ O := (Set.ext_iff.1 hOS (e x)).2 ⟨x, ⟨hx, hxW⟩, rfl⟩
  have hO' : (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) ⁻¹' O ∈
      𝓝 (chartCoord e x) :=
    (hO.preimage (PiLp.continuous_toLp 2 _)).mem_nhds (by
      show WithLp.toLp 2 (chartCoord e x) ∈ O
      exact hxO)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hO'
  let J : Fin n → Set ℝ := fun i ↦
    if i = 0 then Metric.ball (chartCoord e x i) ε ∩ Ici 0 else Metric.ball (chartCoord e x i) ε
  let V : Set X := e.source ∩ chartCoord e ⁻¹' Metric.ball (chartCoord e x) ε
  have hJ : ∀ z : Fin n → ℝ, z ∈ Set.univ.pi J ↔ z ∈ Metric.ball (chartCoord e x) ε ∧ 0 ≤ z 0 := by
    intro z
    rw [ball_pi _ hε]
    simp only [Set.mem_pi, Set.mem_univ, true_implies, J]
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, ?_⟩, fun h i ↦ ?_⟩
    · have := h i
      split_ifs at this
      · exact this.1
      · exact this
    · simpa using (h 0).2
    · split_ifs with hi
      · exact ⟨h.1 i, hi ▸ h.2⟩
      · exact h.1 i
  have hback : ∀ z : Fin n → ℝ, z ∈ Metric.ball (chartCoord e x) ε → (h0 : 0 ≤ z 0) →
      (⟨WithLp.toLp 2 z, h0⟩ : EuclideanHalfSpace n) ∈ e '' (e.source ∩ W) := fun z hz h0 ↦ by
    rw [← hOS]; exact hball hz
  have hVmem : ∀ y ∈ V, y ∈ e.source ∩ W := fun y hy ↦ by
    obtain ⟨w, hw, hwy⟩ := hback _ hy.2 (e y).2
    have : e w = e y := hwy.trans (Subtype.ext rfl)
    exact e.injOn hw.1 hy.1 this ▸ hw
  have hsymm : ∀ z ∈ Set.univ.pi J, ∃ h0 : 0 ≤ z 0,
      e.symm ⟨WithLp.toLp 2 z, h0⟩ ∈ V ∧ (⟨WithLp.toLp 2 z, h0⟩ : EuclideanHalfSpace n) ∈ e.target ∧
      chartCoord e (e.symm ⟨WithLp.toLp 2 z, h0⟩) = z := fun z hz ↦ by
    obtain ⟨hz, h0⟩ := (hJ z).1 hz
    obtain ⟨w, ⟨hw, -⟩, hwz⟩ := hback z hz h0
    have ht : (⟨WithLp.toLp 2 z, h0⟩ : EuclideanHalfSpace n) ∈ e.target := hwz ▸ e.map_source hw
    have hc : chartCoord e (e.symm ⟨WithLp.toLp 2 z, h0⟩) = z := by
      funext i; simp only [chartCoord, e.right_inv ht]
    exact ⟨h0, ⟨e.map_target ht, by rw [mem_preimage, hc]; exact hz⟩, ht, hc⟩
  choose h0 hsV hst hsc using hsymm
  refine ⟨V, (continuousOn_chartCoord e).isOpen_inter_preimage e.open_source isOpen_ball,
    ⟨hx, mem_ball_self hε⟩, fun y hy ↦ hWU (hVmem y hy).2, inter_subset_left, J,
    { toFun := fun y ↦ ⟨chartCoord e y, (hJ _).2 ⟨y.2.2, (e y).2⟩⟩
      invFun := fun z ↦ ⟨e.symm ⟨WithLp.toLp 2 z.1, h0 z z.2⟩, hsV z z.2⟩
      left_inv := fun y ↦ Subtype.ext ?_
      right_inv := fun z ↦ Subtype.ext (hsc z z.2)
      continuous_toFun := ?_
      continuous_invFun := ?_ }, fun i ↦ ?_, fun i hi ↦ ?_, fun y ↦ rfl⟩
  · exact (congrArg e.symm (Subtype.ext rfl)).trans (e.left_inv y.2.1)
  · exact ((continuousOn_chartCoord e).comp_continuous continuous_subtype_val
      fun y ↦ y.2.1).subtype_mk _
  · exact (e.continuousOn_symm.comp_continuous
      (((PiLp.continuous_toLp 2 _).comp continuous_subtype_val).subtype_mk _)
      fun z ↦ hst z z.2).subtype_mk _
  · simp only [J]
    split_ifs
    · exact (convex_ball _ _).inter (convex_Ici _)
    · exact convex_ball _ _
  · simp only [J, if_neg hi]
    exact ball_mem_nhds _ hε

/-- Every point of a manifold with boundary has small convex neighbourhoods. -/
theorem IsTopologicalManifoldWithBoundary.hasConvexNhds
    (hX : IsTopologicalManifoldWithBoundary n X) : HasConvexNhds X := fun x U hU ↦ by
  obtain ⟨e, hx⟩ := hX.exists_chart x
  obtain ⟨V, hV, hxV, hVU, -, J, e', hJ, -, -⟩ := exists_box e hx hU
  exact ⟨V, hVU, hV, hxV, n, _, convex_pi fun i _ ↦ hJ i, ⟨e'⟩⟩

/-- A chart maps the trace of a box on the boundary onto the product with first interval zero. -/
theorem exists_box_boundary (e : OpenPartialHomeomorph X (EuclideanHalfSpace n))
    {x : manifoldBoundary n X} (hx : (x : X) ∈ e.source) {U : Set (manifoldBoundary n X)}
    (hU : U ∈ 𝓝 x) :
    ∃ V : Set (manifoldBoundary n X), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ (∀ y ∈ V, (y : X) ∈ e.source) ∧
      ∃ (J : Fin n → Set ℝ) (e' : V ≃ₜ Set.univ.pi J), (∀ i, Convex ℝ (J i)) ∧
        (∀ i, i ≠ 0 → J i ∈ 𝓝 (chartCoord e x i)) ∧
        ∀ y : V, (e' y : Fin n → ℝ) = chartCoord e y.1 := by
  obtain ⟨U', hU', hU'U⟩ := mem_nhds_induced _ _ _ |>.1 hU
  obtain ⟨V, hV, hxV, hVU, hVs, J, e', hJ, hJn, he'⟩ := exists_box e hx hU'
  let J' : Fin n → Set ℝ := fun i ↦ if i = 0 then J i ∩ {0} else J i
  have hmem : ∀ z : Fin n → ℝ, z ∈ Set.univ.pi J' ↔ z ∈ Set.univ.pi J ∧ z 0 = 0 := by
    intro z
    simp only [Set.mem_pi, Set.mem_univ, true_implies, J']
    refine ⟨fun h ↦ ⟨fun i ↦ ?_, by simpa using (h 0).2⟩, fun h i ↦ ?_⟩
    · have := h i
      split_ifs at this
      · exact this.1
      · exact this
    · split_ifs with hi
      · exact ⟨h.1 i, hi ▸ h.2⟩
      · exact h.1 i
  have hbd : ∀ z : Set.univ.pi J', ((e'.symm ⟨z.1, ((hmem _).1 z.2).1⟩ : V) : X) ∈
      manifoldBoundary n X := fun z ↦ by
    rw [mem_manifoldBoundary_iff_chartCoord e (hVs (Subtype.prop _)), ← he']
    simpa using ((hmem _).1 z.2).2
  refine ⟨Subtype.val ⁻¹' V, hV.preimage continuous_subtype_val, hxV,
    fun y hy ↦ hU'U (hVU hy), fun y hy ↦ hVs hy, J',
    { toFun := fun y ↦ ⟨(e' ⟨y.1.1, y.2⟩ : Fin n → ℝ), (hmem _).2 ⟨(e' _).2, ?_⟩⟩
      invFun := fun z ↦ ⟨⟨(e'.symm ⟨z.1, ((hmem _).1 z.2).1⟩ : V), hbd z⟩,
        (e'.symm ⟨z.1, ((hmem _).1 z.2).1⟩).2⟩
      left_inv := fun y ↦ ?_
      right_inv := fun z ↦ ?_
      continuous_toFun := by fun_prop
      continuous_invFun := ((continuous_subtype_val.comp (e'.symm.continuous.comp
        (continuous_subtype_val.subtype_mk fun z : Set.univ.pi J' ↦
          ((hmem _).1 z.2).1))).subtype_mk hbd).subtype_mk _ }, fun i ↦ ?_, fun i hi ↦ ?_,
    fun y ↦ he' _⟩
  · rw [he']; exact (mem_manifoldBoundary_iff_chartCoord e (hVs y.2)).1 y.1.2
  · refine Subtype.ext (Subtype.ext ?_)
    simp
  · refine Subtype.ext ?_
    simp
  · simp only [J']
    split_ifs
    · exact (hJ i).inter (convex_singleton 0)
    · exact hJ i
  · simp only [J', if_neg hi]
    exact hJn i hi

/-- Every point of the boundary of a manifold has small convex neighbourhoods in the boundary. -/
theorem IsTopologicalManifoldWithBoundary.hasConvexNhds_boundary
    (hX : IsTopologicalManifoldWithBoundary n X) : HasConvexNhds (manifoldBoundary n X) :=
  fun x U hU ↦ by
  obtain ⟨e, hx⟩ := hX.exists_chart x
  obtain ⟨V, hV, hxV, hVU, -, J, e', hJ, -, -⟩ := exists_box_boundary e hx hU
  exact ⟨V, hVU, hV, hxV, n, _, convex_pi fun i _ ↦ hJ i, ⟨e'⟩⟩

/-- Near each point of a manifold with boundary the coordinates of a chart are continuous and
injective. -/
theorem IsTopologicalManifoldWithBoundary.exists_local_coordinates
    (hX : IsTopologicalManifoldWithBoundary n X) (x : X) :
    ∃ U ∈ 𝓝 x, ∃ (m : ℕ) (f : X → Fin m → ℝ), ContinuousOn f U ∧ InjOn f U := by
  obtain ⟨e, hx⟩ := hX.exists_chart x
  exact ⟨e.source, e.open_source.mem_nhds hx, n, chartCoord e, continuousOn_chartCoord e,
    injOn_chartCoord e⟩

omit [NeZero n] in
/-- The boundary of a compact manifold is compact. -/
theorem compactSpace_manifoldBoundary [CompactSpace X] :
    CompactSpace (manifoldBoundary n X) :=
  isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact

/-- A set with flat boxes has dense complement. -/
theorem HasFlatBoxes.dense_compl {D : Set X} (hD : HasFlatBoxes D) : Dense Dᶜ := by
  intro x
  by_cases hx : x ∈ D
  · refine mem_closure_iff_nhds.2 fun U hU ↦ ?_
    obtain ⟨V, hVU, hxV, -, m, J, a, b, e, -, hJ, hJa, -, hD'⟩ := hD x hx U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hJa
    classical
    let z : Fin m → ℝ := Function.update (e ⟨x, hxV⟩ : Fin m → ℝ) a (ε / 2)
    have hz : z ∈ Set.univ.pi J := fun i _ ↦ by
      by_cases hi : i = a
      · subst hi
        simp only [z, Function.update_self]
        exact hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
                        exact half_lt_self hε)
      · simpa [z, Function.update_of_ne hi] using (e ⟨x, hxV⟩).2 i trivial
    refine ⟨(e.symm ⟨z, hz⟩ : V), hVU (Subtype.prop _), fun h ↦ ?_⟩
    have := ((hD' _).1 h).1
    rw [e.apply_symm_apply] at this
    simp [z, hε.ne'] at this
  · exact subset_closure hx

section Surface

variable {X : Type*} [TopologicalSpace X] {D : Set X} (hD : IsLocallyFlatSurface D)
include hD

/-- A locally flat surface has flat boxes. -/
theorem IsLocallyFlatSurface.hasFlatBoxes : HasFlatBoxes D := fun x hx U hU ↦ by
  obtain ⟨e, hxe, hflat⟩ := hD.2 x hx
  obtain ⟨V, hV, hxV, hVU, hVs, J, e', hJ, hJn, he'⟩ := exists_box e hxe hU
  obtain ⟨h2, h3⟩ := (hflat x hxe).1 hx
  refine ⟨V, hVU, hxV, hV, 4, J, 2, 3, e', by decide, hJ, ?_, ?_, fun y ↦ ?_⟩
  · simpa [chartCoord, h2] using hJn 2 (by decide)
  · simpa [chartCoord, h3] using hJn 3 (by decide)
  · rw [he']; exact hflat y (hVs y.2)

/-- The boundary of a locally flat surface has flat boxes in the boundary of the manifold. -/
theorem IsLocallyFlatSurface.hasFlatBoxes_boundary :
    HasFlatBoxes (Subtype.val ⁻¹' D : Set (manifoldBoundary 4 X)) := fun x hx U hU ↦ by
  obtain ⟨e, hxe, hflat⟩ := hD.2 x hx
  obtain ⟨V, hV, hxV, hVU, hVs, J, e', hJ, hJn, he'⟩ := exists_box_boundary e hxe hU
  obtain ⟨h2, h3⟩ := (hflat x.1 hxe).1 hx
  refine ⟨V, hVU, hxV, hV, 4, J, 2, 3, e', by decide, hJ, ?_, ?_, fun y ↦ ?_⟩
  · simpa [chartCoord, h2] using hJn 2 (by decide)
  · simpa [chartCoord, h3] using hJn 3 (by decide)
  · rw [he']; exact hflat y.1.1 (hVs y.1 y.2)

end Surface

/-- A slice knot bounds a compact, path connected locally flat disc, homeomorphic to the convex
disc, whose trace on the boundary is the knot, a circle. -/
theorem IsTopologicallySliceIn.exists_disc {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsTopologicallySliceIn X K) :
    ∃ D : Set X, IsLocallyFlatSurface D ∧ IsCompact D ∧ D ∩ manifoldBoundary 4 X = K ∧
      (Subtype.val ⁻¹' D : Set (manifoldBoundary 4 X)) = Subtype.val ⁻¹' K ∧
      IsPathConnected D ∧ Nonempty (D ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∧
      Nonempty (K ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  obtain ⟨D, h, hD, hDK, hc⟩ := hK
  refine ⟨D, hD, hD.1, hDK, ?_, ?_, ⟨h⟩, ⟨?_⟩⟩
  · ext y; simp [← hDK]
  · have : PathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1
        ((convex_closedBall _ _).isPathConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    exact isPathConnected_iff_pathConnectedSpace.2
      (h.symm.surjective.pathConnectedSpace h.symm.continuous)
  · let g : D ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := h
    have hsub : K ⊆ D := hDK ▸ inter_subset_left
    have hnorm : ∀ x (hx : x ∈ D), x ∈ K ↔ ‖(g ⟨x, hx⟩).1‖ = 1 := fun x hx ↦ by
      rw [← hc]
      exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun h1 ↦ ⟨⟨x, hx⟩, h1, rfl⟩⟩
    exact {
      toFun := fun x ↦ ⟨(g ⟨x.1, hsub x.2⟩).1,
        mem_sphere_zero_iff_norm.2 ((hnorm x.1 _).1 x.2)⟩
      invFun := fun u ↦ ⟨(g.symm ⟨u.1, sphere_subset_closedBall u.2⟩).1,
        (hnorm _ (g.symm _).2).2 (by simp)⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun u ↦ by ext; simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- An integral homology four-ball is path connected. -/
theorem IsIntegralHomologyFourBall.pathConnectedSpace {X : Type} [TopologicalSpace X]
    (hX : IsIntegralHomologyFourBall X) : PathConnectedSpace X := by
  choose e he using hX.isManifold.exists_chart
  let : ChartedSpace (EuclideanHalfSpace 4) X :=
    { atlas := Set.range e, chartAt := e, mem_chart_source := he,
      chart_mem_atlas := Set.mem_range_self }
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) X
  have := hX.connectedSpace
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

/-- An integral homology four-ball is acyclic modulo a point, over every commutative ring. -/
theorem IsIntegralHomologyFourBall.isPointAcyclic {X : Type} [TopologicalSpace X]
    (hX : IsIntegralHomologyFourBall X) {R : Type} [CommRing R] (x₀ : X) :
    IsPointAcyclic R x₀ := by
  have := hX.pathConnectedSpace
  exact isPointAcyclic_of_subsingleton_singularHomology hX.homology_eq_zero x₀

/-- A slice disc is acyclic modulo a point, over every commutative ring. -/
theorem isPointAcyclic_of_homeomorph_closedBall {X : Type} [TopologicalSpace X] {D : Set X}
    (h : D ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) {R : Type} [CommRing R] (x₀ : D) :
    IsPointAcyclic R x₀ := by
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace D := h.toHomotopyEquiv.contractibleSpace
  exact isPointAcyclic_of_contractible x₀

end Canon
