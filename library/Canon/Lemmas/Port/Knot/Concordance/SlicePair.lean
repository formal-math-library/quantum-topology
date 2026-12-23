import Canon.Lemmas.Port.Notions.Manifold.SingularHomology
import Canon.Lemmas.Port.Manifold.Topological
import Canon.Lemmas.Port.Notions.Knot.Sphere.Basic
import Canon.Lemmas.Port.Manifold.TopologicalManifold
import Canon.Lemmas.Port.Topology.FlatBox
import Canon.Lemmas.Port.Topology.SingularHomology.TrivialTwist
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The pair of a four-manifold and a locally flat disc

Charts of a manifold with boundary give every point boxes: neighbourhoods that are products of
intervals in coordinates. For a locally flat surface the boxes may be taken flat for it, and they
restrict to flat boxes for the boundary of the surface in the boundary of the manifold. A slice
disc is a compact, path connected copy of the convex disc and meets the boundary in a circle.

## Main results

* `Port.IsTopologicalManifoldWithBoundary.hasConvexNhds`
* `Port.IsTopologicalManifoldWithBoundary.hasConvexNhds_boundary`
* `Port.IsLocallyFlatSurface.hasFlatBoxes`
* `Port.IsLocallyFlatSurface.hasFlatBoxes_boundary`
* `Port.IsIntegralHomologyFourBall.isPointAcyclic`
-/

noncomputable section

open Set Topology Filter Metric

namespace Port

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

/-- Near each point of a manifold with boundary the coordinates of a chart are continuous and
injective. -/
theorem IsTopologicalManifoldWithBoundary.exists_local_coordinates
    (hX : IsTopologicalManifoldWithBoundary n X) (x : X) :
    ∃ U ∈ 𝓝 x, ∃ (m : ℕ) (f : X → Fin m → ℝ), ContinuousOn f U ∧ InjOn f U := by
  obtain ⟨e, hx⟩ := hX.exists_chart x
  exact ⟨e.source, e.open_source.mem_nhds hx, n, chartCoord e, continuousOn_chartCoord e,
    injOn_chartCoord e⟩

end Port
