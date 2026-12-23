/-
Cone neighbourhoods: closed balls, charts, connectedness, and the cone over a torus.
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Canon.Lemmas.Topology.ConeQuotient
import Canon.Lemmas.Topology.TorusCone
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.Manifold3.CircleLoop
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Cone neighbourhoods

A cone neighbourhood of a point `p` over a space `X` is a neighbourhood of `p` with a
homeomorphism onto the cone over `X` that carries `p` to the vertex.

* `IsConeNeighborhood.closedBall`: a closed ball of a finite-dimensional normed space is a cone
  neighbourhood of its centre over the unit sphere;
  `IsConeNeighborhood.exists_of_chartedSpace`: so every point of a manifold modelled on the space
  has a cone neighbourhood over the unit sphere.
* `IsConeNeighborhood.image`: cone neighbourhoods are carried along open embeddings.
* `IsConeNeighborhood.isCompact`, `IsConeNeighborhood.isConnected`,
  `IsConeNeighborhood.isPreconnected_diff`: a cone neighbourhood over a compact space is compact,
  a cone neighbourhood is connected, and over a preconnected space it stays preconnected when the
  point is removed.  Hence no point of the real line has a cone neighbourhood over a preconnected
  space (`IsConeNeighborhood.not_real`).
* `IsConeNeighborhood.simplyConnectedSpace_ne`: over a simply connected space, the complement of
  the point in a cone neighbourhood is simply connected.  Hence the vertex of the cone over the
  product of a compact space with the circle has no cone neighbourhood over a simply connected
  space (`IsConeNeighborhood.not_vertex_prod_circle`): a small loop around the circle factor
  would be null-homotopic off the vertex.
* `isPseudoThreeManifold_torusCone`, `isConeSingularPoint_torusCone_iff`: the cone over the
  torus in `ℂ × ℂ` is a pseudo 3-manifold, and its vertex is its only singular point.
-/

open Set Metric Topology unitInterval

namespace IsConeNeighborhood

variable {M : Type*} [TopologicalSpace M] {X : Type*} [TopologicalSpace X] {p : M} {U : Set M}

/-- A neighbourhood with a homeomorphism from the cone that carries the vertex to the point is a
cone neighbourhood. -/
theorem of_homeomorph (hU : U ∈ 𝓝 p) (e : ClosedCone X ≃ₜ U) (x : X)
    (h : (e (Quot.mk _ (x, 0)) : M) = p) : IsConeNeighborhood p U X :=
  ⟨hU, e.symm, x, by
    rw [Homeomorph.symm_apply_eq]
    exact Subtype.ext h.symm⟩

/-- A cone neighbourhood of a point is a neighbourhood of it. -/
theorem mem_nhds (h : IsConeNeighborhood p U X) : U ∈ 𝓝 p :=
  h.1

/-- The image of a cone neighbourhood under an open embedding is a cone neighbourhood of the
image point. -/
theorem image {N : Type*} [TopologicalSpace N] {f : M → N} (hf : IsOpenEmbedding f)
    (h : IsConeNeighborhood p U X) : IsConeNeighborhood (f p) (f '' U) X := by
  obtain ⟨hU, e, x, hx⟩ := h
  refine ⟨hf.image_mem_nhds.2 hU, (hf.isEmbedding.homeomorphImage U).symm.trans e, x, ?_⟩
  rw [Homeomorph.trans_apply, ← hx]
  congr 1
  rw [Homeomorph.symm_apply_eq]
  exact Subtype.ext rfl

/-- A cone neighbourhood is the image of the cone under a continuous map. -/
theorem exists_continuous_range (h : IsConeNeighborhood p U X) :
    ∃ f : ClosedCone X → M, Continuous f ∧ range f = U := by
  obtain ⟨-, e, -, -⟩ := h
  refine ⟨fun q => e.symm q, continuous_subtype_val.comp e.symm.continuous, ?_⟩
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact (e.symm q).2
  · intro hy
    exact ⟨e ⟨y, hy⟩, by simp⟩

/-- A cone neighbourhood over a compact space is compact. -/
theorem isCompact [CompactSpace X] (h : IsConeNeighborhood p U X) : IsCompact U := by
  obtain ⟨f, hf, rfl⟩ := h.exists_continuous_range
  exact isCompact_range hf

/-- A cone neighbourhood is connected. -/
theorem isConnected (h : IsConeNeighborhood p U X) : IsConnected U := by
  refine ⟨⟨p, mem_of_mem_nhds h.mem_nhds⟩, ?_⟩
  obtain ⟨f, hf, rfl⟩ := h.exists_continuous_range
  have := ConeQuotient.preconnectedSpace (X := X)
  exact isPreconnected_range hf

/-- The complement of the point in a cone neighbourhood corresponds to the complement of the
vertex in the cone. -/
theorem ne_iff_height_ne_zero (hU : U ∈ 𝓝 p) {e : U ≃ₜ ClosedCone X} {x : X}
    (hx : e ⟨p, mem_of_mem_nhds hU⟩ = Quot.mk _ (x, 0)) (u : U) :
    u ≠ ⟨p, mem_of_mem_nhds hU⟩ ↔ ConeQuotient.height (e u) ≠ 0 := by
  rw [Ne, Ne, ConeQuotient.height_eq_zero_iff (x := x), ← hx, e.injective.eq_iff]

/-- A cone neighbourhood over a preconnected space stays preconnected when the point is
removed. -/
theorem isPreconnected_diff [PreconnectedSpace X] (h : IsConeNeighborhood p U X) :
    IsPreconnected (U \ {p}) := by
  obtain ⟨hU, e, x, hx⟩ := h
  have himg : U \ {p} = (fun q => (e.symm q : M)) '' {q | ConeQuotient.height q ≠ 0} := by
    ext y
    constructor
    · rintro ⟨hy, hyp⟩
      refine ⟨e ⟨y, hy⟩, ?_, by simp⟩
      exact (ne_iff_height_ne_zero hU hx ⟨y, hy⟩).1 fun h => hyp (congrArg Subtype.val h)
    · rintro ⟨q, hq, rfl⟩
      refine ⟨(e.symm q).2, fun h => ?_⟩
      refine (ne_iff_height_ne_zero hU hx (e.symm q)).2 ?_ (Subtype.ext h)
      rwa [e.apply_symm_apply]
  rw [himg]
  exact ConeQuotient.isPreconnected_height_ne_zero.image _
    (continuous_subtype_val.comp e.symm.continuous).continuousOn

/-- No point of the real line has a cone neighbourhood over a preconnected space: removing the
point disconnects every neighbourhood of it. -/
theorem not_real [PreconnectedSpace X] (p : ℝ) (U : Set ℝ) : ¬IsConeNeighborhood p U X := by
  intro h
  have hc := h.isPreconnected_diff
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h.mem_nhds
  rw [Real.closedBall_eq_Icc] at hball
  have h1 : p - ε ∈ U \ {p} := ⟨hball ⟨le_rfl, by linarith⟩, by simp [hε.ne']⟩
  have h2 : p + ε ∈ U \ {p} := ⟨hball ⟨by linarith, le_rfl⟩, by simp [hε.ne']⟩
  exact (hc.Icc_subset h1 h2 ⟨by linarith, by linarith⟩).2 rfl

section Ball

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] [Nontrivial E]

/-- A closed ball of positive radius is a cone neighbourhood of its centre over the unit
sphere. -/
theorem closedBall (c : E) {r : ℝ} (hr : 0 < r) :
    IsConeNeighborhood c (closedBall c r) (sphere (0 : E) 1) := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  exact ⟨closedBall_mem_nhds c hr, (ConeQuotient.ballHomeo c hr).symm, ⟨x, by simp [hx]⟩,
    ConeQuotient.ballHomeo_symm_center c hr _⟩

/-- Every point of a manifold modelled on `E` has a cone neighbourhood over the unit sphere of
`E`: the preimage of a closed ball under a chart. -/
theorem exists_of_chartedSpace [ChartedSpace E M] (p : M) :
    ∃ U : Set M, IsConeNeighborhood p U (sphere (0 : E) 1) := by
  have hp : p ∈ (chartAt E p).source := mem_chart_source E p
  have ht : (chartAt E p).target ∈ 𝓝 (chartAt E p p) :=
    (chartAt E p).open_target.mem_nhds ((chartAt E p).map_source hp)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 ht
  obtain ⟨hU, e, x, hx⟩ := closedBall (chartAt E p p) hr
  have hsub : Metric.closedBall (chartAt E p p) r ⊆ (chartAt E p).symm.source := hball
  refine ⟨(chartAt E p).symm '' Metric.closedBall (chartAt E p p) r, ?_,
    ((chartAt E p).symm.homeomorphOfImageSubsetSource hsub rfl).symm.trans e, x, ?_⟩
  · have ho : IsOpen ((chartAt E p).symm '' ball (chartAt E p p) r) :=
      (chartAt E p).isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans hball)
    exact Filter.mem_of_superset
      (ho.mem_nhds ⟨chartAt E p p, mem_ball_self hr, (chartAt E p).left_inv hp⟩)
      (image_mono ball_subset_closedBall)
  · rw [Homeomorph.trans_apply, ← hx]
    rfl

end Ball

section SimplyConnected

/-- The complement of the vertex in the cone over a simply connected space is simply
connected. -/
theorem simplyConnectedSpace_height_ne_zero [SimplyConnectedSpace X] :
    SimplyConnectedSpace {q : ClosedCone X // ConeQuotient.height q ≠ 0} := by
  have := ConeQuotient.contractibleSpace_ne_zero
  have : SimplyConnectedSpace (X × {t : I // t ≠ 0}) := SimplyConnectedSpace.prod
  exact (ConeQuotient.puncturedHomeo (X := X)).symm.toHomotopyEquiv.simplyConnectedSpace

/-- Over a simply connected space, the complement of the point in a cone neighbourhood is simply
connected. -/
theorem simplyConnectedSpace_ne [SimplyConnectedSpace X] (h : IsConeNeighborhood p U X) :
    SimplyConnectedSpace {u : U // u ≠ ⟨p, mem_of_mem_nhds h.mem_nhds⟩} := by
  obtain ⟨hU, e, x, hx⟩ := h
  have := simplyConnectedSpace_height_ne_zero (X := X)
  exact (e.subtype (q := fun q => ConeQuotient.height q ≠ 0)
    (ne_iff_height_ne_zero hU hx)).toHomotopyEquiv.simplyConnectedSpace

/-- The vertex of the cone over the product of a compact space with the circle has no cone
neighbourhood over a simply connected space: a loop of small height around the circle factor
lies in the neighbourhood, off the vertex, and is not null-homotopic there. -/
theorem not_vertex_prod_circle {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [SimplyConnectedSpace X] (a : Y × Circle) (U : Set (ClosedCone (Y × Circle))) :
    ¬IsConeNeighborhood (Quot.mk _ (a, 0) : ClosedCone (Y × Circle)) U X := by
  intro h
  have hsc := h.simplyConnectedSpace_ne
  obtain ⟨ε, hε, hsub⟩ := ConeQuotient.exists_height_lt_subset h.mem_nhds
  -- a height below `ε`
  let t₀ : I := ⟨min (ε / 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have ht₀ : 0 < (t₀ : ℝ) := lt_min (by positivity) one_pos
  have ht₀ε : (t₀ : ℝ) < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  -- the radial map to the plane that forgets `Y`
  let F : ClosedCone (Y × Circle) → ℂ := ConeQuotient.radial (fun b : Y × Circle => (b.2 : ℂ)) 0 1
  have hF : Continuous F := ConeQuotient.continuous_radial (by fun_prop) 0 1
  have hnorm : ∀ q, ‖F q‖ = ConeQuotient.height q := fun q => by
    have := ConeQuotient.norm_radial_sub (j := fun b : Y × Circle => (b.2 : ℂ))
      (fun b => Circle.norm_coe b.2) 0 zero_le_one q
    rwa [sub_zero, one_mul] at this
  have hne : ∀ u : {u : U // u ≠ ⟨Quot.mk _ (a, 0), mem_of_mem_nhds h.mem_nhds⟩},
      ‖F (u.1 : ClosedCone (Y × Circle))‖ ≠ 0 := by
    rintro ⟨u, hu⟩
    rw [hnorm]
    intro h0
    exact hu (Subtype.ext (ConeQuotient.height_eq_zero_iff.1 h0))
  let ρ : C({u : U // u ≠ ⟨Quot.mk _ (a, 0), mem_of_mem_nhds h.mem_nhds⟩}, Circle) :=
    ⟨fun u => ⟨(‖F (u.1 : ClosedCone (Y × Circle))‖⁻¹ : ℝ) • F (u.1 : ClosedCone (Y × Circle)),
        mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne u)])⟩,
      Continuous.subtype_mk (Continuous.smul
        (Continuous.inv₀ (continuous_norm.comp
          (hF.comp (continuous_subtype_val.comp continuous_subtype_val))) hne)
        (hF.comp (continuous_subtype_val.comp continuous_subtype_val))) _⟩
  -- the loop
  let γ : I → {u : U // u ≠ ⟨Quot.mk _ (a, 0), mem_of_mem_nhds h.mem_nhds⟩} := fun s =>
    ⟨⟨Quot.mk _ ((a.1, Circle.exp (2 * Real.pi * s)), t₀), hsub ht₀ε⟩, fun h0 => by
      have := congrArg (fun u : U => ConeQuotient.height (u : ClosedCone (Y × Circle))) h0
      simp only [ConeQuotient.height_mk] at this
      exact ht₀.ne' (by simpa using this)⟩
  have hγ : Continuous γ :=
    Continuous.subtype_mk (Continuous.subtype_mk (continuous_quot_mk.comp (by fun_prop)) _) _
  let π : Path (γ 0) (γ 0) :=
    { toFun := γ
      continuous_toFun := hγ
      source' := rfl
      target' := by
        apply Subtype.ext
        apply Subtype.ext
        simp [γ] }
  refine Path.not_homotopic_refl_of_circle_exp π ρ (fun s => ?_)
    (SimplyConnectedSpace.paths_homotopic _ _)
  apply Subtype.ext
  change ((‖F (Quot.mk _ ((a.1, Circle.exp (2 * Real.pi * s)), t₀))‖⁻¹ : ℝ) •
    F (Quot.mk _ ((a.1, Circle.exp (2 * Real.pi * s)), t₀)) : ℂ) = _
  rw [hnorm, ConeQuotient.height_mk]
  simp only [F, ConeQuotient.radial_mk, zero_add, one_mul]
  rw [smul_smul, inv_mul_cancel₀ ht₀.ne', one_smul]

end SimplyConnected

end IsConeNeighborhood

section Pseudo

variable {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]

/-- The unit sphere of `ℝ³` is connected. -/
theorem connectedSpace_sphere_three :
    ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- A space in which every point has a cone neighbourhood over the unit sphere of `ℝ³` is a
pseudo 3-manifold: the 2-sphere is a closed connected surface. -/
theorem IsPseudoThreeManifold.of_forall_exists_sphere
    (h : ∀ p : M, ∃ U : Set M, IsConeNeighborhood p U (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    IsPseudoThreeManifold M := fun p =>
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  ⟨sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, inferInstance, inferInstance, inferInstance,
    inferInstance, connectedSpace_sphere_three, h p⟩

/-- A 3-manifold, that is a space with charts into `ℝ³`, is a pseudo 3-manifold. -/
theorem IsPseudoThreeManifold.of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    IsPseudoThreeManifold M :=
  IsPseudoThreeManifold.of_forall_exists_sphere fun p => IsConeNeighborhood.exists_of_chartedSpace p

/-- A 3-manifold has no singular point. -/
theorem not_isConeSingularPoint_of_chartedSpace [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (p : M) : ¬IsConeSingularPoint p := fun h =>
  h (IsConeNeighborhood.exists_of_chartedSpace p)

/-- A space homeomorphic to a pseudo 3-manifold is a pseudo 3-manifold. -/
theorem IsPseudoThreeManifold.of_homeomorph (hM : IsPseudoThreeManifold M) (f : M ≃ₜ N) :
    IsPseudoThreeManifold N := fun q => by
  obtain ⟨S, tS, cS, h1, h2, h3, U, hU⟩ := hM (f.symm q)
  refine ⟨S, tS, cS, h1, h2, h3, f '' U, ?_⟩
  have := hU.image f.isOpenEmbedding
  rwa [f.apply_symm_apply] at this

/-- Homeomorphisms preserve singular points. -/
theorem isConeSingularPoint_homeomorph_iff (f : M ≃ₜ N) (p : M) :
    IsConeSingularPoint (f p) ↔ IsConeSingularPoint p := by
  unfold IsConeSingularPoint
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨U, hU⟩
    have := hU.image f.symm.isOpenEmbedding
    rw [f.symm_apply_apply] at this
    exact ⟨_, this⟩
  · rintro ⟨U, hU⟩
    exact ⟨_, hU.image f.isOpenEmbedding⟩

/-- Every point of a pseudo 3-manifold has a compact connected neighbourhood that stays
preconnected when the point is removed. -/
theorem IsPseudoThreeManifold.exists_nhds (hM : IsPseudoThreeManifold M) (p : M) :
    ∃ U ∈ 𝓝 p, IsCompact U ∧ IsConnected U ∧ IsPreconnected (U \ {p}) := by
  obtain ⟨S, tS, cS, h1, h2, h3, U, hU⟩ := hM p
  exact ⟨U, hU.mem_nhds, hU.isCompact, hU.isConnected, hU.isPreconnected_diff⟩

/-- The real line is not a pseudo 3-manifold. -/
theorem not_isPseudoThreeManifold_real : ¬IsPseudoThreeManifold ℝ := fun h => by
  obtain ⟨S, tS, cS, h1, h2, h3, U, hU⟩ := h 0
  exact IsConeNeighborhood.not_real 0 U hU

/-- No point of the real line has a cone neighbourhood over the 2-sphere. -/
theorem isConeSingularPoint_real (p : ℝ) : IsConeSingularPoint p := by
  rintro ⟨U, hU⟩
  have := connectedSpace_sphere_three
  exact IsConeNeighborhood.not_real p U hU

/-- The vertex of the cone over the product of a compact space with the circle, for instance
over the torus, is a singular point. -/
theorem isConeSingularPoint_vertex_prod_circle {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (a : Y × Circle) : IsConeSingularPoint (Quot.mk _ (a, 0) : ClosedCone (Y × Circle)) := by
  rintro ⟨U, hU⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact IsConeNeighborhood.not_vertex_prod_circle a U hU

/-- The cone over the torus, the set of the pairs of complex numbers of equal norm, is a pseudo
3-manifold: the part of the cone within a radius is a cone neighbourhood of the vertex over the
torus, and away from the vertex the cone is the product of the torus with a line, a
3-manifold. -/
theorem isPseudoThreeManifold_torusCone : IsPseudoThreeManifold ConeQuotient.torusCone := by
  intro p
  by_cases hp : p = ConeQuotient.torusConeVertex
  · subst hp
    exact ⟨Circle × Circle, inferInstance, ConeQuotient.chartedSpaceTorus, inferInstance,
      inferInstance, inferInstance, ConeQuotient.torusConeBall 1,
      IsConeNeighborhood.of_homeomorph (ConeQuotient.torusConeBall_mem_nhds one_pos)
        (ConeQuotient.torusConeHomeo one_pos) (1, 1)
        (ConeQuotient.torusConeHomeo_vertex one_pos _)⟩
  · obtain ⟨a, rfl⟩ := ConeQuotient.exists_torusConePolar_eq hp
    let _ := ConeQuotient.chartedSpaceTorusProdReal
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    obtain ⟨U, hU⟩ := IsConeNeighborhood.exists_of_chartedSpace (E := EuclideanSpace ℝ (Fin 3)) a
    have hV := hU.image ConeQuotient.isOpenEmbedding_torusConePolar
    exact ⟨sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, inferInstance, inferInstance, inferInstance,
      inferInstance, connectedSpace_sphere_three, _, hV⟩

/-- The vertex of the cone over the torus is a singular point: a small loop around one circle of
the torus is not null-homotopic off the vertex. -/
theorem isConeSingularPoint_torusConeVertex :
    IsConeSingularPoint ConeQuotient.torusConeVertex := by
  rintro ⟨U, hU, e, x, hx⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  exact ConeQuotient.not_homeomorph_torusConeVertex hU e x hx

/-- The vertex is the only singular point of the cone over the torus. -/
theorem isConeSingularPoint_torusCone_iff (p : ConeQuotient.torusCone) :
    IsConeSingularPoint p ↔ p = ConeQuotient.torusConeVertex := by
  refine ⟨fun h => ?_, fun h => h ▸ isConeSingularPoint_torusConeVertex⟩
  by_contra hp
  obtain ⟨a, rfl⟩ := ConeQuotient.exists_torusConePolar_eq hp
  let _ := ConeQuotient.chartedSpaceTorusProdReal
  obtain ⟨U, hU⟩ := IsConeNeighborhood.exists_of_chartedSpace (E := EuclideanSpace ℝ (Fin 3)) a
  have hV := hU.image ConeQuotient.isOpenEmbedding_torusConePolar
  exact h ⟨_, hV⟩

end Pseudo
