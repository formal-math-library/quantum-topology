import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelChart

/-!
# The topology of smooth two-sided surfaces

A smooth two-sided surface is a topological surface whose boundary is its intersection with the
boundary of the manifold. In a compact manifold it has finitely many components, each of which is
again such a surface.

## Main results

* `IsSmoothTwoSidedSurface.isTopologicalManifoldWithBoundary`: the surface is a 2-manifold.
* `IsSmoothTwoSidedSurface.boundary_eq`: its boundary is where it meets that of the manifold.
* `IsSmoothTwoSidedSurface.component`: its components are smooth two-sided surfaces.
* `IsSmoothTwoSidedSurface.finite_components`: there are finitely many of them.
-/

open Set
open scoped Manifold ContDiff Topology

namespace Canon

noncomputable section

/-- The first two coordinates of a point of the half-space. -/
def planeCoordinates (q : EuclideanHalfSpace 3) : EuclideanHalfSpace 2 :=
  ⟨!₂[q.val 0, q.val 1], by simpa using q.2⟩

/-- The point of the half-space over a point of the half-plane. -/
def levelInclusion (w : EuclideanHalfSpace 2) : EuclideanHalfSpace 3 :=
  ⟨!₂[w.val 0, w.val 1, 0], by simpa using w.2⟩

/-- Taking the first two coordinates is continuous. -/
theorem continuous_planeCoordinates : Continuous planeCoordinates := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The inclusion of the half-plane is continuous. -/
theorem continuous_levelInclusion : Continuous levelInclusion := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The coordinates of a point over the half-plane are that point. -/
theorem planeCoordinates_levelInclusion (w : EuclideanHalfSpace 2) :
    planeCoordinates (levelInclusion w) = w := by
  refine Subtype.ext ?_
  ext i; fin_cases i <;> simp [planeCoordinates, levelInclusion]

/-- A point of the plane is the point over its coordinates. -/
theorem levelInclusion_planeCoordinates {q : EuclideanHalfSpace 3} (hq : q.val 2 = 0) :
    levelInclusion (planeCoordinates q) = q := by
  refine Subtype.ext ?_
  ext i; fin_cases i <;> simp [planeCoordinates, levelInclusion, hq]

variable {M : Type*} [TopologicalSpace M]

/-- A chart of the ambient space that flattens a subset gives a chart of the subset. -/
theorem exists_halfPlaneChart {S : Set M} (s₀ : S)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace 3))
    (he : ∀ y ∈ e.source, y ∈ S ↔ (e y).val 2 = 0) :
    ∃ c : OpenPartialHomeomorph S (EuclideanHalfSpace 2),
      c.source = Subtype.val ⁻¹' e.source ∧ ∀ y ∈ c.source, c y = planeCoordinates (e y.val) := by
  classical
  have hT : ∀ w, levelInclusion w ∈ e.target → e.symm (levelInclusion w) ∈ S := fun w hw =>
    (he _ (e.map_target hw)).2 (by rw [e.right_inv hw]; simp [levelInclusion])
  refine ⟨{ toFun := fun y => planeCoordinates (e y.val)
            invFun := fun w =>
              if h : levelInclusion w ∈ e.target then ⟨e.symm (levelInclusion w), hT w h⟩ else s₀
            source := Subtype.val ⁻¹' e.source
            target := levelInclusion ⁻¹' e.target
            map_source' := fun y hy => by
              rw [mem_preimage, levelInclusion_planeCoordinates ((he _ hy).1 y.2)]
              exact e.map_source hy
            map_target' := fun w hw => by
              rw [mem_preimage, dif_pos (show levelInclusion w ∈ e.target from hw)]
              exact e.map_target hw
            left_inv' := fun y hy => by
              have h := levelInclusion_planeCoordinates ((he _ hy).1 y.2)
              rw [dif_pos (h.symm ▸ e.map_source hy)]
              exact Subtype.ext (by simp [h, e.left_inv hy])
            right_inv' := fun w hw => by
              rw [dif_pos (show levelInclusion w ∈ e.target from hw)]
              show planeCoordinates (e (e.symm (levelInclusion w))) = w
              rw [e.right_inv hw, planeCoordinates_levelInclusion]
            open_source := e.open_source.preimage continuous_subtype_val
            open_target := e.open_target.preimage continuous_levelInclusion
            continuousOn_toFun := continuous_planeCoordinates.comp_continuousOn
              (e.continuousOn.comp continuous_subtype_val.continuousOn fun y hy => hy)
            continuousOn_invFun := by
              refine continuousOn_iff_continuous_domRestrict.2 ?_
              refine (Continuous.subtype_mk (p := fun z => z ∈ S) ?_
                fun w => hT w.1 w.2).congr fun w => ?_
              · exact e.symm.continuousOn.comp_continuous
                  (continuous_levelInclusion.comp continuous_subtype_val) fun w => w.2
              · simp only [domRestrict_apply]
                rw [dif_pos (show levelInclusion w.1 ∈ e.target from w.2)] },
    rfl, fun y _ => rfl⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {S : Set M}

/-- Around each of its points a smooth two-sided surface has a chart in the half-plane which sends
exactly the boundary points of the manifold to the line. -/
theorem IsSmoothTwoSidedSurface.exists_surfaceChart (hS : IsSmoothTwoSidedSurface S) (x : S) :
    ∃ c : OpenPartialHomeomorph S (EuclideanHalfSpace 2), x ∈ c.source ∧
      ∀ y ∈ c.source, (c y).val 0 = 0 ↔ y.val ∈ (𝓡∂ 3).boundary M := by
  obtain ⟨e, -, hxe, he⟩ := hS.exists_chart x.2
  obtain ⟨c, hcs, hc⟩ := exists_halfPlaneChart x e he
  refine ⟨c, hcs ▸ hxe, fun y hy => ?_⟩
  rw [hc y hy, mem_boundary_iff_chart_zero e (hcs ▸ hy : y ∈ Subtype.val ⁻¹' e.source)]
  simp [planeCoordinates]

/-- A smooth two-sided surface is a topological surface. -/
theorem IsSmoothTwoSidedSurface.isTopologicalManifoldWithBoundary [T2Space M]
    [SecondCountableTopology M] (hS : IsSmoothTwoSidedSurface S) :
    IsTopologicalManifoldWithBoundary 2 S :=
  ⟨inferInstance, inferInstance, fun x =>
    let ⟨c, hc, _⟩ := hS.exists_surfaceChart x
    ⟨c, hc⟩⟩

/-- The boundary of a smooth two-sided surface is where it meets the boundary of the manifold. -/
theorem IsSmoothTwoSidedSurface.mem_boundary_iff (hS : IsSmoothTwoSidedSurface S) (x : S) :
    x ∈ manifoldBoundary 2 S ↔ x.val ∈ manifoldBoundary 3 M := by
  obtain ⟨c, hc, hcb⟩ := hS.exists_surfaceChart x
  rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff c hc, mem_manifoldBoundary_halfSpace_iff,
    hcb x hc, manifoldBoundary_eq_boundary]

/-- The boundary of a smooth two-sided surface is its intersection with that of the manifold. -/
theorem IsSmoothTwoSidedSurface.boundary_eq (hS : IsSmoothTwoSidedSurface S) :
    Subtype.val '' manifoldBoundary 2 S = S ∩ manifoldBoundary 3 M := by
  ext x
  refine ⟨?_, fun ⟨hx, hb⟩ => ⟨⟨x, hx⟩, (hS.mem_boundary_iff _).2 hb, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact ⟨y.2, (hS.mem_boundary_iff _).1 hy⟩

/-- A part of a smooth two-sided surface that is closed with closed rest is one too. -/
theorem IsSmoothTwoSidedSurface.of_isClosed (hS : IsSmoothTwoSidedSurface S) {T : Set M}
    (hTS : T ⊆ S) (hT : IsClosed T) (hST : IsClosed (S \ T)) : IsSmoothTwoSidedSurface T := by
  obtain ⟨-, U, f, hU, hf, rfl, hreg⟩ := hS
  refine ⟨hT, U \ ({x ∈ U | f x = 0} \ T), f, hU.sdiff hST, hf.mono sdiff_subset, ?_,
    fun x hx => hreg x (hTS hx)⟩
  ext x
  refine ⟨fun hx => ⟨⟨(hTS hx).1, fun h => h.2 hx⟩, (hTS hx).2⟩, fun ⟨⟨hxU, hx⟩, hfx⟩ => ?_⟩
  by_contra hxT
  exact hx ⟨⟨hxU, hfx⟩, hxT⟩

/-- The surface is locally connected. -/
theorem IsSmoothTwoSidedSurface.locallyConnectedSpace (hS : IsSmoothTwoSidedSurface S) :
    LocallyConnectedSpace S := by
  choose c hc _ using fun x : S => hS.exists_surfaceChart x
  let _ : ChartedSpace (EuclideanHalfSpace 2) S :=
    { atlas := range c
      chartAt := c
      mem_chart_source := hc
      chart_mem_atlas := fun x => ⟨x, rfl⟩ }
  exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S

/-- A component of a smooth two-sided surface is closed, and so is the rest of the surface. -/
theorem IsSmoothTwoSidedSurface.isClosed_component (hS : IsSmoothTwoSidedSurface S) (x : M) :
    IsClosed (connectedComponentIn S x) ∧ IsClosed (S \ connectedComponentIn S x) := by
  by_cases hx : x ∈ S
  swap
  · rw [connectedComponentIn_eq_empty hx]
    exact ⟨isClosed_empty, by simpa using hS.1⟩
  have := hS.locallyConnectedSpace
  rw [connectedComponentIn_eq_image hx]
  refine ⟨hS.1.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent, ?_⟩
  have h : IsClosed ((connectedComponent (⟨x, hx⟩ : S))ᶜ) :=
    isOpen_connectedComponent.isClosed_compl
  convert hS.1.isClosedEmbedding_subtypeVal.isClosedMap _ h using 1
  ext y
  refine ⟨fun ⟨hyS, hy⟩ => ⟨⟨y, hyS⟩, fun h => hy ⟨_, h, rfl⟩, rfl⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  exact ⟨z.2, fun ⟨w, hw, hwz⟩ => hz (Subtype.ext hwz ▸ hw)⟩

/-- Each component of a smooth two-sided surface is a smooth two-sided surface. -/
theorem IsSmoothTwoSidedSurface.component (hS : IsSmoothTwoSidedSurface S) (x : M) :
    IsSmoothTwoSidedSurface (connectedComponentIn S x) :=
  hS.of_isClosed (connectedComponentIn_subset S x) (hS.isClosed_component x).1
    (hS.isClosed_component x).2

/-- A smooth two-sided surface in a compact manifold has finitely many components. -/
theorem IsSmoothTwoSidedSurface.finite_components [CompactSpace M]
    (hS : IsSmoothTwoSidedSurface S) : (connectedComponentIn S '' S).Finite := by
  have := hS.locallyConnectedSpace
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.1.isCompact
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y : S => connectedComponent y)
    (fun _ => isOpen_connectedComponent) fun y _ => mem_iUnion.2 ⟨y, mem_connectedComponent⟩
  refine (t.finite_toSet.image fun y : S => connectedComponentIn S y.val).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ (⟨x, hx⟩ : S)))
  refine ⟨y, hy, ?_⟩
  dsimp only
  rw [connectedComponentIn_eq_image hx, connectedComponentIn_eq_image y.2,
    connectedComponent_eq hxy]

end

end Canon
