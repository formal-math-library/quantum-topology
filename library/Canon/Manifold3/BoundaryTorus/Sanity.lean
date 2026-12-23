/-
Tests for torus boundary components.
-/
import Canon.Manifold3.BoundaryTorus
import Canon.Manifold3.BoundaryTori.Sanity
import Canon.Manifold3.DehnFilling.Sanity
import Canon.Manifold.Models.ClosedBall
import Canon.Lemmas.Topology.NotHomeomorph

/-!
# Tests for torus boundary components

* Example: the boundary of the solid torus `D² × S¹` is a boundary torus.
* Properties: a boundary torus lies in the boundary and is compact, connected and nonempty; two
  boundary tori are equal or disjoint, so that no proper subset of a boundary torus is one; a
  homeomorphism that maps the boundary onto the boundary carries boundary tori to boundary tori.
* Link with `Manifold3.BoundaryTori`: each of its tori is a boundary torus, and a Hausdorff
  manifold has `k` boundary tori in that sense exactly when its boundary is the union of `k`
  different boundary tori.
* Non-examples: a manifold with empty boundary, such as the 3-sphere and the 3-torus, has no
  boundary torus, although the 3-torus contains tori; the closed 3-ball has none, its boundary
  being a sphere, and the half-space has none, its boundary being a plane; the whole boundary of
  a manifold with two boundary tori is not one.
* Link with `Manifold3.IsDehnFilling`: a subset along which a Dehn filling attaches a solid
  torus is a boundary torus, and attaching a solid torus along the boundary torus of the solid
  torus gives `S² × S¹`.
-/

namespace Manifold3

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {T T' : Set M}
  {k : ℕ}

/-- A boundary torus lies in the boundary. -/
theorem IsBoundaryTorus.subset_boundary (h : IsBoundaryTorus M T) :
    T ⊆ (𝓡∂ 3).boundary M := by
  obtain ⟨⟨x, -, rfl⟩, -⟩ := h
  exact connectedComponentIn_subset _ _

/-- A boundary torus is compact. -/
theorem IsBoundaryTorus.isCompact (h : IsBoundaryTorus M T) : IsCompact T := by
  obtain ⟨-, ⟨e⟩⟩ := h
  have : CompactSpace T := e.symm.compactSpace
  exact isCompact_iff_compactSpace.2 this

/-- A boundary torus is connected, and in particular nonempty. -/
theorem IsBoundaryTorus.isConnected (h : IsBoundaryTorus M T) : IsConnected T := by
  obtain ⟨-, ⟨e⟩⟩ := h
  have : ConnectedSpace T := e.symm.surjective.connectedSpace e.symm.continuous
  exact isConnected_iff_connectedSpace.2 this

/-- Two boundary tori are equal or disjoint. -/
theorem IsBoundaryTorus.eq_or_disjoint (h : IsBoundaryTorus M T) (h' : IsBoundaryTorus M T') :
    T = T' ∨ Disjoint T T' := by
  obtain ⟨⟨x, -, rfl⟩, -⟩ := h
  obtain ⟨⟨y, -, rfl⟩, -⟩ := h'
  by_cases hd : Disjoint (connectedComponentIn ((𝓡∂ 3).boundary M) x)
      (connectedComponentIn ((𝓡∂ 3).boundary M) y)
  · exact Or.inr hd
  · obtain ⟨z, hzx, hzy⟩ := Set.not_disjoint_iff.1 hd
    exact Or.inl ((connectedComponentIn_eq hzx).trans (connectedComponentIn_eq hzy).symm)

/-- A proper subset of a boundary torus is not a boundary torus. -/
theorem IsBoundaryTorus.not_of_ssubset (h : IsBoundaryTorus M T) (hss : T' ⊂ T) :
    ¬ IsBoundaryTorus M T' := by
  intro h'
  rcases h'.eq_or_disjoint h with he | hd
  · exact hss.ne he
  · obtain ⟨x, hx⟩ := h'.isConnected.nonempty
    exact Set.disjoint_left.1 hd hx (hss.subset hx)

/-- A homeomorphism that maps the boundary onto the boundary carries boundary tori to boundary
tori. -/
theorem IsBoundaryTorus.image {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] (h : IsBoundaryTorus M T) (e : M ≃ₜ N)
    (he : e '' (𝓡∂ 3).boundary M = (𝓡∂ 3).boundary N) : IsBoundaryTorus N (e '' T) := by
  obtain ⟨⟨x, hx, rfl⟩, ⟨g⟩⟩ := h
  refine ⟨⟨e x, he ▸ Set.mem_image_of_mem e hx, ?_⟩, ⟨(e.image _).symm.trans g⟩⟩
  rw [e.image_connectedComponentIn hx, he]

/-- Each torus of the boundary tori `Manifold3.BoundaryTori` of a Hausdorff manifold is a
boundary torus. -/
theorem BoundaryTori.isBoundaryTorus_range [T2Space M] (T : BoundaryTori M k) (i : Fin k) :
    IsBoundaryTorus M (Set.range (T.torus i)) := by
  have hsub : Set.range (T.torus i) ⊆ (𝓡∂ 3).boundary M := by
    rw [← T.iUnion_range]
    exact Set.subset_iUnion (fun i => Set.range (T.torus i)) i
  refine ⟨⟨T.torus i (1, 1), hsub (Set.mem_range_self _), ?_⟩, ?_⟩
  · refine Set.Subset.antisymm ?_ ?_
    · exact (isPreconnected_range_torus (T.isEmbedding i).continuous).subset_connectedComponentIn
        (Set.mem_range_self _) hsub
    · have hx : T.torus i (1, 1) ∈ connectedComponentIn ((𝓡∂ 3).boundary M) (T.torus i (1, 1)) :=
        mem_connectedComponentIn (hsub (Set.mem_range_self _))
      obtain ⟨j, hj⟩ := exists_subset_of_subset_iUnion_of_isClosed
        isPreconnected_connectedComponentIn ⟨_, hx⟩
        (fun j => isClosed_range_torus (T.isEmbedding j).continuous) T.disjoint
        ((connectedComponentIn_subset _ _).trans T.iUnion_range.symm.subset)
      have hij : j = i := by
        by_contra hne
        exact Set.disjoint_left.1 (T.disjoint hne) (hj hx) (Set.mem_range_self _)
      exact hij ▸ hj
  · exact ⟨((T.isEmbedding i).toHomeomorph).symm⟩

/-- A Hausdorff manifold has `k` boundary tori in the sense of `Manifold3.BoundaryTori` exactly
when its boundary is the union of `k` different boundary tori. -/
theorem nonempty_boundaryTori_iff_exists_isBoundaryTorus [T2Space M] :
    Nonempty (BoundaryTori M k) ↔ ∃ T : Fin k → Set M, (∀ i, IsBoundaryTorus M (T i)) ∧
      Function.Injective T ∧ ⋃ i, T i = (𝓡∂ 3).boundary M := by
  constructor
  · rintro ⟨T⟩
    refine ⟨fun i => Set.range (T.torus i), T.isBoundaryTorus_range, fun i j hij => ?_,
      T.iUnion_range⟩
    by_contra hne
    have hd := T.disjoint hne
    rw [Function.onFun, show Set.range (T.torus i) = Set.range (T.torus j) from hij] at hd
    exact Set.disjoint_left.1 hd (Set.mem_range_self (1, 1)) (Set.mem_range_self (1, 1))
  · rintro ⟨T, hT, hinj, hU⟩
    have e : ∀ i, T i ≃ₜ Circle × Circle := fun i => (hT i).2.some
    refine ⟨⟨fun i p => ((e i).symm p : M), fun i =>
      Topology.IsEmbedding.subtypeVal.comp (e i).symm.isEmbedding, ?_, ?_⟩⟩
    · have hr : ∀ i, Set.range (fun p => ((e i).symm p : M)) = T i := fun i => by
        rw [Set.range_comp' , (e i).symm.surjective.range_eq, Set.image_univ, Subtype.range_coe]
      intro i j hij
      rw [Function.onFun, hr, hr]
      exact ((hT i).eq_or_disjoint (hT j)).resolve_left fun h => hij (hinj h)
    · have hr : ∀ i, Set.range (fun p => ((e i).symm p : M)) = T i := fun i => by
        rw [Set.range_comp' , (e i).symm.surjective.range_eq, Set.image_univ, Subtype.range_coe]
      simp only [hr]
      exact hU

/-- The boundary `∂D² × S¹` of the solid torus `D² × S¹` is a boundary torus. -/
theorem isBoundaryTorus_boundary_solidTorus :
    IsBoundaryTorus SolidTorus ((𝓡∂ 3).boundary SolidTorus) := by
  obtain ⟨T, -⟩ := exists_boundaryTori_solidTorus
  have h := T.isBoundaryTorus_range 0
  have hr : Set.range (T.torus 0) = (𝓡∂ 3).boundary SolidTorus := by
    rw [← T.iUnion_range]
    exact (iSup_unique fun i : Fin 1 => Set.range (T.torus i)).symm
  rwa [hr] at h

/-- The whole boundary of a Hausdorff manifold with at least two boundary tori in the sense of
`Manifold3.BoundaryTori` is not a boundary torus. -/
theorem BoundaryTori.not_isBoundaryTorus_boundary [T2Space M] (T : BoundaryTori M k)
    (hk : 2 ≤ k) : ¬ IsBoundaryTorus M ((𝓡∂ 3).boundary M) := by
  intro h
  have hsub : ∀ i, Set.range (T.torus i) ⊆ (𝓡∂ 3).boundary M := fun i => by
    rw [← T.iUnion_range]
    exact Set.subset_iUnion (fun i => Set.range (T.torus i)) i
  refine h.not_of_ssubset ⟨hsub ⟨0, by omega⟩, fun hsup => ?_⟩
    (T.isBoundaryTorus_range ⟨0, by omega⟩)
  have hne : (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  exact Set.disjoint_left.1 (T.disjoint hne) (Set.mem_range_self (1, 1))
    (hsup (hsub _ (Set.mem_range_self (1, 1))))

/-- Some 3-manifold with boundary, the thickened torus `S¹ × (S¹ × [0, 1])`, has two different
boundary tori, and its whole boundary is not a boundary torus. -/
theorem exists_isBoundaryTorus_ne :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanHalfSpace 3) M)
      (T₀ T₁ : Set M), IsBoundaryTorus M T₀ ∧ IsBoundaryTorus M T₁ ∧ T₀ ≠ T₁ ∧
        ¬ IsBoundaryTorus M ((𝓡∂ 3).boundary M) := by
  obtain ⟨T⟩ := nonempty_boundaryTori_thickenedTorus
  refine ⟨_, inferInstance, inferInstance, Set.range (T.torus 0), Set.range (T.torus 1),
    T.isBoundaryTorus_range 0, T.isBoundaryTorus_range 1, fun h => ?_,
    T.not_isBoundaryTorus_boundary le_rfl⟩
  have hd := T.disjoint (show (0 : Fin 2) ≠ 1 by decide)
  rw [Function.onFun, h] at hd
  exact Set.disjoint_left.1 hd (Set.mem_range_self (1, 1)) (Set.mem_range_self (1, 1))

/-- A manifold with empty boundary has no boundary torus. -/
theorem not_isBoundaryTorus_of_boundary_eq_empty (h : (𝓡∂ 3).boundary M = ∅) :
    ¬ IsBoundaryTorus M T := by
  intro hT
  obtain ⟨x, hx⟩ := hT.isConnected.nonempty
  have := hT.subset_boundary hx
  rw [h] at this
  exact this

/-- The empty set is not a boundary torus. -/
theorem not_isBoundaryTorus_empty : ¬ IsBoundaryTorus M (∅ : Set M) := fun h =>
  Set.not_nonempty_empty h.isConnected.nonempty

/-- The 3-sphere has no boundary torus. -/
theorem not_isBoundaryTorus_threeSphere (T : Set ThreeSphere) : ¬ IsBoundaryTorus ThreeSphere T :=
  not_isBoundaryTorus_of_boundary_eq_empty ThreeSphere.boundary_eq_empty

/-- The torus `S¹ × S¹ × {1}` in the 3-torus is homeomorphic to `S¹ × S¹`, but it is not a
boundary torus: the 3-torus has no boundary. -/
theorem not_isBoundaryTorus_threeTorus_slice :
    Nonempty ({p : ThreeTorus | (ThreeTorus.toProd p).2 = 1} ≃ₜ Circle × Circle) ∧
      ¬ IsBoundaryTorus ThreeTorus {p : ThreeTorus | (ThreeTorus.toProd p).2 = 1} := by
  refine ⟨⟨⟨⟨fun p => (ThreeTorus.toProd p.1).1,
    fun q => ⟨ThreeTorus.toProd.symm (q, 1), by simp⟩, fun p => ?_, fun q => by simp⟩,
    by fun_prop, by fun_prop⟩⟩,
    not_isBoundaryTorus_of_boundary_eq_empty ThreeTorus.boundary_eq_empty⟩
  apply Subtype.ext
  have h2 : (ThreeTorus.toProd p.1).2 = 1 := p.2
  have h3 : ((ThreeTorus.toProd p.1).1, (1 : Circle)) = ThreeTorus.toProd p.1 :=
    Prod.ext rfl h2.symm
  exact (congrArg ThreeTorus.toProd.symm h3).trans (ThreeTorus.toProd.symm_apply_apply p.1)

/-- The boundary plane of the half-space of dimension three is preconnected. -/
theorem isPreconnected_boundary_halfSpace :
    IsPreconnected ((𝓡∂ 3).boundary (EuclideanHalfSpace 3)) := by
  have hc : Continuous fun p : ℝ × ℝ => planePoint p.1 p.2 := by
    refine Continuous.subtype_mk ?_ _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  have hr : Set.range (fun p : ℝ × ℝ => planePoint p.1 p.2) =
      (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun p => planePoint_mem_boundary _ _) ?_
    rw [boundary_euclideanHalfSpace_three]
    intro x hx
    refine ⟨(x.val 1, x.val 2), ?_⟩
    apply Subtype.ext
    ext i
    fin_cases i
    · exact hx.symm
    · simp [planePoint]
    · simp [planePoint]
  rw [← hr]
  exact (isConnected_range hc).isPreconnected

/-- The half-space of dimension three has no boundary torus: its only boundary component is a
plane, which is not compact. -/
theorem not_isBoundaryTorus_halfSpace (T : Set (EuclideanHalfSpace 3)) :
    ¬ IsBoundaryTorus (EuclideanHalfSpace 3) T := by
  intro h
  have hc := h.isCompact
  obtain ⟨⟨x, hx, rfl⟩, -⟩ := h
  rw [isPreconnected_boundary_halfSpace.connectedComponentIn hx] at hc
  exact not_isCompact_boundary_halfSpace hc

/-- The closed 3-ball has no boundary torus: its only boundary component is the 2-sphere, which
is not homeomorphic to the torus. -/
theorem not_isBoundaryTorus_closedBall (T : Set (Manifold.ClosedBall 3)) :
    ¬ IsBoundaryTorus (Manifold.ClosedBall 3) T := by
  rintro ⟨⟨x, hx, rfl⟩, ⟨e⟩⟩
  let f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Manifold.ClosedBall 3 := fun p =>
    ⟨p.1, Metric.sphere_subset_closedBall p.2⟩
  have hf : Continuous f := Continuous.subtype_mk continuous_subtype_val _
  have hfi : Function.Injective f := fun p q h => Subtype.ext (Subtype.mk.inj h)
  have hr : Set.range f = (𝓡∂ 3).boundary (Manifold.ClosedBall 3) := by
    rw [Manifold.ClosedBall.boundary_eq]
    ext y
    constructor
    · rintro ⟨p, rfl⟩
      exact mem_sphere_zero_iff_norm.1 p.2
    · intro hy
      exact ⟨⟨y.val, mem_sphere_zero_iff_norm.2 hy⟩, rfl⟩
  have : ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    CircleSphere.connectedSpace_sphere
  have hpre : IsPreconnected ((𝓡∂ 3).boundary (Manifold.ClosedBall 3)) := by
    rw [← hr]
    exact (isConnected_range hf).isPreconnected
  rw [hpre.connectedComponentIn hx, ← hr] at e
  exact (Circle.isEmpty_homeomorph_prod_sphere Circle).false
    (e.symm.trans (hf.isClosedEmbedding hfi).isEmbedding.toHomeomorph.symm)

/-- A subset along which a Dehn filling attaches a solid torus is a boundary torus: it is a
component of the boundary, and it is a torus. -/
theorem IsDehnFilling.isBoundaryTorus {ι : Type*} [Finite ι] {T : ι → Set M} {c : ι → Circle → M}
    {X : Type*} [TopologicalSpace X] (h : IsDehnFilling M T c X) (i : ι) :
    IsBoundaryTorus M (T i) := by
  obtain ⟨x, hx, hT⟩ := h.exists_eq_component i
  rw [TopManifold.boundary_eq_modelBoundary] at hx hT
  exact ⟨⟨x, hx, hT⟩, h.nonempty_homeomorph_torus i⟩

/-- The boundary of the solid torus is a boundary torus along which a Dehn filling attaches a
second solid torus: with meridian the boundary of the meridian disc, the filling is
`S² × S¹`. -/
theorem exists_isDehnFilling_boundary_solidTorus :
    IsBoundaryTorus SolidTorus ((𝓡∂ 3).boundary SolidTorus) ∧
      ∃ c : Circle → SolidTorus,
        IsDehnFilling SolidTorus (fun _ : Unit => (𝓡∂ 3).boundary SolidTorus) (fun _ => c)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Circle) := by
  refine ⟨isBoundaryTorus_boundary_solidTorus,
    fun u => SolidTorus.toComplexModel.symm (solidTorusMeridian u), ?_⟩
  have h := (isDehnFilling_image_iff SolidTorus.toComplexModel.symm).2
    isDehnFilling_solidTorus_meridian
  have hT : SolidTorus.toComplexModel.symm '' {x | ‖(x.1 : ℂ)‖ = 1} =
      (𝓡∂ 3).boundary SolidTorus := by
    rw [SolidTorus.boundary_eq]
    ext p
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [Set.mem_ofPred_eq, ← SolidTorus.norm_toComplexModel_fst, Homeomorph.apply_symm_apply]
      exact hx
    · intro hp
      refine ⟨SolidTorus.toComplexModel p, ?_, SolidTorus.toComplexModel.symm_apply_apply p⟩
      rw [Set.mem_ofPred_eq, SolidTorus.norm_toComplexModel_fst]
      exact hp
  simpa only [hT] using h

end Manifold3
