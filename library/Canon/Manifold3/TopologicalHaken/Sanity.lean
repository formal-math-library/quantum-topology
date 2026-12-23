/-
Tests for Haken manifolds among topological 3-manifolds.
-/
import Canon.Lemmas.Manifold3.ComponentIncompressible
import Canon.Lemmas.Manifold3.RevolutionTorus
import Canon.Lemmas.Manifold3.MoebiusRetract
import Canon.Lemmas.Manifold3.MoebiusCompact
import Canon.Manifold3.Witnesses.MoebiusBand
import Canon.Lemmas.Surface.Marked.Closed
import Canon.Manifold3.Haken.Sanity
import Canon.Manifold3.Irreducible.Sanity
import Canon.Manifold3.TopologicalHaken
import Canon.Manifold3.TopologicalHaken.Witnesses
import Canon.TopManifold.Orientation.Sanity

/-!
# Tests for `Manifold3.IsTopologicalHaken` and `Manifold3.IsPi1Haken`

* Examples in both senses: the solid torus, by its meridian disc, and the 3-torus.
* Non-examples in both senses: manifolds with an admitted surface failing one other clause
  (`S¹ × S¹ × ℝ` is not compact, the torus bundle of the reflection is not orientable, `T³ ⊔ T³`
  is not connected), the reducible `S¹ × S²`, and a point.
* Rejected surfaces: spheres, boundary-parallel discs, compressible tori, one-sided surfaces, the empty
  surface, and, for the form by fundamental groups, a disconnected one.
* Links: a connected Haken manifold (`Manifold3.IsHaken`) is Haken in the compressing-disc sense,
  and a torus admitted in the form by fundamental groups is admitted in the compressing-disc form.
* Invariance under homeomorphisms of the admitted surfaces.
-/

namespace Manifold3.TopologicalHakenSanity

open Set Metric Topology
open scoped Manifold

/-! ### Links -/

/-- A connected Haken manifold in the sense of `Manifold3.IsHaken`, with an orientation by local
homology, is Haken in the compressing-disc sense. -/
theorem isTopologicalHaken_of_isHaken {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M] [ConnectedSpace M]
    (h : IsHaken M) (o : Nonempty (TopManifold.Orientation 3 M)) : IsTopologicalHaken M := by
  obtain ⟨hK, -, hirr, S, -, -, hp, h2, hi, -⟩ := h
  exact ⟨hK, inferInstance, hi.1, o, hirr, S, hp, h2, hi⟩

/-- A torus admitted by the form by fundamental groups is admitted by the compressing-disc form:
a null-homotopic simple closed curve of a torus bounds a disc. -/
theorem isWitness_of_isWitness_pi1_torus {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M} (e : S ≃ₜ Circle × Circle)
    (h : IsPi1Haken.IsWitness S) : IsTopologicalHaken.IsWitness S :=
  ⟨h.2.1, h.2.2.1,
    ((IsPi1Injective.isLoopContractible h.2.2.2.2.1).isLoopIncompressible_of_torus ⟨e⟩
      ).isIncompressible_of_torus hM ⟨e⟩⟩

/-- A torus of a 3-manifold that is connected, properly embedded, two-sided and injective on
fundamental groups is admitted by the form by fundamental groups. -/
theorem isWitness_pi1_of_torus {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M} (e : S ≃ₜ Circle × Circle)
    (hc : IsConnected S) (hp : TopManifold.IsProperSubmanifold 3 2 S) (h2 : IsTwoSided S)
    (hinj : IsPi1Injective S) : IsPi1Haken.IsWitness S := by
  have hi : IsIncompressible S :=
    (hinj.isLoopContractible.isLoopIncompressible_of_torus ⟨e⟩).isIncompressible_of_torus hM ⟨e⟩
  exact ⟨hc, hp, h2, ((isIncompressible_iff_of_isConnected hc).1 hi).2.1, hinj,
    fun hd => not_isIncompressible_of_disc_of_isBoundaryParallel hd.1 hd.2 hi⟩

/-! ### Examples -/

/-- The solid torus has an orientation in the sense of local homology. -/
theorem nonempty_topOrientation_solidTorus : Nonempty (TopManifold.Orientation 3 SolidTorus) := by
  let φ : SolidTorus ≃ₜ RevolutionTorus.solidTorus :=
    SolidTorus.toComplexModel.trans RevolutionTorus.homeomorph.symm
  let L : (ℂ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let ψ : ↥(TopManifold.manifoldInterior 3 SolidTorus) → ℂ × ℝ := fun p => (φ p.1 : ℂ × ℝ)
  have hψ : IsOpenEmbedding ψ := by
    refine ⟨IsEmbedding.subtypeVal.comp (φ.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
    have hr : range ψ = {y : ℂ × ℝ | (‖y.1‖ - 2) ^ 2 + y.2 ^ 2 < 1} := by
      have key : ∀ y : RevolutionTorus.solidTorus,
          φ.symm y ∈ TopManifold.manifoldInterior 3 SolidTorus ↔
            (‖y.1.1‖ - 2) ^ 2 + y.1.2 ^ 2 < 1 := fun y => by
        have h1 : SolidTorus.toComplexModel (φ.symm y) = RevolutionTorus.homeomorph y := by
          simp [φ]
        rw [TopManifold.manifoldInterior_eq_modelInterior, SolidTorus.interior_eq,
          mem_ofPred_eq, ← SolidTorus.norm_toComplexModel_fst, h1, RevolutionTorus.coe_homeomorph_fst,
          ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
        ring_nf
      ext y
      constructor
      · rintro ⟨p, rfl⟩
        exact (key (φ p.1)).1 (by simp)
      · intro hy
        have hmem : y ∈ RevolutionTorus.solidTorus := le_of_lt (α := ℝ) hy
        exact ⟨⟨φ.symm ⟨y, hmem⟩, (key ⟨y, hmem⟩).2 hy⟩, by simp [ψ]⟩
    rw [hr]
    exact isOpen_lt (by fun_prop) continuous_const
  exact TopManifold.nonempty_orientation_of_isOpenEmbedding _
    (L.toHomeomorph.isOpenEmbedding.comp hψ)

/-- The meridian disc of the solid torus is an admitted surface of both forms, though it is a
disc: only discs parallel into the boundary are excluded. -/
theorem isWitness_meridianDisc :
    IsTopologicalHaken.IsWitness (range SolidTorus.meridianDisc) ∧
      IsPi1Haken.IsWitness (range SolidTorus.meridianDisc) := by
  obtain ⟨e⟩ := SolidTorus.nonempty_homeomorph_range_meridianDisc
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace (range SolidTorus.meridianDisc) := e.toHomotopyEquiv.contractibleSpace
  have hi := SolidTorus.isIncompressible_range_meridianDisc
  exact ⟨⟨SolidTorus.isProperSubmanifold_range_meridianDisc,
      SolidTorus.isTwoSided_range_meridianDisc, hi⟩,
    SolidTorus.isConnected_range_meridianDisc, SolidTorus.isProperSubmanifold_range_meridianDisc,
    SolidTorus.isTwoSided_range_meridianDisc,
    ((isIncompressible_iff_of_isConnected SolidTorus.isConnected_range_meridianDisc).1 hi).2.1,
    isPi1Injective_of_simplyConnectedSpace,
    fun hd => SolidTorus.not_isBoundaryParallel_range_meridianDisc hd.2⟩

/-- The solid torus, a manifold with boundary, is Haken in both senses. -/
theorem isTopologicalHaken_solidTorus :
    IsTopologicalHaken SolidTorus ∧ IsPi1Haken SolidTorus :=
  have hM := SolidTorus.isIncompressible_range_meridianDisc.1
  ⟨⟨SolidTorus.compactSpace, SolidTorus.connectedSpace, hM, nonempty_topOrientation_solidTorus,
      SolidTorus.isIrreducible, _, isWitness_meridianDisc.1⟩,
    ⟨SolidTorus.compactSpace, SolidTorus.connectedSpace, hM, nonempty_topOrientation_solidTorus,
      SolidTorus.isIrreducible, _, isWitness_meridianDisc.2⟩⟩

/-- The 3-torus, a closed manifold, is Haken in both senses. -/
theorem isTopologicalHaken_threeTorus :
    IsTopologicalHaken ThreeTorus ∧ IsPi1Haken ThreeTorus := by
  have := ThreeTorus.t2Space
  have := ThreeTorus.connectedSpace
  have := ThreeTorus.boundarylessManifold
  have o := isOrientableB_iff_nonempty_topOrientation.1 ThreeTorus.isOrientable
  obtain ⟨e⟩ := ThreeTorus.nonempty_homeomorph_slice
  exact ⟨isTopologicalHaken_of_isHaken isHaken_threeTorus o,
    ThreeTorus.compactSpace, inferInstance, ThreeTorus.isIncompressible_slice.1, o,
    ThreeTorus.isIrreducible, _, isWitness_pi1_of_torus ThreeTorus.isIncompressible_slice.1 e
      ThreeTorus.isConnected_slice ThreeTorus.isProperSubmanifold_slice
      ThreeTorus.isTwoSided_slice ThreeTorus.isPi1Injective_slice⟩

/-- Two tori, one in each of two copies of the 3-torus, form an admitted surface of the
compressing-disc form, but none of the connected form, though they are two-sided, injective on
fundamental groups and neither a sphere nor a disc. -/
theorem isWitness_twoTori :
    IsTopologicalHaken.IsWitness
        ((univ : Set ((Circle × Circle) ⊕ (Circle × Circle))) ×ˢ ({1} : Set Circle)) ∧
      IsPi1Injective
        ((univ : Set ((Circle × Circle) ⊕ (Circle × Circle))) ×ˢ ({1} : Set Circle)) ∧
      ¬ Nonempty
        (↥((univ : Set ((Circle × Circle) ⊕ (Circle × Circle))) ×ˢ ({1} : Set Circle)) ≃ₜ
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ¬ Nonempty
        (↥((univ : Set ((Circle × Circle) ⊕ (Circle × Circle))) ×ˢ ({1} : Set Circle)) ≃ₜ
          closedBall (0 : ℂ) 1) ∧
      ¬ IsPi1Haken.IsWitness
        ((univ : Set ((Circle × Circle) ⊕ (Circle × Circle))) ×ˢ ({1} : Set Circle)) := by
  have hnc := Slice.not_isConnected_sum_prod_singleton (Circle × Circle) (Circle × Circle)
    (1 : Circle)
  have hchart := exists_chart_sum exists_chart_torus_plane exists_chart_torus_plane
  refine ⟨⟨isProperSubmanifold_slice hchart 1,
      Slice.isTwoSided_univ_prod_singleton_of_boundary_eq_empty
        (boundary_prod_circle_eq_empty hchart) 1, Slice.isIncompressible_torus_sum_torus 1⟩,
    isPi1Injective_univ_prod_singleton _ 1, fun ⟨e⟩ => hnc ?_, fun ⟨e⟩ => hnc ?_,
    fun h => hnc h.1⟩
  · have := connectedSpace_sphere_two
    exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
  · have : ConnectedSpace (closedBall (0 : ℂ) 1) := isConnected_iff_connectedSpace.1
      ((convex_closedBall _ _).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
    exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

/-- The torus slice of the 3-torus, a closed surface, is admitted in both forms. -/
theorem isWitness_torusSlice :
    IsTopologicalHaken.IsWitness {p : (Circle × Circle) × Circle | p.2 = 1} ∧
      IsPi1Haken.IsWitness {p : (Circle × Circle) × Circle | p.2 = 1} := by
  obtain ⟨-, hc, hp, h2, hi, -⟩ := Manifold3.isWitness_torus_slice
  exact ⟨⟨hp, h2, hi⟩, isWitness_pi1_of_torus hi.1 (sliceCircleHomeomorph (Circle × Circle) 1) hc hp
    h2 (isPi1Injective_of_retraction (fun p : (Circle × Circle) × Circle => (p.1, 1)) (by fun_prop)
      (fun _ => rfl) fun _ hp => Prod.ext rfl (Eq.symm hp))⟩

/-! ### Non-examples -/

/-- `S¹ × S¹ × ℝ` is connected, orientable, irreducible and holds an admitted torus, but it is
not compact, and so it is Haken in neither sense. -/
theorem not_isTopologicalHaken_torusLine :
    (ConnectedSpace ((Circle × Circle) × ℝ) ∧
      TopManifold.IsTopologicalManifold 3 ((Circle × Circle) × ℝ) ∧
      Nonempty (TopManifold.Orientation 3 ((Circle × Circle) × ℝ)) ∧
      IsIrreducible ((Circle × Circle) × ℝ) ∧
      IsTopologicalHaken.IsWitness {p : (Circle × Circle) × ℝ | p.2 = 0} ∧
      IsPi1Haken.IsWitness {p : (Circle × Circle) × ℝ | p.2 = 0}) ∧
      ¬ IsTopologicalHaken ((Circle × Circle) × ℝ) ∧ ¬ IsPi1Haken ((Circle × Circle) × ℝ) := by
  have := TorusLine.t2Space
  have := TorusLine.boundarylessManifold
  have : T3Space TorusLine := TorusLine.toProd.isEmbedding.t3Space
  have hS : TorusLine.toProd '' TorusLine.slice = {p : (Circle × Circle) × ℝ | p.2 = 0} := by
    rw [← TorusLine.toProd_symm_image_slice, ← image_comp]
    simp
  have hi : IsIncompressible {p : (Circle × Circle) × ℝ | p.2 = 0} :=
    hS ▸ (isIncompressible_image_iff TorusLine.toProd).2 TorusLine.isIncompressible_slice
  have hp : TopManifold.IsProperSubmanifold 3 2 {p : (Circle × Circle) × ℝ | p.2 = 0} :=
    hS ▸ TorusLine.isProperSubmanifold_slice.image_homeomorph TorusLine.toProd
  have h2 : IsTwoSided {p : (Circle × Circle) × ℝ | p.2 = 0} :=
    hS ▸ TorusLine.isTwoSided_slice.image_homeomorph TorusLine.toProd
  have hinj : IsPi1Injective {p : (Circle × Circle) × ℝ | p.2 = 0} :=
    hS ▸ TorusLine.isPi1Injective_slice.image TorusLine.toProd
  have hc : IsConnected {p : (Circle × Circle) × ℝ | p.2 = 0} :=
    hS ▸ TorusLine.isConnected_slice.image _ TorusLine.toProd.continuous.continuousOn
  obtain ⟨f⟩ := TorusLine.nonempty_homeomorph_slice
  let e : {p : (Circle × Circle) × ℝ | p.2 = 0} ≃ₜ Circle × Circle :=
    ((TorusLine.toProd.image TorusLine.slice).trans (Homeomorph.setCongr hS)).symm.trans f
  have hint : TopManifold.manifoldInterior 3 ((Circle × Circle) × ℝ) = univ := by
    rw [TopManifold.manifoldInterior_eq_compl_boundary, compl_univ_iff,
      ← TopManifold.image_boundary TorusLine.toProd, TorusLine.topBoundary_eq_empty, image_empty]
  refine ⟨⟨inferInstance, hi.1,
      nonempty_topOrientation_of_homeomorph TorusLine.toProd
        (isOrientableB_iff_nonempty_topOrientation.1 TorusLine.isOrientable) fun y => ?_,
      IsIrreducible.of_homeomorph TorusLine.isIrreducible TorusLine.toProd, ⟨hp, h2, hi⟩,
      isWitness_pi1_of_torus hi.1 e hc hp h2 hinj⟩, fun h => ?_, fun h => ?_⟩
  · have hb : y.1 ∉ TopManifold.boundary 3 ((Circle × Circle) × ℝ) := fun hb => y.2 hb
    have ho : IsOpen (TopManifold.manifoldInterior 3 ((Circle × Circle) × ℝ)) := by
      rw [hint]
      exact isOpen_univ
    rcases hi.1.2.2 y.1 with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
    · exact ⟨((⟨_, ho⟩ : TopologicalSpace.Opens ((Circle × Circle) × ℝ)
        ).openPartialHomeomorphSubtypeCoe ⟨y⟩).trans Φ, mem_univ _, hΦ⟩
    · exact absurd ⟨Φ, hΦ, h0⟩ hb
  all_goals exact TorusLine.not_compactSpace (@Homeomorph.compactSpace _ _ _ _ h.1
    TorusLine.toProd.symm)

/-- The torus bundle of the reflection is compact, connected, irreducible and holds an admitted
torus, but it is not orientable, and so it is Haken in neither sense. -/
theorem not_isTopologicalHaken_reflectionTorusBundle :
    (CompactSpace ReflectionTorusBundle ∧ ConnectedSpace ReflectionTorusBundle ∧
      TopManifold.IsTopologicalManifold 3 ReflectionTorusBundle ∧
      IsIrreducible ReflectionTorusBundle ∧
      IsTopologicalHaken.IsWitness ReflectionTorusBundle.fibre ∧
      IsPi1Haken.IsWitness ReflectionTorusBundle.fibre) ∧
      ¬ IsTopologicalHaken ReflectionTorusBundle ∧ ¬ IsPi1Haken ReflectionTorusBundle :=
  have := ReflectionTorusBundle.t2Space
  have := ReflectionTorusBundle.boundarylessManifold
  have h : IsTopologicalHaken.IsWitness ReflectionTorusBundle.fibre :=
    ⟨ReflectionTorusBundle.isProperSubmanifold_fibre, ReflectionTorusBundle.isTwoSided_fibre,
      ReflectionTorusBundle.isIncompressible_fibre⟩
  ⟨⟨ReflectionTorusBundle.compactSpace, ReflectionTorusBundle.connectedSpace,
      ReflectionTorusBundle.isTopologicalManifold, ReflectionTorusBundle.isIrreducible, h,
      isWitness_pi1_of_torus ReflectionTorusBundle.isTopologicalManifold
        (Classical.choice ReflectionTorusBundle.nonempty_homeomorph_fibre)
        ReflectionTorusBundle.isConnected_fibre h.1 h.2.1
        ReflectionTorusBundle.isPi1Injective_fibre⟩,
    fun h => ReflectionTorusBundle.not_isOrientable
      (isOrientableB_iff_nonempty_topOrientation.2 h.2.2.2.1),
    fun h => ReflectionTorusBundle.not_isOrientable
      (isOrientableB_iff_nonempty_topOrientation.2 h.2.2.2.1)⟩

/-- The disjoint union of two 3-tori is compact, orientable, irreducible and holds an admitted
torus, but it is not connected, and so it is Haken in neither sense. -/
theorem not_isTopologicalHaken_torusTorusSum :
    (CompactSpace TorusTorusSum ∧ TopManifold.IsTopologicalManifold 3 TorusTorusSum ∧
      Nonempty (TopManifold.Orientation 3 TorusTorusSum) ∧
      IsIrreducible TorusTorusSum ∧ IsTopologicalHaken.IsWitness TorusTorusSum.slice ∧
      IsPi1Haken.IsWitness TorusTorusSum.slice) ∧
      ¬ IsTopologicalHaken TorusTorusSum ∧ ¬ IsPi1Haken TorusTorusSum :=
  have h : IsTopologicalHaken.IsWitness TorusTorusSum.slice :=
    ⟨TorusTorusSum.isProperSubmanifold_slice, TorusTorusSum.isTwoSided_slice,
      TorusTorusSum.isIncompressible_slice⟩
  ⟨⟨TorusTorusSum.compactSpace, TorusTorusSum.isTopologicalManifold,
      isOrientableB_iff_nonempty_topOrientation.1 TorusTorusSum.isOrientable,
      TorusTorusSum.isIrreducible, h,
      isWitness_pi1_of_torus TorusTorusSum.isTopologicalManifold
        (Classical.choice TorusTorusSum.nonempty_homeomorph_slice) TorusTorusSum.isConnected_slice
        h.1 h.2.1 TorusTorusSum.isPi1Injective_slice⟩,
    fun h => TorusTorusSum.not_connectedSpace h.2.1,
    fun h => TorusTorusSum.not_connectedSpace h.2.1⟩

/-- `S¹ × S²` is compact, connected and orientable but reducible: it is Haken in neither sense. -/
theorem not_isTopologicalHaken_circleSphere :
    ¬ IsIrreducible CircleSphere ∧ ¬ IsTopologicalHaken CircleSphere ∧ ¬ IsPi1Haken CircleSphere :=
  ⟨CircleSphere.not_isIrreducible, fun h => CircleSphere.not_isIrreducible h.2.2.2.2.1,
    fun h => CircleSphere.not_isIrreducible h.2.2.2.2.1⟩

/-- A point is compact, connected and irreducible but no 3-manifold: it is Haken in neither
sense. -/
theorem not_isTopologicalHaken_unit : ¬ IsTopologicalHaken Unit ∧ ¬ IsPi1Haken Unit := by
  have key : ¬ TopManifold.IsTopologicalManifold 3 Unit := fun h => by
    obtain ⟨x, hx⟩ := h.exists_notMem_boundary
    rcases h.2.2 x with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
    · have hfin : Φ.target.Finite := by
        rw [← Φ.image_source_eq_target]
        exact (Set.toFinite _).image _
      exact infinite_of_mem_nhds (Φ x) (Φ.open_target.mem_nhds (Φ.map_source hΦ)) hfin
    · exact hx ⟨Φ, hΦ, h0⟩
  exact ⟨fun h => key h.2.2.1, fun h => key h.2.2.1⟩

/-! ### Rejected surfaces -/

/-- The sphere `{1} × S²` of `S¹ × S²` is admitted in neither form, being a sphere. -/
theorem not_isWitness_sphere :
    ¬ IsTopologicalHaken.IsWitness CircleSphere.slice ∧
      ¬ IsPi1Haken.IsWitness CircleSphere.slice :=
  ⟨fun h => not_isIncompressible_of_sphere CircleSphere.nonempty_homeomorph_slice h.2.2,
    fun h => h.2.2.2.1 CircleSphere.nonempty_homeomorph_slice⟩

/-- The middle disc of the cylinder is connected, properly embedded, two-sided, injective on
fundamental groups and no sphere, but boundary-parallel: it is admitted in neither form. -/
theorem not_isWitness_midDisc :
    (IsConnected BoundaryParallelDisc.disc ∧
      TopManifold.IsProperSubmanifold 3 2 BoundaryParallelDisc.disc ∧
      IsTwoSided BoundaryParallelDisc.disc ∧
      ¬ Nonempty (BoundaryParallelDisc.disc ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsPi1Injective BoundaryParallelDisc.disc) ∧
      ¬ IsTopologicalHaken.IsWitness BoundaryParallelDisc.disc ∧
      ¬ IsPi1Haken.IsWitness BoundaryParallelDisc.disc :=
  have := BoundaryParallelDisc.contractibleSpace
  have hnot : ¬ Nonempty
      (BoundaryParallelDisc.disc ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun ⟨f⟩ =>
    BoundaryParallelDisc.nonempty_homeomorph_closedBall.elim fun g =>
      not_nonempty_closedBall_homeomorph_sphere g ⟨f⟩
  ⟨⟨BoundaryParallelDisc.isConnected, BoundaryParallelDisc.isProperSubmanifold,
      BoundaryParallelDisc.isTwoSided, hnot, isPi1Injective_of_simplyConnectedSpace⟩,
    fun h => not_isIncompressible_of_disc_of_isBoundaryParallel
      BoundaryParallelDisc.nonempty_homeomorph_closedBall BoundaryParallelDisc.isBoundaryParallel
      h.2.2,
    fun h => h.2.2.2.2.2 ⟨BoundaryParallelDisc.nonempty_homeomorph_closedBall,
      BoundaryParallelDisc.isBoundaryParallel⟩⟩

/-- The standard torus of the open solid torus is connected, properly embedded, two-sided, no
sphere and no disc, but a meridian disc compresses it: it is admitted in neither form. -/
theorem not_isWitness_standardTorus :
    (IsConnected {p : ℂ × Circle | ‖p.1‖ = 1} ∧
      TopManifold.IsProperSubmanifold 3 2 {p : ℂ × Circle | ‖p.1‖ = 1} ∧
      IsTwoSided {p : ℂ × Circle | ‖p.1‖ = 1} ∧
      ¬ Nonempty ({p : ℂ × Circle | ‖p.1‖ = 1} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ¬ Nonempty ({p : ℂ × Circle | ‖p.1‖ = 1} ≃ₜ closedBall (0 : ℂ) 1)) ∧
      ¬ IsTopologicalHaken.IsWitness {p : ℂ × Circle | ‖p.1‖ = 1} ∧
      ¬ IsPi1Haken.IsWitness {p : ℂ × Circle | ‖p.1‖ = 1} :=
  ⟨⟨StandardTorus.isConnected, StandardTorus.isProperSubmanifold, StandardTorus.isTwoSided,
      StandardTorus.nonempty_homeomorph.elim fun g => not_nonempty_torus_homeomorph_sphere g,
      fun ⟨f⟩ => StandardTorus.nonempty_homeomorph.elim fun g =>
        MarkedModel.not_nonempty_torus_homeomorph_closedBall ⟨g.symm.trans f⟩⟩,
    fun h => StandardTorus.not_isLoopIncompressible h.2.2.isLoopIncompressible,
    fun h => StandardTorus.not_isLoopContractible h.2.2.2.2.1.isLoopContractible⟩

/-- The Möbius band of the open solid torus is connected, properly embedded, injective on
fundamental groups and neither a sphere nor a disc, but one-sided: it is admitted in neither
form. -/
theorem not_isWitness_moebiusBand :
    (IsConnected moebiusBand ∧ TopManifold.IsProperSubmanifold 3 2 moebiusBand ∧
      ¬ Nonempty (moebiusBand ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      ¬ Nonempty (moebiusBand ≃ₜ closedBall (0 : ℂ) 1) ∧ IsPi1Injective moebiusBand) ∧
      ¬ IsTopologicalHaken.IsWitness moebiusBand ∧ ¬ IsPi1Haken.IsWitness moebiusBand := by
  have hnc : ¬ IsCompact moebiusBand := fun h => by
    obtain ⟨R, hR⟩ := (h.image continuous_fst).isBounded.subset_closedBall 0
    have hm : ((|R| + 1 : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R :=
      hR ⟨_, mem_moebiusBand_iff.2 ⟨|R| + 1, 1, Complex.ext (by simp) (by simp), rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at hm
    linarith [le_abs_self R]
  refine ⟨⟨?_, isProperSubmanifold_moebiusBand, fun ⟨f⟩ => hnc ?_, fun ⟨f⟩ => hnc ?_,
      isPi1Injective_moebiusBand⟩,
    fun h => not_isTwoSided_moebiusBand h.2.1, fun h => not_isTwoSided_moebiusBand h.2.2.1⟩
  · exact isConnected_range (by fun_prop)
  all_goals
    exact isCompact_iff_compactSpace.2 f.symm.compactSpace

/-- The empty surface is admitted in neither form. -/
theorem not_isWitness_empty {M : Type*} [TopologicalSpace M] :
    ¬ IsTopologicalHaken.IsWitness (∅ : Set M) ∧ ¬ IsPi1Haken.IsWitness (∅ : Set M) :=
  ⟨fun h => h.2.2.nonempty.ne_empty rfl, fun h => h.1.nonempty.ne_empty rfl⟩

/-! ### Invariance -/

/-- Homeomorphisms carry admitted surfaces of the compressing-disc form to admitted ones. -/
theorem isWitness_image {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N)
    {S : Set M} (h : IsTopologicalHaken.IsWitness S) :
    IsTopologicalHaken.IsWitness (e '' S) :=
  ⟨h.1.image_homeomorph e, h.2.1.image_homeomorph e, (isIncompressible_image_iff e).2 h.2.2⟩

end Manifold3.TopologicalHakenSanity
