/-
The top homology of a closed orientable manifold is not zero, in every universe.
-/
import Canon.Lemmas.AlgebraicTopology.LocalHomologyChain
import Canon.Lemmas.CWComplex.CellularComparison
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.Orientation.Homeomorph
import Canon.Lemmas.Manifold.OrientationAtlas
import Canon.Lemmas.Manifold.SmallCompact
import Mathlib.Topology.Instances.Shrink

/-!
# The top homology of a closed orientable manifold is not zero

Let `M` be a non-empty compact Hausdorff manifold without boundary, of dimension `d + 1`, which
is orientable.  Then `H_{d+1}(M; ℤ) ≠ 0`: a fundamental cycle is a cycle and is not a boundary,
because at a point it is homologous, relative to the complement of the point, to plus or minus
an affine simplex around the point, which generates the local homology there.

The fundamental cycle exists for manifolds whose points form a type of the lowest universe
(`Manifold.exists_isFundamentalCycle_of_compactSpace`).  A compact manifold in any universe is
in bijection with a type of the lowest universe, since finitely many chart domains cover it;
its topology, atlas and orientation are carried over to that type, and finite singular chains
are carried back along the homeomorphism.

## Main results

* `Manifold.IsLocalCycleAt.not_homologousRel_zero`: a chain which represents the orientation at
  a point is not homologous to zero relative to the complement of the point.
* `Manifold.IsFundamentalCycle.ne_boundary`: a fundamental cycle of a closed oriented manifold
  of positive dimension is not a boundary.
* `AlgebraicTopology.singularChainEquivOfHomeomorph`,
  `AlgebraicTopology.singularChainBoundary_singularChainEquivOfHomeomorph`: finite singular
  chains of homeomorphic spaces of different universes.
* `Manifold.exists_cycle_ne_boundary_of_isOrientableB`,
  `Manifold.nontrivial_homology_of_isOrientableB`: the top homology of a closed orientable
  manifold is not zero, on finite chains and for `AlgebraicTopology.singularChainComplexB`.
* `Manifold.nontrivial_homology_three_of_isOrientableB`: the case of a 3-manifold over the half
  space whose boundary is empty.
-/

open CategoryTheory Simplicial Opposite Module AlgebraicTopology
open scoped Manifold Topology

universe u v

noncomputable section

namespace Manifold

section LowestUniverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A chain of an oriented manifold of positive dimension which represents the orientation at
an interior point `x` is not homologous to zero relative to the complement of `x`: it is
homologous to plus or minus an affine simplex that generates the local homology at `x`. -/
theorem IsLocalCycleAt.not_homologousRel_zero [T2Space M] [FiniteDimensional ℝ E]
    {o : Orientation I M} {d : ℕ} (hE : finrank ℝ E = d + 1) {z : singularChain M (d + 1)}
    {x : M} (hx : I.IsInteriorPoint x) (hz : IsLocalCycleAt o z x) :
    ¬ HomologousRel {x}ᶜ z 0 := by
  intro h0
  have hq : extChartAt I x x ∈ interior (extChartAt I x).target :=
    extChartAt_mem_interior_target (mem_extChartAt_source x) hx
  obtain ⟨a, ha, t₀, w, ht₀, haff, hw, hωw, hgen, -⟩ :=
    exists_affineSimplexOn_isLocalGenerator hE isOpen_interior
      (continuousOn_extChartAt_symm_interior (I := I) x) (injOn_extChartAt_symm_interior x)
      (fun U hU hUo => isOpen_extChartAt_symm_image x hU hUo) hq
      (finBasisOfFinrankEq ℝ E hE).orientation
  obtain ⟨c, hc, hrep⟩ := exists_chartRep o (Nat.succ_ne_zero d) hE hE isOpen_interior
    (continuousOn_extChartAt_symm_interior (I := I) x) (injOn_extChartAt_symm_interior x)
    (fun U hU hUo => isOpen_extChartAt_symm_image x hU hUo) hq
    (finBasisOfFinrankEq ℝ E hE).orientation
  have hloc := hrep.isLocalCycleAt (isOpen_interior.mem_nhds hq)
    (injOn_extChartAt_symm_interior x) a ha t₀ ht₀ haff w hw hωw
  rw [(extChartAt I x).left_inv (mem_extChartAt_source x)] at hloc hgen
  have h1 : HomologousRel {x}ᶜ (Finsupp.single _ c) 0 :=
    (IsLocalCycleAt.homologousRel hE hx hloc hz).trans h0
  have hc0 := hgen.1 c h1
  rcases hc with rfl | rfl <;> omega

/-- **A fundamental cycle of a closed oriented manifold of positive dimension is not a
boundary.** -/
theorem IsFundamentalCycle.ne_boundary [T2Space M] [FiniteDimensional ℝ E]
    [BoundarylessManifold I M] [Nonempty M] {o : Orientation I M} {d : ℕ}
    {z : singularChain M (d + 1)} (hz : IsFundamentalCycle o z)
    (w : singularChain M (d + 1 + 1)) : singularChainBoundary M (d + 1 + 1) w ≠ z := by
  intro hw
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx : I.IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  refine IsLocalCycleAt.not_homologousRel_zero hz.1 hx (hz.2.2 x hx)
    ⟨-w, 0, Submodule.zero_mem _, ?_⟩
  rw [map_neg, hw]
  abel

end LowestUniverse

end Manifold

namespace AlgebraicTopology

section Transfer

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The bijection between the singular simplices of two homeomorphic spaces, which may live in
different universes: a simplex goes to its composite with the homeomorphism. -/
def simplexEquivOfHomeomorph (e : X ≃ₜ Y) (n : ℕ) :
    (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ ≃ (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌ :=
  ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋n⦌)).trans
    { toFun := fun σ => (e : C(X, Y)).comp σ
      invFun := fun σ => (e.symm : C(Y, X)).comp σ
      left_inv := fun σ => by ext t; simp
      right_inv := fun σ => by ext t; simp }).trans
    (TopCat.toSSetObjEquiv (TopCat.of Y) (op ⦋n⦌)).symm

/-- The isomorphism between the groups of finite singular chains of two homeomorphic spaces,
which may live in different universes. -/
def singularChainEquivOfHomeomorph (e : X ≃ₜ Y) (n : ℕ) :
    singularChain X n ≃ₗ[ℤ] singularChain Y n :=
  Finsupp.domLCongr (simplexEquivOfHomeomorph e n)

/-- The isomorphism of chains induced by a homeomorphism commutes with the boundary: the faces
of the composite of a simplex with the homeomorphism are the composites of its faces. -/
theorem singularChainBoundary_singularChainEquivOfHomeomorph (e : X ≃ₜ Y) (n : ℕ)
    (c : singularChain X n) :
    singularChainBoundary Y n (singularChainEquivOfHomeomorph e n c) =
      singularChainEquivOfHomeomorph e (n - 1) (singularChainBoundary X n c) := by
  cases n with
  | zero => simp [singularChainBoundary]
  | succ m =>
    simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
      Finsupp.lmapDomain_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    simp only [singularChainEquivOfHomeomorph, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
      Finsupp.equivMapDomain_eq_mapDomain]
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    congr 1

/-- **Cycles that are not boundaries correspond under homeomorphisms**, also between spaces of
different universes. -/
theorem exists_cycle_ne_boundary_of_homeomorph (e : X ≃ₜ Y) (n : ℕ)
    (h : ∃ z : singularChain X n, singularChainBoundary X n z = 0 ∧
      ∀ w : singularChain X (n + 1), singularChainBoundary X (n + 1) w ≠ z) :
    ∃ z : singularChain Y n, singularChainBoundary Y n z = 0 ∧
      ∀ w : singularChain Y (n + 1), singularChainBoundary Y (n + 1) w ≠ z := by
  obtain ⟨z, hz, hw⟩ := h
  refine ⟨singularChainEquivOfHomeomorph e n z, ?_, fun w hw' => ?_⟩
  · rw [singularChainBoundary_singularChainEquivOfHomeomorph, hz, map_zero]
  · refine hw ((singularChainEquivOfHomeomorph e (n + 1)).symm w) ?_
    apply (singularChainEquivOfHomeomorph e n).injective
    have h1 := singularChainBoundary_singularChainEquivOfHomeomorph e (n + 1)
      ((singularChainEquivOfHomeomorph e (n + 1)).symm w)
    rw [LinearEquiv.apply_symm_apply, hw'] at h1
    exact h1.symm

end Transfer

section Homology

variable {X : Type u} [TopologicalSpace X]

/-- A finite singular cycle of positive degree which is not a boundary gives a non-zero class in
the singular homology with integer coefficients. -/
theorem nontrivial_homology_of_cycle_ne_boundary (n : ℕ)
    (h : ∃ z : singularChain X (n + 1), singularChainBoundary X (n + 1) z = 0 ∧
      ∀ w : singularChain X (n + 1 + 1), singularChainBoundary X (n + 1 + 1) w ≠ z) :
    Nontrivial ((singularChainComplexB ℤ X).homology (n + 1)) := by
  obtain ⟨z, hz, hw⟩ := h
  have hcyc : IsCycle ℤ (singularChainComplexB ℤ X) (n + 1)
      ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm z) := by
    rw [isCycle_succ_iff, ← singularChainLinearEquivFinsupp_symm_singularChainBoundary, hz,
      map_zero]
  refine ⟨⟨cycleClass ℤ (singularChainComplexB ℤ X) (n + 1)
    ((singularChainLinearEquivFinsupp ℤ X (n + 1)).symm z), 0, fun h0 => ?_⟩⟩
  obtain ⟨w, hw'⟩ := (cycleClass_eq_zero_iff ℤ (n + 1) _ hcyc).1 h0
  refine hw (singularChainLinearEquivFinsupp ℤ X (n + 1 + 1) w) ?_
  apply (singularChainLinearEquivFinsupp ℤ X (n + 1)).symm.injective
  rw [singularChainLinearEquivFinsupp_symm_singularChainBoundary, LinearEquiv.symm_apply_apply,
    hw']

end Homology

end AlgebraicTopology

namespace Manifold

section AnyUniverse

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **A closed orientable manifold of positive dimension has a top-dimensional cycle that is not
a boundary**, in any universe.  The manifold is homeomorphic to a space of the lowest universe,
to which its atlas and its orientation are carried; there a fundamental cycle exists and is not
a boundary, and it is carried back along the homeomorphism. -/
theorem exists_cycle_ne_boundary_of_isOrientableB [T2Space M] [CompactSpace M] [Nonempty M]
    [BoundarylessManifold I M] (hor : IsOrientableB I M) {d : ℕ} (hE : finrank ℝ E = d + 1) :
    ∃ z : singularChain M (d + 1), singularChainBoundary M (d + 1) z = 0 ∧
      ∀ w : singularChain M (d + 1 + 1), singularChainBoundary M (d + 1 + 1) w ≠ z := by
  obtain ⟨o⟩ := hor
  have : Small.{0} M := small_of_compactSpace_chartedSpace H M
  let h : M ≃ₜ Shrink.{0} M := Shrink.homeomorph M
  let cs' : ChartedSpace H (Shrink.{0} M) := h.isLocalHomeomorph.chartedSpace h.surjective
  have hman' : IsManifold I 1 (Shrink.{0} M) :=
    isManifold_chartedSpace h.isLocalHomeomorph h.surjective
      (hasContMDiffTransitions_of_injective h.injective)
  have hld : IsLocalDiffeomorph I I 1 h :=
    isLocalDiffeomorph_chartedSpace h.isLocalHomeomorph h.surjective
      (hasContMDiffTransitions_of_injective h.injective)
  obtain ⟨o', -⟩ := (Orientation.existsUnique_preserves_of_isLocalDiffeomorph le_rfl o hld
    h.surjective fun x y hxy => ⟨id, h.injective hxy, Filter.Eventually.of_forall fun _ => rfl,
      mdifferentiableAt_id, o.preservesAt_id x⟩).exists
  have : BoundarylessManifold I (Shrink.{0} M) := by
    refine ModelWithCorners.Boundaryless.of_boundary_eq_empty ?_
    rw [← hld.image_boundary one_ne_zero h.surjective,
      ModelWithCorners.Boundaryless.boundary_eq_empty, Set.image_empty]
  have : T2Space (Shrink.{0} M) := h.t2Space
  have : CompactSpace (Shrink.{0} M) := h.compactSpace
  have : Nonempty (Shrink.{0} M) := ⟨h (Classical.arbitrary M)⟩
  obtain ⟨z, hz⟩ := exists_isFundamentalCycle_of_compactSpace o' hE
  exact exists_cycle_ne_boundary_of_homeomorph h.symm (d + 1)
    ⟨z, hz.boundary_eq_zero, fun w => hz.ne_boundary w⟩

/-- **The top homology of a closed orientable manifold is not zero**: for a non-empty compact
Hausdorff orientable manifold `M` without boundary, of dimension `d + 1` and in any universe,
the singular homology group `H_{d+1}(M; ℤ)` is not trivial. -/
theorem nontrivial_homology_of_isOrientableB [T2Space M] [CompactSpace M] [Nonempty M]
    [BoundarylessManifold I M] (hor : IsOrientableB I M) {d : ℕ} (hE : finrank ℝ E = d + 1) :
    Nontrivial ((singularChainComplexB ℤ M).homology (d + 1)) :=
  nontrivial_homology_of_cycle_ne_boundary d (exists_cycle_ne_boundary_of_isOrientableB hor hE)

end AnyUniverse

/-- **`H₃(M; ℤ) ≠ 0` for a closed orientable 3-manifold**: a non-empty compact Hausdorff
orientable manifold over the half space of dimension 3 whose boundary is empty, in any
universe, has non-trivial singular homology in degree 3. -/
theorem nontrivial_homology_three_of_isOrientableB {M : Type u} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [Nonempty M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) 1 M] (hor : IsOrientableB (𝓡∂ 3) M) (hbd : (𝓡∂ 3).boundary M = ∅) :
    Nontrivial ((singularChainComplexB ℤ M).homology 3) := by
  have : BoundarylessManifold (𝓡∂ 3) M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hbd
  exact nontrivial_homology_of_isOrientableB hor (d := 2) (by simp)

end Manifold
