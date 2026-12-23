/-
Tests for empty or toroidal boundary.
-/
import Canon.Manifold3.ToroidalBoundary
import Canon.Lemmas.TopManifold.Boundary
import Canon.Manifold3.GeometricDecomposition.Sanity
import Canon.Topology.ThreeManifold.ToroidalBoundary
import Canon.EulerStructure.Opposite
import Canon.Lemmas.Manifold3.LinkTubeExterior
import Canon.Lemmas.Manifold3.ToroidalBoundaryComponents

/-!
# Tests for `Manifold3.HasToroidalBoundary`

* the 3-torus, with empty boundary, has it (`hasToroidalBoundary_torus3`), and so do the solid
  torus, with one boundary torus, and the thickened torus, with two;
* the boundary components are tori (`HasToroidalBoundary.nonempty_homeomorph_component`);
* the closed ball, with a sphere as its boundary, does not (`not_hasToroidalBoundary_closedBall`),
  nor do infinitely many disjoint solid tori (`not_hasToroidalBoundary_nat_prod_solidTorus`);
* for compact connected oriented manifolds it is `IsToroidalThreeManifold` together with
  finiteness of the set of boundary components (`hasToroidalBoundary_iff_isToroidalThreeManifold`);
* a compact 3-manifold has it exactly when each component of its boundary is a torus
  (`hasToroidalBoundary_iff_forall_component`), so for compact manifolds the finiteness is automatic
  (`isToroidalThreeManifold_iff`), and a compact `C¹` manifold bounded by `C¹` embedded tori has it;
* the exteriors of links in closed 3-manifolds have it (`hasToroidalBoundary_of_isExterior`);
* it is invariant under homeomorphisms (`HasToroidalBoundary.of_homeomorph`).
-/

namespace Manifold3

open Set Topology Metric

section

universe u

variable {M : Type u} [TopologicalSpace M]

/-- A space without boundary points has empty or toroidal boundary. -/
theorem hasToroidalBoundary_of_boundary_eq_empty (h : TopManifold.boundary 3 M = ∅) :
    HasToroidalBoundary M := by
  have : IsEmpty ↥(TopManifold.boundary 3 M) := ⟨fun x => by simpa [h] using x.2⟩
  exact ⟨0, ⟨Homeomorph.empty⟩⟩

/-- Empty or toroidal boundary is invariant under homeomorphisms. -/
theorem HasToroidalBoundary.of_homeomorph {N : Type u} [TopologicalSpace N] (e : M ≃ₜ N)
    (h : HasToroidalBoundary M) : HasToroidalBoundary N := by
  obtain ⟨k, ⟨f⟩⟩ := h
  exact ⟨k, ⟨(((e.image (TopManifold.boundary 3 M)).trans
    (Homeomorph.setCongr (TopManifold.image_boundary e))).symm.trans f)⟩⟩

/-- Every component of an empty or toroidal boundary is a torus. -/
theorem HasToroidalBoundary.nonempty_homeomorph_component (h : HasToroidalBoundary M) {y : M}
    (hy : y ∈ TopManifold.boundary 3 M) :
    Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle) := by
  obtain ⟨k, ⟨f⟩⟩ := h
  let p := f ⟨y, hy⟩
  have hC : f '' connectedComponent ⟨y, hy⟩ = {p.1} ×ˢ (univ : Set (Circle × Circle)) := by
    have hfib : IsConnected ({p.1} ×ˢ (univ : Set (Circle × Circle))) :=
      isConnected_singleton.prod isConnected_univ
    have hmem : p ∈ ({p.1} ×ˢ (univ : Set (Circle × Circle))) := ⟨rfl, mem_univ _⟩
    refine Subset.antisymm ?_ ?_
    · intro q hq
      refine ⟨?_, mem_univ _⟩
      have hsub := ((isPreconnected_connectedComponent (x := (⟨y, hy⟩ :
        ↥(TopManifold.boundary 3 M)))).image _ f.continuous.continuousOn).image Prod.fst
          continuous_fst.continuousOn
      exact hsub.subsingleton ⟨q, hq, rfl⟩ ⟨p, ⟨_, mem_connectedComponent, rfl⟩, rfl⟩
    · intro q hq
      refine ⟨f.symm q, ?_, f.apply_symm_apply q⟩
      refine (hfib.isPreconnected.image _ f.symm.continuous.continuousOn).subset_connectedComponent
        ⟨p, hmem, f.symm_apply_apply _⟩ ⟨q, hq, rfl⟩
  have hcc : connectedComponentIn (TopManifold.boundary 3 M) y =
      Subtype.val '' connectedComponent (⟨y, hy⟩ : ↥(TopManifold.boundary 3 M)) :=
    connectedComponentIn_eq_image hy
  refine ⟨((Homeomorph.setCongr hcc).trans
    (IsEmbedding.subtypeVal.homeomorphImage _).symm).trans ((f.image _).trans
    ((Homeomorph.setCongr hC).trans ((Homeomorph.Set.prod {p.1} univ).trans
      ((Homeomorph.uniqueProd _ _).trans (Homeomorph.Set.univ _)))))⟩

open scoped Manifold in
/-- For a compact connected oriented `C¹` manifold, empty or toroidal boundary says that it is an
`IsToroidalThreeManifold` whose boundary has finitely many components. -/
theorem hasToroidalBoundary_iff_isToroidalThreeManifold {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [T2Space N] [SecondCountableTopology N]
    [IsManifold (𝓡∂ 3) 1 N] [CompactSpace N] [ConnectedSpace N]
    (o : Manifold.Orientation (𝓡∂ 3) N) :
    HasToroidalBoundary N ↔ IsToroidalThreeManifold N o ∧
      Finite (ConnectedComponents ↥(TopManifold.boundary 3 N)) := by
  constructor
  · intro h
    refine ⟨{ compactSpace := inferInstance, connectedSpace := inferInstance,
              boundary_torus := ?_ }, ?_⟩
    · rw [← TopManifold.boundary_eq_modelBoundary]
      exact fun y => h.nonempty_homeomorph_component
    · obtain ⟨k, ⟨φ⟩⟩ := h
      refine Finite.of_surjective (fun i : Fin k => ConnectedComponents.mk (φ.symm (i, 1)))
        (ConnectedComponents.surjective_coe.forall.2 fun x => ⟨(φ x).1, ?_⟩)
      refine (ConnectedComponents.coe_eq_coe'.2 ?_)
      have hc : IsPreconnected (Set.range fun t => φ.symm ((φ x).1, t)) :=
        isPreconnected_range (φ.symm.continuous.comp (Continuous.prodMk continuous_const continuous_id))
      exact hc.subset_connectedComponent ⟨(φ x).2, φ.symm_apply_apply x⟩ (Set.mem_range_self 1)
  · rintro ⟨h, _⟩
    have htor := h.boundary_torus
    rw [← TopManifold.boundary_eq_modelBoundary] at htor
    let S := TopManifold.boundary 3 N
    let c : Fin (Nat.card (ConnectedComponents S)) ≃ ConnectedComponents S :=
      (Finite.equivFin _).symm
    have hrep (i) : ∃ x : S, ConnectedComponents.mk x = c i :=
      ConnectedComponents.surjective_coe _
    choose r hr using hrep
    have e (i) : Circle × Circle ≃ₜ connectedComponent (r i) :=
      ((htor _ (r i).2).some.symm.trans (Homeomorph.setCongr
        (connectedComponentIn_eq_image (r i).2))).trans
          (IsEmbedding.subtypeVal.homeomorphImage _).symm
    let g : Fin (Nat.card (ConnectedComponents S)) × (Circle × Circle) → S :=
      fun q => (e q.1 q.2).1
    have hg : Continuous g := continuous_prod_of_discrete_left.2 fun i =>
      continuous_subtype_val.comp (e i).continuous
    have hidx (q) : ConnectedComponents.mk (g q) = c q.1 :=
      (ConnectedComponents.coe_eq_coe'.2 (e q.1 q.2).2).trans (hr q.1)
    have hbij : Function.Bijective g := by
      refine ⟨fun ⟨i, t⟩ ⟨j, u⟩ hq => ?_, fun x => ?_⟩
      · obtain rfl : i = j := c.injective (by rw [← hidx (i, t), hq, hidx])
        exact congrArg (Prod.mk i) ((e i).injective (Subtype.ext hq))
      · have hx : x ∈ connectedComponent (r (c.symm (ConnectedComponents.mk x))) :=
          ConnectedComponents.coe_eq_coe'.1 (by rw [hr, Equiv.apply_symm_apply])
        exact ⟨(c.symm (ConnectedComponents.mk x), (e _).symm ⟨x, hx⟩), by simp [g]⟩
    exact ⟨_, ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hbij) hg).symm⟩⟩

/-- A compact 3-manifold has empty or toroidal boundary exactly when each component of its boundary
is a torus. -/
theorem hasToroidalBoundary_iff_forall_component [CompactSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) :
    HasToroidalBoundary M ↔ ∀ y ∈ TopManifold.boundary 3 M,
      Nonempty (↥(connectedComponentIn (TopManifold.boundary 3 M) y) ≃ₜ Circle × Circle) :=
  ⟨fun h _ => h.nonempty_homeomorph_component, hasToroidalBoundary_of_forall_component hM⟩

section Smooth

open scoped Manifold

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [T2Space N]
  [SecondCountableTopology N] [IsManifold (𝓡∂ 3) 1 N] [CompactSpace N]

/-- The connected oriented 3-manifolds of `IsToroidalThreeManifold` are the compact ones with empty
or toroidal boundary. -/
theorem isToroidalThreeManifold_iff [ConnectedSpace N] (o : Manifold.Orientation (𝓡∂ 3) N) :
    IsToroidalThreeManifold N o ↔ HasToroidalBoundary N := by
  rw [hasToroidalBoundary_iff_forall_component
    (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨‹_›, ‹_›, ⟨‹_›⟩⟩),
    TopManifold.boundary_eq_modelBoundary]
  exact ⟨fun h => h.boundary_torus, fun h => ⟨‹_›, ‹_›, h⟩⟩

/-- A compact 3-manifold bounded by `C¹` embedded tori, as in the theory of Euler structures, has
empty or toroidal boundary. -/
theorem hasToroidalBoundary_of_hasTorusBoundary
    [SmoothEulerStructure.HasTorusBoundary (𝓡∂ 3) N] : HasToroidalBoundary N := by
  rw [hasToroidalBoundary_iff_forall_component
    (TopManifold.isTopologicalManifold_iff_nonempty_chartedSpace.2 ⟨‹_›, ‹_›, ⟨‹_›⟩⟩),
    TopManifold.boundary_eq_modelBoundary]
  intro x hx
  obtain ⟨e, -, -, he, hr⟩ :=
    SmoothEulerStructure.HasTorusBoundary.exists_embedding (I := 𝓡∂ 3) x hx
  exact ⟨(he.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

end Smooth

end

/-- **Example.**  The 3-torus has empty boundary. -/
theorem hasToroidalBoundary_torus3 : HasToroidalBoundary ((Circle × Circle) × Circle) :=
  hasToroidalBoundary_of_boundary_eq_empty TopManifold.boundary_torus_prod_circle

/-- **Example.**  The boundary of the solid torus is one torus. -/
theorem hasToroidalBoundary_solidTorus :
    HasToroidalBoundary (closedBall (0 : ℂ) 1 × Circle) := by
  refine ⟨1, ⟨(Homeomorph.setCongr TopManifold.boundary_solidTorus).trans ?_⟩⟩
  exact
    { toFun := fun p => (0, ⟨⟨(p.1.1 : ℂ), mem_sphere_zero_iff_norm.2 p.2⟩, p.1.2⟩)
      invFun := fun q => ⟨(⟨(q.2.1 : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe q.2.1).le⟩, q.2.2),
        Circle.norm_coe q.2.1⟩
      left_inv := fun p => rfl
      right_inv := fun q => Prod.ext (Subsingleton.elim _ _) rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- **Example.**  The boundary of the thickened torus `T² × [0, 1]` is two tori. -/
theorem hasToroidalBoundary_thickenedTorus :
    HasToroidalBoundary ((Circle × Circle) × unitInterval) := by
  let e : Fin 2 × (Circle × Circle) → ↥({p | p.2 = 0 ∨ p.2 = 1} :
      Set ((Circle × Circle) × unitInterval)) := fun q =>
    ⟨(q.2, if q.1 = 0 then 0 else 1), by
      by_cases h : q.1 = 0 <;> simp [h]⟩
  have he : Function.Bijective e := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, x'⟩ h
      have h1 := congrArg (fun z => z.1.1) h
      have h2 := congrArg (fun z => z.1.2) h
      fin_cases i <;> fin_cases j <;> simp_all [e]
    · rintro ⟨⟨x, t⟩, ht⟩
      rcases ht with ht | ht <;> obtain rfl : t = _ := ht
      · exact ⟨(0, x), Subtype.ext (by simp [e])⟩
      · exact ⟨(1, x), Subtype.ext (by simp [e])⟩
  have hcont : Continuous e := by
    refine Continuous.subtype_mk (continuous_snd.prodMk ?_) _
    exact (continuous_of_discreteTopology (f := fun i : Fin 2 => if i = 0 then (0 : unitInterval)
      else 1)).comp continuous_fst
  exact ⟨2, ⟨((Homeomorph.setCongr TopManifold.boundary_torus_prod_unitInterval).trans
    (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e he) hcont).symm)⟩⟩

/-- **Non-example.**  Only finitely many tori are allowed: the boundary of infinitely many disjoint
solid tori is not toroidal. -/
theorem not_hasToroidalBoundary_nat_prod_solidTorus :
    ¬ HasToroidalBoundary (ℕ × (closedBall (0 : ℂ) 1 × Circle)) := by
  rintro ⟨k, ⟨f⟩⟩
  have := f.symm.compactSpace
  have hfst : Continuous fun x : ↥(TopManifold.boundary 3
      (ℕ × (closedBall (0 : ℂ) 1 × Circle))) => x.1.1 := by fun_prop
  refine infinite_univ ((isCompact_range hfst).finite_of_discrete.subset fun n _ => ?_)
  refine ⟨⟨(n, ⟨1, by simp⟩, 1), (TopManifold.mem_boundary_iff_of_isOpenEmbedding
    (isOpenEmbedding_iff_isEmbedding_isOpenMap.2
      ⟨isEmbedding_prodMkRight n, fun U hU => by
        simpa [← singleton_prod] using (isOpen_discrete {n}).prod hU⟩) _).2 ?_⟩, rfl⟩
  simp [TopManifold.boundary_solidTorus]

/-- **Non-example.**  The boundary of the closed ball is a sphere, so it is not toroidal. -/
theorem not_hasToroidalBoundary_closedBall :
    ¬ HasToroidalBoundary (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  intro h
  obtain ⟨y, hy, he⟩ := exists_mem_boundary_closedBall3_isEmpty_homeomorph
  exact he.false (h.nonempty_homeomorph_component hy).some

end Manifold3
