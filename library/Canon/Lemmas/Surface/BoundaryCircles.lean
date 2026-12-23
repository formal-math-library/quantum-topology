/-
The boundary of a compact surface is a union of circles.
-/
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.Topology.LineOrCircle
import Canon.Surface.BoundaryComponents

/-!
# The boundary circles of a compact surface

The boundary of a compact surface is a closed manifold of dimension one.  Its components are
circles, and there are finitely many of them.

## Main results

* `OpenArc.nonempty_homeomorph_fin_prod_circle`: a compact space covered by open arcs is a finite
  union of circles.
* `Surface.nonempty_boundary_homeomorph`: the boundary of a compact surface is the disjoint union of
  `Surface.numBoundaryComponents` circles.
-/

open Set Topology

/-- A compact Hausdorff space with a countable basis in which every point lies in an open arc is the
disjoint union of finitely many circles. -/
theorem OpenArc.nonempty_homeomorph_fin_prod_circle {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X]
    (h : ∀ x : X, ∃ g : ℝ → X, IsOpenEmbedding g ∧ x ∈ range g) :
    Nonempty (X ≃ₜ Fin (Nat.card (ConnectedComponents X)) × Circle) := by
  have hsub : ∀ x y : X, y ∈ connectedComponent x → ∃ g : ℝ → X, IsOpenEmbedding g ∧
      y ∈ range g ∧ range g ⊆ connectedComponent x := fun x y hy => by
    obtain ⟨g, hg, hy'⟩ := h y
    refine ⟨g, hg, hy', ?_⟩
    rw [connectedComponent_eq hy]
    exact (isPreconnected_range hg.continuous).subset_connectedComponent hy'
  have hopen : ∀ x : X, IsOpen (connectedComponent x) := fun x =>
    isOpen_iff_forall_mem_open.2 fun y hy =>
      let ⟨g, hg, hy', hgx⟩ := hsub x y hy
      ⟨range g, hgx, hg.isOpen_range, hy'⟩
  have : DiscreteTopology (ConnectedComponents X) :=
    ConnectedComponents.discreteTopology_iff.2 hopen
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  have hcirc : ∀ x : X, Nonempty (connectedComponent x ≃ₜ Circle) := fun x => by
    have : ConnectedSpace (connectedComponent x) :=
      Subtype.connectedSpace isConnected_connectedComponent
    have : CompactSpace (connectedComponent x) :=
      isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    refine (OpenArc.nonempty_homeomorph_real_or_circle fun y => ?_).resolve_left fun ⟨e⟩ =>
      not_compactSpace_iff.2 (inferInstance : NoncompactSpace ℝ) e.compactSpace
    obtain ⟨g, hg, ⟨t, ht⟩, hgx⟩ := hsub x y y.2
    exact ⟨fun t => ⟨g t, hgx ⟨t, rfl⟩⟩,
      .of_comp _ (hopen x).isOpenEmbedding_subtypeVal hg, t, Subtype.ext ht⟩
  choose s hs using ConnectedComponents.surjective_coe (α := X)
  let r := (Finite.equivFin (ConnectedComponents X)).symm
  let e := fun x => (hcirc x).some.symm
  let f : Fin (Nat.card (ConnectedComponents X)) × Circle → X := fun p => e (s (r p.1)) p.2
  have hf : ∀ p, ConnectedComponents.mk (f p) = r p.1 := fun p =>
    (ConnectedComponents.coe_eq_coe'.2 (e (s (r p.1)) p.2).2).trans (hs _)
  refine ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨?_, fun x => ?_⟩)
    (continuous_prod_of_discrete_left.2 fun i =>
      continuous_subtype_val.comp (e (s (r i))).continuous)).symm⟩
  · rintro ⟨i, z⟩ ⟨j, w⟩ hij
    obtain rfl : i = j := r.injective ((hf _).symm.trans ((congrArg _ hij).trans (hf _)))
    exact congrArg _ ((e (s (r i))).injective (Subtype.ext hij))
  · have hx : x ∈ connectedComponent (s (r (r.symm x))) :=
      ConnectedComponents.coe_eq_coe'.1 (by rw [hs, r.apply_symm_apply])
    exact ⟨(r.symm x, (e _).symm ⟨x, hx⟩), congrArg Subtype.val ((e _).apply_symm_apply _)⟩

namespace Surface

open TopManifold

/-- **The boundary of a compact surface** is the disjoint union of `Surface.numBoundaryComponents`
circles. -/
theorem nonempty_boundary_homeomorph {S : Type*} [TopologicalSpace S] [CompactSpace S]
    (h : IsTopologicalManifold 2 S) :
    Nonempty (boundary 2 S ≃ₜ Fin (numBoundaryComponents S) × Circle) := by
  have := h.secondCountableTopology
  have := h.t2Space
  have : CompactSpace (boundary 2 S) := isCompact_iff_compactSpace.1
    (isClosed_boundary_of_forall_exists_chart fun x => h.exists_halfSpace_chart x).isCompact
  refine OpenArc.nonempty_homeomorph_fin_prod_circle fun x => ?_
  obtain ⟨ψ, hψ⟩ := exists_chart_boundary (n := 1) x
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 ψ.open_target _ (ψ.map_source hψ)
  let b := OpenPartialHomeomorph.univBall (ψ x) r
  have hs : (b.trans ψ.symm).source = univ := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.univBall_source, univ_inter]
    refine eq_univ_of_forall fun y => hball ?_
    rw [← OpenPartialHomeomorph.univBall_target _ hr]
    exact b.map_source (by simp [b])
  let e : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  exact ⟨b.trans ψ.symm ∘ e, ((b.trans ψ.symm).isOpenEmbedding hs).comp
    e.toHomeomorph.isOpenEmbedding, 0, by simp [b, ψ.left_inv hψ]⟩

end Surface
