import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# The boundary circles of a surface

The boundary of a topological surface is covered by arcs, so each of its compact components is a
circle. In particular a properly embedded surface in a compact 3-manifold meets the boundary of
the 3-manifold in embedded circles.
-/

noncomputable section

open Set Topology WithLp

namespace Canon

/-- The bounding line of the half-plane. -/
def boundaryLine : C(ℝ, EuclideanHalfSpace 2) :=
  ⟨fun t => ⟨toLp 2 ![0, t], by simp⟩, by fun_prop⟩

/-- The boundary of a topological surface is covered by arcs. -/
theorem IsTopologicalManifoldWithBoundary.hasArcs_manifoldBoundary {S : Type*} [TopologicalSpace S]
    (h : IsTopologicalManifoldWithBoundary 2 S) : HasArcs (manifoldBoundary 2 S) := by
  intro x
  obtain ⟨e, he, he0⟩ := h.mem_manifoldBoundary_iff.mp x.2
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.mp e.open_target
  have hxV : (e x).val ∈ V := by
    have := e.map_source he
    rwa [← hVe] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV (e x).val hxV
  let φ := OpenPartialHomeomorph.univBall ((e x).val 1) δ (E := ℝ)
  have hφs : φ.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hφt : φ.target = Metric.ball ((e x).val 1) δ := OpenPartialHomeomorph.univBall_target _ hδ
  have hφm : ∀ t, φ t ∈ Metric.ball ((e x).val 1) δ := fun t => hφt ▸ φ.map_source (by simp [hφs])
  let γ : ℝ → EuclideanHalfSpace 2 := fun t => boundaryLine (φ t)
  have hγc : Continuous γ :=
    boundaryLine.continuous.comp (continuousOn_univ.mp (hφs ▸ φ.continuousOn))
  have hdist : ∀ w : EuclideanHalfSpace 2, w.val 0 = 0 →
      dist w.val (e x).val = dist (w.val 1) ((e x).val 1) := fun w hw => by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, hw, he0]
    simp [Real.sqrt_sq_eq_abs, Real.dist_eq]
  have hγt : ∀ t, γ t ∈ e.target := fun t => hVe ▸ hball (by
    rw [Metric.mem_ball, hdist _ (by simp [γ, boundaryLine])]
    simpa [γ, boundaryLine] using hφm t)
  have hmem : ∀ t, e.symm (γ t) ∈ manifoldBoundary 2 S := fun t =>
    h.mem_manifoldBoundary_iff.mpr
      ⟨e, e.map_target (hγt t), by rw [e.right_inv (hγt t)]; simp [γ, boundaryLine]⟩
  have hzero : ∀ p : manifoldBoundary 2 S, (p : S) ∈ e.source → (e p).val 0 = 0 := fun p hp =>
    mem_manifoldBoundary_halfSpace_iff.mp
      ((OpenPartialHomeomorph.mem_manifoldBoundary_iff e hp).mp p.2)
  let g : ℝ → manifoldBoundary 2 S := fun t => ⟨e.symm (γ t), hmem t⟩
  -- the image of an open set is cut out by the coordinate
  have himage : ∀ U : Set ℝ, g '' U = {p : manifoldBoundary 2 S |
      (p : S) ∈ e.source ∧ (e p).val 1 ∈ φ '' U} := by
    intro U
    ext p
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨e.map_target (hγt t), t, ht, ?_⟩
      show φ t = (e (e.symm (γ t))).val 1
      rw [e.right_inv (hγt t)]
      simp [γ, boundaryLine]
    · rintro ⟨hp, t, ht, hpt⟩
      refine ⟨t, ht, Subtype.ext ?_⟩
      show e.symm (γ t) = p
      rw [← e.left_inv hp]
      congr 1
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      · simpa [γ, boundaryLine] using (hzero p hp).symm
      · simpa [γ, boundaryLine] using hpt
  have hgc : Continuous g := (e.continuousOn_symm.comp_continuous hγc hγt).subtype_mk _
  have hgi : Function.Injective g := fun s t hst => by
    have := e.symm.injOn (hγt s) (hγt t) (congrArg Subtype.val hst)
    exact φ.injOn (by simp [hφs]) (by simp [hφs]) (by
      simpa [γ, boundaryLine] using congrArg (fun w : EuclideanHalfSpace 2 => w.val 1) this)
  refine ⟨g, .of_continuous_injective_isOpenMap hgc hgi fun U hU => ?_, ?_⟩
  · rw [himage]
    have hopen : IsOpen (φ '' U) := φ.isOpen_image_of_subset_source hU (by simp [hφs])
    have hc : ContinuousOn (fun p : manifoldBoundary 2 S => (e p).val 1)
        ((↑) ⁻¹' e.source) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp
        continuous_subtype_val).comp_continuousOn
        (e.continuousOn.comp continuous_subtype_val.continuousOn fun p hp => hp)
    exact hc.isOpen_inter_preimage (e.open_source.preimage continuous_subtype_val) hopen
  · rw [← image_univ, himage]
    refine ⟨he, φ.symm ((e x).val 1), mem_univ _, ?_⟩
    exact φ.right_inv (hφt ▸ Metric.mem_ball_self hδ)

/-- The boundary of a compact surface has finitely many components, each of them an open and
closed circle. -/
theorem IsTopologicalManifoldWithBoundary.boundary_circles {S : Type*} [TopologicalSpace S]
    [CompactSpace S] (h : IsTopologicalManifoldWithBoundary 2 S) :
    Finite (ConnectedComponents (manifoldBoundary 2 S)) ∧
      ∀ x : manifoldBoundary 2 S, IsClopen (connectedComponent x) ∧
        Nonempty (connectedComponent x ≃ₜ Circle) := by
  have := h.t2Space
  have : CompactSpace (manifoldBoundary 2 S) :=
    isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  have hA := h.hasArcs_manifoldBoundary
  have := hA.locallyConnectedSpace
  exact ⟨inferInstance, hA.connectedComponent_circle⟩

/-- A properly embedded surface meets the boundary in a set with arcs through all its points. -/
theorem IsProperlyEmbeddedSurface.hasArcs_preimage_boundary {M : Type*} [TopologicalSpace M]
    {S : Set M} (hS : IsProperlyEmbeddedSurface S) :
    HasArcs (Subtype.val ⁻¹' S : Set (manifoldBoundary 3 M)) := by
  set K : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' S
  -- the boundary of the surface is where it meets the boundary
  have hb : ∀ w : S, w ∈ manifoldBoundary 2 S ↔ (w : M) ∈ manifoldBoundary 3 M := fun w => by
    refine ⟨fun hw => (hS.boundary_eq ▸ mem_image_of_mem _ hw : (w : M) ∈ S ∩ _).2, fun hw => ?_⟩
    obtain ⟨w', hw', he⟩ : (w : M) ∈ Subtype.val '' manifoldBoundary 2 S := by
      rw [hS.boundary_eq]
      exact ⟨w.2, hw⟩
    rwa [← Subtype.ext he]
  let φ : manifoldBoundary 2 S ≃ₜ K :=
    { toFun := fun w => ⟨⟨w.1.1, (hb w.1).mp w.2⟩, w.1.2⟩
      invFun := fun p => ⟨⟨p.1.1, p.2⟩, (hb _).mpr p.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact hS.isSurface.hasArcs_manifoldBoundary.of_homeomorph φ

/-- A properly embedded surface in a compact Hausdorff space meets the boundary in embedded
circles. -/
theorem IsProperlyEmbeddedSurface.exists_boundary_circle {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] {S : Set M} (hS : IsProperlyEmbeddedSurface S)
    {z : manifoldBoundary 3 M} (hz : (z : M) ∈ S) :
    ∃ c : C(Circle, manifoldBoundary 3 M), IsEmbedding c ∧
      range c = connectedComponentIn (Subtype.val ⁻¹' S) z := by
  set K : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' S
  have hK : HasArcs K := hS.hasArcs_preimage_boundary
  have : CompactSpace (manifoldBoundary 3 M) := isCompact_iff_compactSpace.mp
    (isClosed_manifoldBoundary.isCompact)
  have : CompactSpace K := isCompact_iff_compactSpace.mp
    (hS.isClosed.preimage continuous_subtype_val).isCompact
  obtain ⟨-, ⟨ψ⟩⟩ := hK.connectedComponent_circle ⟨z, hz⟩
  refine ⟨⟨fun u => ((ψ.symm u).1 : K).1, by fun_prop⟩,
    (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal).comp ψ.symm.isEmbedding, ?_⟩
  rw [connectedComponentIn_eq_image (show z ∈ K from hz)]
  ext p
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨(ψ.symm u).1, (ψ.symm u).2, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨ψ ⟨q, hq⟩, by simp⟩

end Canon

end
