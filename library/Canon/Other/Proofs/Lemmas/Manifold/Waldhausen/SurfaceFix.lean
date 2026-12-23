import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.FrameBand
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.CutCore
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceIso
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.MarkedSurfaceOfLevel
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.RimNullhomotopic
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BandSpread
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.IsotopicCut
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SurfaceIsotopy

/-!
# Moving a map of a cut surface to the identity

An isotopy of a surface relative to its rim spreads through the slab, damped in the height, to an
isotopy of the manifold relative to the boundary. A homeomorphism that fixes the path classes of
the boundary and keeps a π₁-injective surface fixes the path classes of the rim in each component,
so by rigidity of surfaces it can be moved relative to the boundary to the identity on the surface.

## Main results

* `Canon.CutFrame.exists_isIsotopicToIdRel_extension`
* `Canon.IsSmoothTwoSidedSurface.exists_isIsotopicToIdRel_eqOn_surface`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff unitInterval

namespace Canon

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

/-- A homeomorphism of the surface that is isotopic to the identity relative to the rim extends
to one of the manifold that is so relative to the boundary. -/
theorem CutFrame.exists_isIsotopicToIdRel_extension (D : CutFrame S) (hS : IsClosed S)
    {g : S ≃ₜ S} (hg : IsIsotopicToIdRel {x : S | (x : M) ∈ manifoldBoundary 3 M} g) :
    ∃ φ : M ≃ₜ M, IsIsotopicToIdRel (manifoldBoundary 3 M) φ ∧ ∀ x : S, φ x = g x := by
  have := isCompact_iff_compactSpace.1 hS.isCompact
  obtain ⟨G, hG, hGA⟩ := hg.exists_homotopy
  obtain ⟨φ, hφ, K, -, hKS⟩ := (D.surfaceBand hS).exists_spread G hG hGA
  exact ⟨φ, hφ, fun x => (K.apply_one x).symm.trans
    ((hKS 1 x).trans (congrArg Subtype.val (G.apply_one x)))⟩

variable [IsManifold (𝓡∂ 3) ∞ M]

/-- A homeomorphism that fixes the path classes of the boundary and keeps a π₁-injective surface,
each component of which meets the boundary, can be moved relative to the boundary to one that is
the identity on the surface. -/
theorem IsSmoothTwoSidedSurface.exists_isIsotopicToIdRel_eqOn_surface
    (hS : IsSmoothTwoSidedSurface S) (o : ManifoldOrientation (𝓡∂ 3) M) (D : CutFrame S)
    (hinj : IsPi1Injective S)
    (hmeet : ∀ x ∈ S, (connectedComponentIn S x ∩ manifoldBoundary 3 M).Nonempty)
    {f : M ≃ₜ M} (hf : FixesPathClasses (manifoldBoundary 3 M) (f : C(M, M)))
    (hfS : f '' S = S) :
    ∃ φ, IsIsotopicToIdRel (manifoldBoundary 3 M) φ ∧ EqOn (f.trans φ) id S := by
  have := hS.locallyConnectedSpace
  let fS : S ≃ₜ S := (f.image S).trans (Homeomorph.setCongr hfS)
  have hfSval : ∀ x, (fS x : M) = f x := fun x => rfl
  let A : Set S := {x : S | (x : M) ∈ manifoldBoundary 3 M}
  suffices hiso : IsIsotopicToIdRel A fS by
    obtain ⟨φ, hφ, hφS⟩ := D.exists_isIsotopicToIdRel_extension hS.1 hiso
    refine ⟨φ.symm, hφ.symm, fun x hx => ?_⟩
    show φ.symm (f x) = x
    rw [← hfSval ⟨x, hx⟩, ← hφS ⟨x, hx⟩, φ.symm_apply_apply]
  -- the components are kept
  have hkeep : ∀ z : S, fS z ∈ connectedComponent z := fun z => by
    obtain ⟨y, hy, hyb⟩ := hmeet z z.2
    rw [connectedComponentIn_eq_image z.2] at hy
    obtain ⟨y, hyz, rfl⟩ := hy
    have hy : fS y = y := Subtype.ext ((hfSval y).trans (hf.apply_eq hyb))
    have hsub := fS.continuous.image_connectedComponent_subset z ⟨y, hyz, hy⟩
    rw [connectedComponent_eq hyz, ← connectedComponent_eq hsub]
    exact mem_connectedComponent
  let C : ConnectedComponents S → Set S := fun i => ConnectedComponents.mk ⁻¹' {i}
  have hCopen : ∀ i, IsOpen (C i) := fun i => by
    obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe i
    show IsOpen (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z})
    rw [connectedComponents_preimage_singleton]
    exact isOpen_connectedComponent
  have hCiff : ∀ i x, x ∈ C i ↔ fS x ∈ C i := fun i x => by
    show ConnectedComponents.mk x = i ↔ ConnectedComponents.mk (fS x) = i
    rw [ConnectedComponents.coe_eq_coe'.2 (hkeep x)]
  refine isIsotopicToIdRel_of_clopens C hCopen
    (fun i i' hne => disjoint_left.2 fun x hx hx' => hne (hx.symm.trans hx'))
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨_, rfl⟩) (fun i => fS.subtype (hCiff i))
    (fun i x => rfl) fun i => ?_
  obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe i
  -- the component as a marked surface
  set K : Set M := connectedComponentIn S z
  have hCK : Subtype.val '' C (ConnectedComponents.mk z) = K := by
    show Subtype.val '' (ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk z}) = _
    rw [connectedComponents_preimage_singleton]
    exact (connectedComponentIn_eq_image z.2).symm
  let e : C (ConnectedComponents.mk z) ≃ₜ K :=
    (IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hCK)
  obtain ⟨P, h, -, hPb⟩ := (hS.component z).exists_markedSurface
    (hS.component z).1.isCompact o
  have hPbd : ∀ p : P.carrier, p ∈ P.boundary ↔ (h p : M) ∈ manifoldBoundary 3 M := fun p => by
    rw [← (hS.component z).mem_boundary_iff, ← hPb, h.injective.mem_set_image]
  have : ConnectedSpace K :=
    isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 z.2)
  have : ConnectedSpace P.carrier := h.symm.surjective.connectedSpace h.symm.continuous
  have hPne : P.boundary.Nonempty := by
    obtain ⟨y, hy, hyb⟩ := hmeet z z.2
    exact ⟨h.symm ⟨y, hy⟩, (hPbd _).2 (by rwa [h.apply_symm_apply])⟩
  let d : C (ConnectedComponents.mk z) ≃ₜ P.carrier := e.trans h.symm
  let g : P.carrier ≃ₜ P.carrier := d.symm.trans ((fS.subtype (hCiff _)).trans d)
  have hdval : ∀ x, (h (d x) : M) = ((x : S) : M) := fun x =>
    congrArg Subtype.val (h.apply_symm_apply (e x))
  have hg : FixesPathClasses P.boundary (g : C(_, _)) := by
    refine FixesPathClasses.mono (fun p hp => (hPbd p).1 hp) (FixesPathClasses.comap
      (j := ⟨fun p => (h p : M), continuous_subtype_val.comp h.continuous⟩)
      (Subtype.val_injective.comp h.injective) (fun p q γ δ hγδ => ?_) (fun p => ?_) hf)
    · refine (quotientHomeomorphEquiv h rfl rfl).injective
        ((hinj.connectedComponentIn z).quotient_map_injective _ _ ?_)
      induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
      induction δ using Path.Homotopic.Quotient.ind with | mk b => ?_
      exact hγδ
    · show f (h p : M) = h (d ((fS.subtype (hCiff _)) (d.symm p)))
      rw [hdval, show (h p : M) = h (d (d.symm p)) by rw [d.apply_symm_apply], hdval]
      rfl
  have hgi := (P.isIsotopicToIdRel_of_fixesPathClasses hPne hg).conj d.symm
  refine (?_ : IsIsotopicToIdRel (d.symm '' P.boundary) (fS.subtype (hCiff _))).mono
    fun (x : C _) (hx : ((x : S) : M) ∈ manifoldBoundary 3 M) =>
      show x ∈ d.symm '' P.boundary from
        ⟨d x, (hPbd _).2 ((hdval x).symm ▸ hx), d.symm_apply_apply x⟩
  convert hgi using 1
  ext x
  simp [g]

end Canon

end
