/-
The boundary of a compact 3-manifold whose interior is hyperbolic of finite volume.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold3.ToroidalBoundaryComponents
import Canon.Manifold3.GromovNorm.Proofs.Ends.BoundaryEnd
import Canon.Manifold3.GromovNorm.Proofs.Ends.CuspEnd
import Canon.Manifold3.GromovNorm.Proofs.Ends.TorusRecognition
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Open.EuclideanSubset
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.BoundarySurface
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The boundary of a compact manifold with hyperbolic interior

Let the interior of a compact 3-manifold `M` be homeomorphic to an orientable hyperbolic manifold
of finite volume.  The end of a boundary component lies in a cusp, so the component is a closed
orientable surface homotopy equivalent to the torus, hence a torus.  If the interior is compact it
is closed and dense, so there is no boundary.

Route: `M` is carried to a space in the first universe by an embedding in bounded sequences, as
the classification of surfaces is stated there.

## Main results

* `Manifold3.GromovThurston.hasToroidalBoundary_of_interior_homeomorph`: the boundary consists of
  tori.
* `Manifold3.GromovThurston.boundary_eq_empty_of_compactSpace`: it is empty for a compact
  interior.
-/

noncomputable section

open Set Topology

universe u v

namespace Manifold3.GromovThurston

/-- The space of a structure with orientation preserving group is an orientable manifold. -/
theorem isOrientableManifold_of_le {X : Type*} [TopologicalSpace X]
    (S : Hyperbolic.CompleteStructure X) (hΓ : S.Γ ≤ Hyperbolic.orientationPreserving) :
    Canon.IsOrientableManifold 3 X := by
  obtain ⟨hT, hsc⟩ := S.t2Space_and_secondCountableTopology
  refine Canon.UpperHalfSpace3.isOrientableManifold_of_forall_smul
    (q := S.proj ∘ Hyperbolic.UpperHalfSpace.toOther.toHomeomorph.symm)
    (S.proj_isCoveringMap.isLocalHomeomorph.comp
      Hyperbolic.UpperHalfSpace.toOther.toHomeomorph.symm.isLocalHomeomorph)
    (S.proj_surj.comp Hyperbolic.UpperHalfSpace.toOther.toHomeomorph.symm.surjective)
    fun p p' hp => ?_
  obtain ⟨q, rfl⟩ := Hyperbolic.UpperHalfSpace.toOther.surjective p
  obtain ⟨q', rfl⟩ := Hyperbolic.UpperHalfSpace.toOther.surjective p'
  have hq : S.proj q = S.proj q' := by simpa using hp
  obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 hq.symm
  obtain ⟨A, rfl⟩ := hΓ hγ
  refine ⟨A, (Hyperbolic.UpperHalfSpace.toOther_smul A q').symm.trans
      (congrArg Hyperbolic.UpperHalfSpace.toOther hγq),
    fun y => ?_⟩
  obtain ⟨r, rfl⟩ := Hyperbolic.UpperHalfSpace.toOther.surjective y
  rw [← Hyperbolic.UpperHalfSpace.toOther_smul]
  simpa using (show S.proj (A • r) = S.proj r from S.proj_apply_of_mem hγ r)

/-- A manifold with orientable interior is orientable. -/
theorem isOrientableManifold_of_manifoldInterior {n : ℕ} [NeZero n] {M : Type*}
    [TopologicalSpace M] (hM : Canon.IsTopologicalManifoldWithBoundary n M)
    [Nonempty (Canon.manifoldInterior n M)]
    (ho : Canon.IsOrientableManifold n (Canon.manifoldInterior n M)) :
    Canon.IsOrientableManifold n M := by
  obtain ⟨-, A, hA, hA'⟩ := ho
  let c := Canon.isOpen_manifoldInterior.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    ((↑) : Canon.manifoldInterior n M → M)
  refine ⟨hM, (fun e => c.symm.trans e) '' A, fun x hx => ?_, ?_⟩
  · have hint : (⟨x, hx⟩ : Canon.manifoldInterior n M) ∈
        Canon.manifoldInterior n (Canon.manifoldInterior n M) := by
      obtain ⟨e, he⟩ := id hx
      exact ⟨c.trans e, by simp [c, he]⟩
    obtain ⟨e, he, hxe⟩ := hA _ hint
    refine ⟨_, mem_image_of_mem _ he, ?_⟩
    have hcx : c.symm x = ⟨x, hx⟩ := c.left_inv (x := ⟨x, hx⟩) (by simp [c])
    simp [c, hx] at hcx ⊢
    rwa [hcx]
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ x ⟨hx, hx'⟩
    obtain ⟨y, rfl⟩ : ∃ y : Canon.manifoldInterior n M, (y : M) = x :=
      ⟨⟨x, by simpa [c] using hx.1⟩, rfl⟩
    simp only [c, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe, mem_inter_iff,
      mem_preimage, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hx hx'
    convert hA' e he e' he' y ⟨hx.2, hx'.2⟩ using 2
    · ext v : 1
      simp [c, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
    · simp [c, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

variable {X : Type v} [TopologicalSpace X] (S : Hyperbolic.CompleteStructure X)

/-- A boundary component of a compact manifold in the first universe with interior `X` is a
torus. -/
theorem nonempty_homeomorph_torus_connectedComponent
    (hΓ : S.Γ ≤ Hyperbolic.orientationPreserving) (hvol : S.volume ≠ ⊤) {M : Type}
    [TopologicalSpace M] [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (ψ : ↥(TopManifold.boundary 3 M)ᶜ ≃ₜ X) (x : TopManifold.boundary 3 M) :
    Nonempty (connectedComponent x ≃ₜ Circle × Circle) := by
  obtain ⟨k, ⟨c⟩⟩ := S.exists_cuspBasis_of_le hΓ hvol.lt_top
  obtain ⟨g, a, b, hc⟩ := c.isCuspBasis.exists_isCuspCoordinates
  have hMo : Canon.IsOrientableManifold 3 M := by
    have hint := hM.compl_boundary_eq_other
    have : Nonempty (Canon.manifoldInterior 3 M) :=
      ⟨Homeomorph.setCongr hint (ψ.symm (S.proj (Hyperbolic.UpperHalfSpace.mk 0 1 one_pos)))⟩
    exact isOrientableManifold_of_manifoldInterior hM.toOther
      ((isOrientableManifold_of_le S hΓ).of_homeomorph
        (ψ.symm.trans (Homeomorph.setCongr hint)))
  have key : ∀ y : Canon.manifoldBoundary 3 M,
      Canon.IsOrientableManifold 2 (connectedComponent y) ∧
        Canon.manifoldInterior 2 (connectedComponent y) = univ := fun y =>
    ⟨hMo.isOrientableManifold_boundaryComponent y,
      (hMo.isClosedTopologicalManifold_boundaryComponent y).interior_eq_univ⟩
  rw [← hM.boundary_eq_other] at key
  obtain ⟨hcpt, e, he, hcl⟩ := exists_end_of_boundaryComponent hM ψ x
  have : ConnectedSpace (connectedComponent x) :=
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  obtain ⟨φ⟩ := nonempty_homotopyEquiv_torus_of_end hc he hcl
  exact nonempty_homeomorph_torus (key x).1 (key x).2 φ

/-- A compact manifold whose interior is an orientable hyperbolic manifold of finite volume has
empty or toroidal boundary. -/
theorem hasToroidalBoundary_of_interior_homeomorph
    (hΓ : S.Γ ≤ Hyperbolic.orientationPreserving) (hvol : S.volume ≠ ⊤) {M : Type u}
    [TopologicalSpace M] [CompactSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (ψ : ↥(TopManifold.boundary 3 M)ᶜ ≃ₜ X) : HasToroidalBoundary M := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty M
  let h : M ≃ₜ range f := hf.toHomeomorph
  have : CompactSpace (range f) := h.compactSpace
  have hN : TopManifold.IsTopologicalManifold 3 (range f) :=
    .ofOther (hM.toOther.of_homeomorph h)
  have hb : h '' TopManifold.boundary 3 M = TopManifold.boundary 3 (range f) :=
    TopManifold.image_boundary h
  have hb' : h '' (TopManifold.boundary 3 M)ᶜ = (TopManifold.boundary 3 (range f))ᶜ := by
    rw [image_compl_eq h.bijective, hb]
  have hT : HasToroidalBoundary (range f) := by
    refine hasToroidalBoundary_of_forall_component hN fun x hx => ?_
    obtain ⟨φ⟩ := nonempty_homeomorph_torus_connectedComponent S hΓ hvol hN
      (((h.image _).trans (Homeomorph.setCongr hb')).symm.trans ψ) ⟨x, hx⟩
    exact ⟨(Homeomorph.setCongr (connectedComponentIn_eq_image hx)).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans φ)⟩
  obtain ⟨k, ⟨φ⟩⟩ := hT
  exact ⟨k, ⟨((h.image _).trans (Homeomorph.setCongr hb)).trans φ⟩⟩

/-- A compact manifold with compact interior has empty boundary. -/
theorem boundary_eq_empty_of_compactSpace {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M)
    [CompactSpace ↥(TopManifold.boundary 3 M)ᶜ] : TopManifold.boundary 3 M = ∅ := by
  have := hM.t2Space
  have hd := TopManifold.dense_compl_boundary_of_forall_exists_chart hM.exists_halfSpace_chart
  have hc : IsClosed (TopManifold.boundary 3 M)ᶜ :=
    (isCompact_iff_compactSpace.2 inferInstance).isClosed
  rw [← compl_compl (TopManifold.boundary 3 M), ← hc.closure_eq, hd.closure_eq, compl_univ]

end Manifold3.GromovThurston

end
