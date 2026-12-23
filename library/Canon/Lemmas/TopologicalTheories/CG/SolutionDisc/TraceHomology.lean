/-
The trace over a filling of the sphere without first homology.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.TraceSphere
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.HandleNhd
import Canon.Lemmas.Knot.Solvable.SpliceGluedHomology
import Canon.Lemmas.TopManifold.OrientationCriterion

/-!
# The trace is connected, oriented and without first homology

Attaching a handle along a tube in the boundary of a compact connected oriented 4-manifold without
first homology gives such a manifold, and open pieces of the interior off the disc stay off the
surface.

Route: Mayer–Vietoris for the two collared pieces, and the orientability criterion.

## Main results

* `FarTopology.CG.connectedSpace_trace`, `FarTopology.CG.subsingleton_homologyOne_trace`,
  `FarTopology.CG.nonempty_orientation_trace`.
* `FarTopology.CG.isOpenEmbedding_trace_comp`.
-/

open CategoryTheory AlgebraicTopology Set Metric Topology Function
open TopManifold TopManifold.SolidTorusGluing SingularHomology
open scoped Manifold

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q] [CompactSpace Q]
  {e : C(Sphere₃, Q)}

omit [CompactSpace Q] in
/-- The trace of a connected space is connected. -/
theorem connectedSpace_trace [ConnectedSpace Q] :
    ConnectedSpace (Glued (e ∘ T.circleTubeMap) handleTorus) := by
  have : ConnectedSpace Handle :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall (0 : ℂ × ℂ) 1).isConnected ⟨0, by simp⟩)
  exact connectedSpace_glued

/-- **The trace has no first homology.** -/
theorem subsingleton_homologyOne_trace (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q)
    (h1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Q))) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (Glued (e ∘ T.circleTubeMap) handleTorus))) := by
  set M₀ := ModuleCat.of ℤ (ULift.{0} ℤ)
  have hτ := T.isOpenEmbedding_circleTubeMap
  have hj : IsEmbedding (e ∘ T.circleTubeMap) := he.comp hτ.isEmbedding
  have hH := isTopologicalManifold_handle
  have := contractibleSpace_handle
  have : PathConnectedSpace ↥(closedBall (0 : ℂ) 1) := isPathConnected_iff_pathConnectedSpace.1
    ((convex_closedBall (0 : ℂ) 1).isPathConnected ⟨0, by simp⟩)
  let κ : C(Circle × ↥(closedBall (0 : ℂ) 1), Circle × ℂ) := ⟨fun p => (p.1, p.2.1), by fun_prop⟩
  have hκ : IsEmbedding κ := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  let s₁ := e.comp (T.circleTubeMap.comp κ)
  let s₂ := handleTorus.comp κ
  have hr₁ : range s₁ = e '' (T.circleTubeMap '' {u | ‖u.2‖ ≤ 1}) := by
    rw [← image_comp, ← range_seam]
    rfl
  have hr₂ : range s₂ = range (seam handleTorus) := rfl
  obtain ⟨Q₁, hQ₁, hsQ₁, hd₁⟩ := exists_seamNhd hQ he heb hτ
  obtain ⟨Q₂, hQ₂, hsQ₂, hd₂⟩ := exists_handleTorus_nhd
  have hcov : range (inlMap (e ∘ T.circleTubeMap) handleTorus) ∪
      range (inrMap (e ∘ T.circleTubeMap) handleTorus) = univ :=
    eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).imp
      (fun ⟨p, hp⟩ => ⟨p, hp.symm⟩) fun ⟨q, hq⟩ => ⟨q, hq.symm⟩
  obtain ⟨hgen, -, -⟩ := homology_of_pieces M₀
    (isClosedEmbedding_inlMap hQ hj hH isEmbedding_handleTorus)
    (isClosedEmbedding_inrMap hQ hj hH isEmbedding_handleTorus) hcov (s₁ := s₁) (s₂ := s₂)
    (he.comp (hτ.isEmbedding.comp hκ))
    (fun p => GluedSpace.inl_seam (a := seam (e ∘ T.circleTubeMap)) (b := seam handleTorus) p)
    (fun x y h => by
      obtain ⟨u, hu, rfl, rfl⟩ :=
        (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 h
      exact ⟨(u.1, ⟨u.2, mem_closedBall_zero_iff.2 hu⟩), rfl, rfl⟩)
    hQ₁ hQ₂ (hr₁ ▸ hsQ₁) (hr₂ ▸ hsQ₂) (hr₁ ▸ hd₁) (hr₂ ▸ hd₂)
  have h1H := subsingleton_singularHomology_of_contractibleSpace M₀ one_ne_zero Handle
  refine ⟨fun x y => ?_⟩
  obtain ⟨a, b, rfl⟩ := hgen x
  obtain ⟨c, d, rfl⟩ := hgen y
  rw [h1.elim a c, h1H.elim b d]

omit [CompactSpace Q] in
/-- An open subspace of the interior stays open in the trace. -/
theorem isOpenEmbedding_trace_comp (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) {U : Type} [TopologicalSpace U] {f : U → Q}
    (hf : IsOpenEmbedding f) (hfb : ∀ x, f x ∉ boundary 4 Q) :
    IsOpenEmbedding fun x => inlMap (e ∘ T.circleTubeMap) handleTorus (f x) := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hs : range (e ∘ T.circleTubeMap) ⊆ boundary 4 Q :=
    (range_comp_subset_range _ _).trans heb.subset
  have ho : IsOpen (boundary 4 Q)ᶜ :=
    (isClosed_boundary_of_forall_exists_chart hQ.exists_halfSpace_chart).isOpen_compl
  exact (isOpenEmbedding_inlMap_interior hQ hj hs isTopologicalManifold_handle
    isEmbedding_handleTorus).comp
      (IsOpenEmbedding.of_comp (fun x => (⟨f x, hfb x⟩ : ↥(boundary 4 Q)ᶜ))
        ho.isOpenEmbedding_subtypeVal hf)

/-- **The trace is orientable.** -/
theorem nonempty_orientation_trace [ConnectedSpace Q] (hQ : IsTopologicalManifold 4 Q)
    (he : IsEmbedding e) (heb : range e = boundary 4 Q) (o : Orientation 4 Q)
    (h1 : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Q))) :
    Nonempty (Orientation 4 (Glued (e ∘ T.circleTubeMap) handleTorus)) := by
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  have hs : range (e ∘ T.circleTubeMap) ⊆ boundary 4 Q :=
    (range_comp_subset_range _ _).trans heb.subset
  have hP := isTopologicalManifold_glued hQ hj hs isTopologicalManifold_handle
    isEmbedding_handleTorus range_handleTorus_subset
  have := connectedSpace_trace (e := e) (T := T)
  have hP1 := subsingleton_homologyOne_trace (T := T) hQ he heb h1
  exact nonempty_orientation_of_surjective_homology hP hQ o (inlMap _ _)
    (isOpenEmbedding_inlMap_interior hQ hj hs isTopologicalManifold_handle isEmbedding_handleTorus)
    fun y => ⟨0, hP1.elim _ _⟩

end FarTopology.CG
