/-
Oriented topological 3-manifolds are orientable in the other part of the library.
-/
import Canon.Bridge.Proofs.KneserMilnor.TopOrientation
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.OrientationTransport
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Topology.ThreeManifold.Moise.Proofs

/-!
# Orientations of topological 3-manifolds in the two parts of the library

An orientation in the sense of local homology gives an atlas of the interior whose changes have
local degree one, through a smooth structure of the interior.

## Main results

* `NormalSurfaces.Haken.isOrientableManifold_of_orientation`.
-/

open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken

/-- An oriented topological 3-manifold is orientable in the other part of the library. -/
theorem isOrientableManifold_of_orientation {M : Type} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (o : TopManifold.Orientation 3 M) :
    Canon.IsOrientableManifold 3 M := by
  have := hM.t2Space
  have := hM.secondCountableTopology
  obtain ⟨cs, hsm⟩ := Manifold3.exists_smoothStructure_halfSpace hM
  let := cs
  let U : Opens M := ⟨_, KneserMilnor.isOpen_manifoldInterior hM⟩
  have hUeq : (U : Set M) = Canon.manifoldInterior 3 M := by
    rw [← hM.compl_boundary_eq_other]
    exact Set.ext fun x => ⟨fun hx => hx, fun hx => fun {_} => hx⟩
  rw [TopManifold.other_manifoldInterior_eq_modelInterior] at hUeq
  have : BoundarylessManifold (𝓡∂ 3) U := ⟨fun x =>
    (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph _ x).2 (by
      obtain ⟨e, he⟩ :=
        (Brouwer.isInteriorPoint_iff_exists_openPartialHomeomorph (𝓡∂ 3) x.1).1
        (hUeq.subset x.2)
      exact ⟨e.subtypeRestr ⟨x⟩, by simpa using he⟩)⟩
  have : IsManifold (𝓡∂ 3) 1 U := IsManifold.of_le (n := ∞) (by simp)
  have hρ : Nonempty (TopManifold.ROrientation ℤ 3 U) := by
    refine ⟨⟨o.toFun, fun x => ?_⟩⟩
    obtain ⟨V, hV, hxV, z, hz⟩ := KneserMilnor.isLocallyConsistent_orientation o x
    exact ⟨V, hV, hxV, z, fun y hy => by rw [hz y hy]; exact (o.toFun y).span_eq_top, hz⟩
  have hB : Manifold.IsOrientableB (𝓡∂ 3) U :=
    Manifold.isOrientableB_iff_nonempty_rOrientation.2
      (by rw [finrank_euclideanSpace_fin]; exact hρ)
  obtain ⟨-, A, hA, hA'⟩ := Bridge.isOrientableManifold_of_isOrientableB_halfSpace hB
  have hi : IsOpenEmbedding (Subtype.val : U → M) := U.2.isOpenEmbedding_subtypeVal
  refine ⟨hM.toOther, (fun e => e.lift_openEmbedding hi) '' A, fun x hx => ?_, ?_⟩
  · have hxU : x ∈ U := by
      rw [← SetLike.mem_coe, hUeq, ← TopManifold.other_manifoldInterior_eq_modelInterior]
      exact hx
    obtain ⟨e, he, hxe⟩ := hA ⟨x, hxU⟩ (by
      rw [TopManifold.other_manifoldInterior_eq_modelInterior]
      exact BoundarylessManifold.isInteriorPoint)
    exact ⟨_, mem_image_of_mem _ he, ⟨x, hxU⟩, hxe, rfl⟩
  · rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩ _ ⟨⟨y, hy, rfl⟩, ⟨z, hz, hyz⟩⟩
    obtain rfl : z = y := Subtype.ext hyz
    have h := hA' e he e' he' z ⟨hy, hz⟩
    rw [show (e.lift_openEmbedding hi) z.1 = e z from e.lift_openEmbedding_apply hi,
      OpenPartialHomeomorph.lift_openEmbedding_toFun, OpenPartialHomeomorph.lift_openEmbedding_symm]
    rwa [← Function.comp_assoc, Function.extend_comp Subtype.val_injective]

end NormalSurfaces.Haken
