/-
Every compact oriented one-manifold is a disjoint union of circles and intervals.
-/
import Canon.Bordism.OpenClosed.Category
import Canon.Bordism.OpenClosed.DiffeomorphismClass
import Canon.Lemmas.Manifold.OneManifold.Boundary
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SumElimDiffeomorph
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Words are all objects

Every compact oriented one-manifold has finitely many components, each of which is a circle or
an interval.  So it is diffeomorphic to the standard one-manifold of a finite sequence, and
isomorphic to it in the open-closed cobordism category.

## Main results

* `CompactOrientedCurve.exists_diffeomorph_ofSeq_preserves`: the diffeomorphism.
* `CompactOrientedCurve.nonempty_iso_ofSeq`: the isomorphism.
-/

open Set Function Manifold CategoryTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace CompactOrientedCurve

/-- A connected compact oriented one-manifold is the standard circle or the standard interval. -/
theorem exists_diffeomorph_ofFin_preserves (X : CompactOrientedCurve) [ConnectedSpace X.carrier] :
    ∃ (a : Fin 2) (e : (ofFin a).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier),
      (ofFin a).orientation.Preserves X.orientation e := by
  by_cases h : ∃ p : X.carrier, (𝓡∂ 1).IsBoundaryPoint p
  · obtain ⟨p, hp⟩ := h
    exact ⟨1, exists_diffeomorph_icc_preserves X.orientation hp⟩
  · exact ⟨0, exists_diffeomorph_overHalfSpace_circle_preserves X.orientation (not_exists.1 h)⟩

/-- The union of a finite set of components of a one-manifold is the image of a standard
one-manifold under an orientation-preserving open embedding. -/
theorem exists_embedding_ofSeq (X : CompactOrientedCurve)
    (S : Finset (ConnectedComponents X.carrier)) :
    ∃ (l : List (Fin 2)) (f : (ofSeq l).carrier → X.carrier),
      IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ f ∧ Injective f ∧
        range f = ConnectedComponents.mk ⁻¹' S ∧
        (ofSeq l).orientation.Preserves X.orientation f := by
  classical
  have : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 1) X.carrier
  induction S using Finset.induction_on with
  | empty =>
    have : IsEmpty (ofSeq []).carrier := inferInstanceAs (IsEmpty empty.carrier)
    exact ⟨[], isEmptyElim, fun x => isEmptyElim x, fun x => isEmptyElim x,
      by simp [range_eq_empty], fun x => isEmptyElim x⟩
  | insert c S hc ih =>
    obtain ⟨l, f, hf, hfi, hfr, hfp⟩ := ih
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    let U : TopologicalSpace.Opens X.carrier :=
      ⟨connectedComponent x, isOpen_connectedComponent⟩
    have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
    have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
    let C : CompactOrientedCurve :=
      { carrier := U
        orientation := X.orientation.restrictOpens U }
    have : ConnectedSpace C.carrier := inferInstanceAs (ConnectedSpace U)
    obtain ⟨a, e, he⟩ := exists_diffeomorph_ofFin_preserves C
    set g : (ofFin a).carrier → X.carrier := fun y => (e y : U) with hg
    have hgr : range g = ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} := by
      rw [connectedComponents_preimage_singleton]
      ext z
      exact ⟨fun ⟨y, hy⟩ => hy ▸ (e y).2, fun hz => ⟨e.symm ⟨z, hz⟩, by simp [hg]⟩⟩
    have hgl : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ g := fun y =>
      IsLocalDiffeomorphAt.comp (𝓡∂ 1) X.carrier (e.isLocalDiffeomorph y)
        (isLocalDiffeomorph_subtype_val U (e y))
    have hgp : (ofFin a).orientation.Preserves X.orientation g :=
      Orientation.Preserves.comp (Orientation.restrictOpens_preserves X.orientation U) he
        ((isLocalDiffeomorph_subtype_val (n := ∞) U).mdifferentiable (by simp))
        (e.mdifferentiable (by simp))
    refine ⟨a :: l, Sum.elim g f, isLocalDiffeomorph_sum_iff.2 ⟨hgl, hf⟩,
      Injective.sumElim (Subtype.val_injective.comp e.injective) hfi fun y z hyz => ?_, ?_,
      (Orientation.preserves_sum_iff _ _ _ _).2 ⟨hgp, hfp⟩⟩
    · have h1 : g y ∈ ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk x} :=
        hgr ▸ mem_range_self y
      have h2 : f z ∈ ConnectedComponents.mk ⁻¹' (S : Set (ConnectedComponents X.carrier)) :=
        hfr ▸ mem_range_self z
      rw [mem_preimage, mem_singleton_iff] at h1
      rw [mem_preimage, ← hyz, h1] at h2
      exact hc h2
    · exact (Set.Sum.elim_range g f).trans (by
        rw [hgr, hfr, Finset.coe_insert, insert_eq, preimage_union])

/-- A compact oriented one-manifold is diffeomorphic to a standard one, preserving
orientation. -/
theorem exists_diffeomorph_ofSeq_preserves (X : CompactOrientedCurve) :
    ∃ (l : List (Fin 2)) (e : (ofSeq l).carrier ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ X.carrier),
      (ofSeq l).orientation.Preserves X.orientation e := by
  have : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 1) X.carrier
  have : Fintype (ConnectedComponents X.carrier) := Fintype.ofFinite _
  obtain ⟨l, f, hf, hfi, hfr, hfp⟩ := X.exists_embedding_ofSeq Finset.univ
  refine ⟨l, hf.diffeomorphOfBijective ⟨hfi, ?_⟩, hfp⟩
  rw [← range_eq_univ, hfr, Finset.coe_univ, preimage_univ]

/-- Every object of the open-closed cobordism category is isomorphic to the standard
one-manifold of a finite sequence. -/
theorem nonempty_iso_ofSeq (X : CompactOrientedCurve) :
    ∃ l : List (Fin 2), Nonempty (ofSeq l ≅ X) := by
  obtain ⟨l, e, he⟩ := X.exists_diffeomorph_ofSeq_preserves
  exact ⟨l, ⟨isoOfDiffeo e he⟩⟩

end CompactOrientedCurve
