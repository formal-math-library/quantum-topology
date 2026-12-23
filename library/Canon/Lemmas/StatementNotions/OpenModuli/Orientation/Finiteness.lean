/-
Finiteness of the relative cohomology of a family of surfaces.
-/
import Canon.Lemmas.ClassicalLanglands.DetCohomology.TwoTerm.Along
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.StatementNotions.OpenModuli.ClosedEnds
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.FiniteCohomology
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.FiniteResolution
import Canon.Lemmas.StatementNotions.OpenModuli.Orientation.TotalSpace

/-!
# Finiteness of the cohomology of surfaces

The cohomology of a family of surfaces relative to its outgoing collars is finitely generated and
has a free resolution.

## Main statements

* `StatementNotions.OpenModuli.SurfaceFamily.finite_relCohomology`
* `StatementNotions.OpenModuli.SurfaceFamily.nonempty_res`
-/

open ChainFactorization Set Topology
open LinearMap (ker)
open scoped Manifold

universe u

namespace StatementNotions.OpenModuli.SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}

/-- The cohomology of a member of a family relative to its outgoing collars is finitely
generated. -/
theorem finite_relCohomology (X : SurfaceFamily α β n) (b : ExtendedSimplex n) :
    Module.Finite ℤ (ker (relCoboundary {x | (b, x) ∈ X.outgoingPart})) ∧
      Module.Finite ℤ (relCocycles {x | (b, x) ∈ X.outgoingPart} ⧸
        LinearMap.range (relCoboundary {x | (b, x) ∈ X.outgoingPart})) := by
  have hi := fun k => (X.isCollar_incoming k).isEmbeddingFamily.isOpenEmbedding b
  have ho := fun k => (X.isCollar_outgoing k).isEmbeddingFamily.isOpenEmbedding b
  have : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) _
  refine finite_relCohomology_of_ends
    (ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ 2) X.carrier)
    (E := Sum.elim (fun k => range (X.incoming k b)) fun k => range (X.outgoing k b))
    (C := Sum.elim (fun k => {x | ∃ z ∈ {z | radius z ≤ 3}, X.incoming k b z = x})
      fun k => {x | ∃ z ∈ {z | 7 / 2 ≤ radius z}, X.outgoing k b z = x})
    (F := range fun k => X.outgoing k b (Classical.arbitrary _))
    (Sum.rec (fun k => (hi k).isOpen_range) fun k => (ho k).isOpen_range)
    (Sum.rec (fun k => isPathConnected_range (hi k).continuous) fun k =>
      isPathConnected_range (ho k).continuous)
    (Sum.rec (fun k => isRelSimplyConnected_range (hi k)) fun k =>
      isRelSimplyConnected_range (ho k))
    (Sum.rec (fun k => fun _ ⟨z, _, e⟩ => ⟨z, e⟩) fun k => fun _ ⟨z, _, e⟩ => ⟨z, e⟩)
    (Sum.rec (fun k => (X.isClosed_incoming k (by norm_num)).preimage (Continuous.prodMk_right b))
      fun k => (X.isClosed_outgoing k (by norm_num)).preimage (Continuous.prodMk_right b))
    ?_ ?_ (finite_range _) fun x hx => ?_
  · have h : ∀ k l, Disjoint {x | ∃ z ∈ {z | radius z ≤ 3}, X.incoming k b z = x}
        {x | ∃ z ∈ {z | 7 / 2 ≤ radius z}, X.outgoing l b z = x} := fun k l => by
      refine disjoint_left.2 ?_
      rintro x ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      have h1 := X.radius_le_radius k l b z w e.symm
      have h2 : radius z ≤ 3 := hz
      have h3 : 7 / 2 ≤ radius w := hw
      linarith
    rintro (k | k) (l | l) hkl
    · refine disjoint_left.2 ?_
      rintro x ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      exact X.incoming_ne l k (fun h => hkl (by rw [h])) b w z e
    · exact h k l
    · exact (h l k).symm
    · refine disjoint_left.2 ?_
      rintro x ⟨z, hz, rfl⟩ ⟨w, hw, e⟩
      exact X.outgoing_ne l k (fun h => hkl (by rw [h])) b w z e
  · refine (X.isCompact_core b).of_isClosed_subset
      (isOpen_iUnion fun _ => isOpen_interior).isClosed_compl (compl_subset_compl.2 ?_)
    refine union_subset (iUnion_subset fun k => ?_) (iUnion_subset fun k => ?_)
    · refine (interior_maximal ?_ ((hi k).isOpenMap _
        (isOpen_lt continuous_radius continuous_const))).trans
          (subset_iUnion (fun i => interior (Sum.elim _ _ i)) (.inl k))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, (lt_trans (show radius z < 2 from hz) (by norm_num)).le, rfl⟩
    · refine (interior_maximal ?_ ((ho k).isOpenMap _
        (isOpen_lt continuous_const continuous_radius))).trans
          (subset_iUnion (fun i => interior (Sum.elim _ _ i)) (.inr k))
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, (lt_trans (by norm_num) (show 4 < radius z from hz)).le, rfl⟩
  · obtain ⟨k, z, hz⟩ := hx
    obtain rfl : X.outgoing k b z = x := hz
    refine ⟨_, ⟨k, rfl⟩, ?_⟩
    refine ((isPathConnected_range (ho k).continuous).joinedIn _ ⟨z, rfl⟩ _ ⟨_, rfl⟩).mono ?_
    rintro _ ⟨w, rfl⟩
    exact ⟨k, w, rfl⟩

/-- The cohomology of a family of surfaces relative to the outgoing collars has a free
resolution. -/
theorem nonempty_res (X : SurfaceFamily α β n) :
    Nonempty (DetCohomology.Res (relCoboundary X.outgoingPart)) := by
  have b : ExtendedSimplex n := Classical.arbitrary _
  have h := isQuis_relRestrict_fibre (a := X.outgoingMap) (fun k => isOpenEmbedding_totalMap _)
    (fun _ _ => rfl) X.outgoingMap_ne b X.mem_outgoingPart (C := {x | (b, x) ∈ X.outgoingPart})
    (fun _ => Iff.rfl) fun _ hx => hx
  obtain ⟨h0, h1⟩ := X.finite_relCohomology b
  have : IsAddTorsionFree (relFunctions {x | (b, x) ∈ X.outgoingPart}) :=
    Module.isTorsionFree_int_iff_isAddTorsionFree.1 inferInstance
  obtain ⟨a⟩ := nonempty_res_of_finite (d := relCoboundary {x | (b, x) ∈ X.outgoingPart})
  exact ⟨(DetCohomology.exists_push_eq h a).choose⟩

end StatementNotions.OpenModuli.SurfaceFamily
