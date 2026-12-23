import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# Invariance of domain in a manifold with boundary

A continuous injective map of an open subset of `ℝⁿ` into an `n`-manifold with boundary has open
image, inside the interior.

## Main results

* `Canon.IsTopologicalManifoldWithBoundary.isOpen_image`
* `Canon.IsTopologicalManifoldWithBoundary.isOpenEmbedding_of_injective`
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

theorem IsTopologicalManifoldWithBoundary.isOpen_image (hM : IsTopologicalManifoldWithBoundary n M)
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {j : EuclideanSpace ℝ (Fin n) → M}
    (hj : ContinuousOn j U) (hji : InjOn j U) :
    IsOpen (j '' U) ∧ j '' U ⊆ manifoldInterior n M := by
  suffices h : ∀ x ∈ j '' U, j '' U ∈ 𝓝 x ∧ x ∈ manifoldInterior n M from
    ⟨isOpen_iff_mem_nhds.2 fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨e, he⟩ := hM.exists_chart (j p)
  set U' := U ∩ j ⁻¹' e.source
  have hU' : IsOpen U' := hj.isOpen_inter_preimage hU e.open_source
  have hc : ContinuousOn (fun q ↦ (e (j q)).val) U' :=
    continuous_subtype_val.comp_continuousOn (e.continuousOn.comp (hj.mono inter_subset_left)
      fun q hq ↦ hq.2)
  have hci : InjOn (fun q ↦ (e (j q)).val) U' := fun a ha b hb h ↦
    hji ha.1 hb.1 (e.injOn ha.2 hb.2 (Subtype.ext h))
  have hV := isOpen_image_of_continuousOn_injOn hU' hc hci
  set V := (fun q ↦ (e (j q)).val) '' U'
  have hpV : (e (j p)).val ∈ V := mem_image_of_mem _ (show p ∈ U' from ⟨hp, he⟩)
  constructor
  · refine mem_of_superset ((e.continuousOn.isOpen_inter_preimage e.open_source
      (hV.preimage continuous_subtype_val)).mem_nhds ⟨he, hpV⟩) ?_
    rintro y ⟨hy, q, hq, hqy⟩
    exact ⟨q, hq.1, e.injOn hq.2 hy (Subtype.ext hqy)⟩
  · rw [OpenPartialHomeomorph.mem_manifoldInterior_iff e he]
    refine mem_manifoldInterior_of_pos ?_
    obtain ⟨t, ⟨q, -, hq⟩, ht⟩ := (((show Continuous fun t : ℝ ↦
      (e (j p)).val - t • EuclideanSpace.single 0 (1 : ℝ) by fun_prop).continuousAt (x := 0)
      |>.eventually_mem (hV.mem_nhds (by simpa using hpV))).filter_mono nhdsWithin_le_nhds
      |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have h0 := (e (j q)).2
    rw [show (e (j q)).val = _ from hq] at h0
    simp at h0
    exact (mem_Ioi.1 ht).trans_le h0

/-- An injective continuous map of an open subset of `ℝⁿ` is an open embedding into a manifold
with boundary. -/
theorem IsTopologicalManifoldWithBoundary.isOpenEmbedding_of_injective
    (hM : IsTopologicalManifoldWithBoundary n M)
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {j : EuclideanSpace ℝ (Fin n) → M} (hj : ContinuousOn j U) (hji : InjOn j U) :
    IsOpenEmbedding fun x : U ↦ j x := by
  refine .of_continuous_injective_isOpenMap (continuousOn_iff_continuous_domRestrict.1 hj)
    (fun a b h ↦ Subtype.ext (hji a.2 b.2 h)) fun S hS ↦ ?_
  have hS' := U.isOpen.isOpenMap_subtype_val S hS
  have hsub : Subtype.val '' S ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  simpa [image_image] using (hM.isOpen_image hS' (hj.mono hsub) (hji.mono hsub)).1

end Canon
