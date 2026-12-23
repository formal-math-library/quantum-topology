import Canon.Lemmas.PiecewiseLinear.StarFinite

/-!
# Locally finite complexes have locally compact polyhedra

In a locally finite complex only finitely many simplices meet a given one, and their union is a
compact neighbourhood of it in the weak topology.

## Main results

* `Geometry.SimplicialComplex.isClosed_setOf_exists_mem`: subcomplexes are closed.
* `Geometry.SimplicialComplex.isStarFinite_iff_weaklyLocallyCompactSpace`: a complex is locally
  finite exactly when its polyhedron is locally compact.
-/

open Filter Topology Set

namespace Geometry.SimplicialComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : SimplicialComplex ℝ E}

/-- The simplices of a subcomplex cover a closed subset of the polyhedron. -/
theorem isClosed_setOf_exists_mem {L : Set (Finset E)} (hL : L ⊆ K.faces)
    (h : ∀ s ∈ L, ∀ t ⊆ s, t.Nonempty → t ∈ L) :
    IsClosed {y : K.Polyhedron | ∃ s ∈ L, y.1 ∈ convexHull ℝ (s : Set E)} := by
  classical
  refine isOpen_compl_iff.1 (isOpen_iSup_iff.2 fun u => isOpen_coinduced.2 ?_)
  have hu : {t | t ∈ L ∧ t ⊆ u.1}.Finite :=
    u.1.powerset.finite_toSet.subset fun t ht => Finset.mem_powerset.2 ht.2
  convert (hu.isClosed_biUnion fun t _ => (t.finite_toSet.isClosed_convexHull ℝ).preimage
    (continuous_subtype_val (p := (· ∈ convexHull ℝ (u.1 : Set E))))).isOpen_compl using 1
  refine congrArg compl (ext fun z => ?_)
  rw [mem_iUnion₂]
  refine ⟨fun ⟨s, hs, hz⟩ => ?_, fun ⟨t, ht, hz⟩ => ⟨t, ht.1, hz⟩⟩
  have hz' := K.inter_subset_convexHull (hL hs) u.2 ⟨hz, z.2⟩
  rw [← Finset.coe_inter] at hz'
  exact ⟨s ∩ u, ⟨h s hs _ Finset.inter_subset_left
    (Finset.coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hz'⟩)), Finset.inter_subset_right⟩, hz'⟩

/-- **A complex is locally finite exactly when its polyhedron is locally compact.** -/
theorem isStarFinite_iff_weaklyLocallyCompactSpace :
    K.IsStarFinite ↔ WeaklyLocallyCompactSpace K.Polyhedron := by
  classical
  refine ⟨fun hK => ⟨fun x => ?_⟩, fun _ => isStarFinite_of_weaklyLocallyCompactSpace⟩
  obtain ⟨s, hs, hx⟩ := mem_space_iff.1 x.2
  let F : Set K.faces := {t | ¬ Disjoint s t.1}
  have hF : F.Finite := by
    refine Finite.of_finite_image ((s.finite_toSet.biUnion fun v hv => hK v ?_).subset ?_)
      Subtype.val_injective.injOn
    · exact mem_vertices.2 ((K.isRelLowerSet_faces hs).2 (Finset.singleton_subset_iff.2 hv)
        (Finset.singleton_nonempty v))
    · rintro _ ⟨t, ht, rfl⟩
      obtain ⟨v, hv, hvt⟩ := Finset.not_disjoint_iff.1 ht
      exact mem_biUnion hv ⟨t.2, hvt⟩
  refine ⟨⋃ t ∈ F, range fun y : convexHull ℝ ((t : Finset E) : Set E) =>
    (⟨y, K.convexHull_subset_space t.2 y.2⟩ : K.Polyhedron), hF.isCompact_biUnion fun t _ => ?_, ?_⟩
  · have := isCompact_iff_compactSpace.1 (t.1.finite_toSet.isCompact_convexHull ℝ)
    exact isCompact_range (continuous_iSup_rng (i := t) continuous_coinduced_rng)
  · refine mem_of_superset ((isClosed_setOf_exists_mem (K := K)
      (L := {t | t ∈ K.faces ∧ Disjoint s t}) (fun t ht => ht.1) fun t ht r hr hr0 =>
        ⟨(K.isRelLowerSet_faces ht.1).2 hr hr0, ht.2.mono_right hr⟩).isOpen_compl.mem_nhds ?_) ?_
    · rintro ⟨t, ht, hxt⟩
      have h := K.inter_subset_convexHull hs ht.1 ⟨hx, hxt⟩
      rw [(Finset.disjoint_coe.2 ht.2).inter_eq, convexHull_empty] at h
      exact h
    · intro y hy
      obtain ⟨t, ht, hyt⟩ := mem_space_iff.1 y.2
      exact mem_iUnion₂.2 ⟨⟨t, ht⟩, fun h => hy ⟨t, ⟨ht, h⟩, hyt⟩, ⟨y.1, hyt⟩, rfl⟩

end Geometry.SimplicialComplex
