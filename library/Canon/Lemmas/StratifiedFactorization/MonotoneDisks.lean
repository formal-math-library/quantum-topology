/-
Finite disjoint unions of basics by open embeddings over monotone maps of posets.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Conical
import Canon.Lemmas.Topology.Conical.EmbeddingImage
import Canon.Lemmas.Topology.Conical.OverMonotone

/-!
# Disks by open embeddings over monotone maps of posets

The theorems on factorization homology use conically smooth maps only in the definition of disks,
the finite disjoint unions of basics: these are covered by open embeddings of finitely many basics.
The image of a basic under an open embedding over a monotone map of the posets is also the image of
one under an open embedding over a map that is continuous for the upper topologies. So the disks are
the same with both kinds of maps.

## Main results

* `BManifold.isDisk_eq_overMonotone`.
-/

open Set Topology

/-- **The finite disjoint unions of basics are the same with monotone maps of posets.** The theorems
on factorization homology use the conically smooth maps `Topology.IsConicallySmoothMap` only in
`BManifold.IsDisk`, through open embeddings of basics. If these may lie over any monotone map of the
posets, continuous for the upper topologies or not, the finite disjoint unions of basics are the
same. -/
theorem BManifold.isDisk_eq_overMonotone (B : CategoryOfBasics) :
    BManifold.IsDisk B = {X | ∃ (ι : Type) (_ : Finite ι) (U : ι → ConicallySmoothStratifiedSpace)
      (f : ∀ i, (U i).carrier → X.space.carrier), (∀ i, (U i).IsBasic) ∧
        (∀ i, IsOpenEmbeddingOverMonotone (f i)) ∧
          Pairwise (fun i j => Disjoint (range (f i)) (range (f j))) ∧
            ⋃ i, range (f i) = univ} := by
  ext X
  constructor
  · rintro ⟨ι, _, U, f, hU, hdisj, hcov⟩
    exact ⟨ι, ‹_›, fun i => (U i).toSpace, fun i => (f i).1, hU,
      fun i => (f i).2.isOpenEmbeddingOverMonotone, hdisj, hcov⟩
  · rintro ⟨ι, _, U, f, hU, hf, hdisj, hcov⟩
    choose V g hV hg using fun i =>
      ((hf i).isOpenEmbeddingFamily (Fin 0 → ℝ)).exists_hom_range_eq (hU i)
    have hg' : ∀ i, range (g i).1 = range (f i) := hg
    refine ⟨ι, ‹_›, V, g, hV, fun i j hij => ?_, ?_⟩
    · show Disjoint (range (g i).1) (range (g j).1)
      rw [hg', hg']
      exact hdisj hij
    · rwa [iUnion_congr hg']
