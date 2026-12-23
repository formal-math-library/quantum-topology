/-
A B-manifold covered by disjointly embedded B-manifolds is a disk exactly when they are.
-/
import Canon.AlgebraicTopology.FactorizationHomology.Conical
import Canon.Lemmas.Topology.Conical.EmbeddingImage
import Canon.Lemmas.Topology.Conical.FamilyFactor

/-!
# Disks and disjoint unions

Let finitely many `B`-manifolds embed disjointly in `Y` and cover it.  A basic being connected,
each basic in `Y` lies in one of them, and open embeddings take basics to basics, so `Y` is a
disk exactly when all of them are.

## Main results

* `BManifold.mem_isDisk_iff_of_cover`
-/

open CategoryTheory Simplicial Opposite Set Topology

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics}

/-- A `B`-manifold covered by disjointly embedded `B`-manifolds is a disk exactly when they all
are. -/
theorem mem_isDisk_iff_of_cover {Y : BManifold B} {κ : Type} [Finite κ] (X : κ → BManifold B)
    (f : ∀ i, (Fin 0 → ℝ) × (X i).space.carrier → Y.space.carrier)
    (hf : ∀ i, IsOpenEmbeddingFamily (Fin 0 → ℝ) (f i))
    (hd : Pairwise fun i i' =>
      Disjoint (range fun x => f i (0, x)) (range fun x => f i' (0, x)))
    (hc : ⋃ i, range (fun x => f i (0, x)) = univ) :
    Y ∈ IsDisk B ↔ ∀ i, X i ∈ IsDisk B := by
  classical
  constructor
  · rintro ⟨ι, _, U, g, hU, hgd, hgc⟩ i
    -- a basic of `Y` lies in one piece
    have hone : ∀ a, ∃ i, range (g a).1 ⊆ range fun x => f i (0, x) := by
      intro a
      have hopen : ∀ i, IsOpen ((g a).1 ⁻¹' range fun x => f i (0, x)) := fun i =>
        ((hf i).isOpenEmbedding 0).isOpen_range.preimage (g a).2.1.2.1.continuous
      choose c hc' using fun u : (U a).toSpace.carrier =>
        mem_iUnion.1 (hc.symm ▸ mem_univ ((g a).1 u) : (g a).1 u ∈ ⋃ i, range fun x => f i (0, x))
      let _ : TopologicalSpace κ := ⊥
      have : DiscreteTopology κ := ⟨rfl⟩
      have hcc : Continuous c := continuous_discrete_rng.2 fun i => by
        convert hopen i using 1
        ext u
        refine ⟨fun h => h ▸ hc' u, fun h => ?_⟩
        by_contra hne
        exact disjoint_left.1 (hd hne) (hc' u) h
      obtain ⟨φ, hφ, -⟩ := hU a
      refine ⟨c (φ.map (0, OpenCone.apex)), ?_⟩
      rintro _ ⟨u, rfl⟩
      exact Topology.Conical.range_subsingleton_of_isBasic (hU a) hcc ⟨u, rfl⟩
        (mem_range_self (φ.map (0, OpenCone.apex))) ▸ hc' u
    choose c hc' using hone
    have hfac : ∀ a : {a // c a = i}, ∃ (V : Snglr) (k : V ⟶ Snglr.of (X i).space),
        V.toSpace.IsBasic ∧
          (fun x => f i (0, x)) '' range k.1 = range (g a.1).1 := by
      rintro ⟨a, rfl⟩
      choose h hh using fun z : (Fin 0 → ℝ) × (U a).toSpace.carrier =>
        hc' a (mem_range_self z.2)
      have hfam : IsOpenEmbeddingFamily (Fin 0 → ℝ) h :=
        (hf (c a)).of_comp ((g a).2.isOpenEmbeddingFamily (Fin 0 → ℝ)) fun z => by
          rw [Subsingleton.elim z.1 0]
          exact hh z
      obtain ⟨V, k, hV, hk⟩ := hfam.exists_hom_range_eq (hU a)
      refine ⟨V, k, hV, ?_⟩
      exact ((congrArg _ hk).trans (range_comp _ _).symm).trans
        (congrArg range (funext fun u => hh (0, u)))
    choose V k hV hk using hfac
    have hi := ((hf i).isOpenEmbedding 0).injective
    refine ⟨{a // c a = i}, inferInstance, V, k, hV, fun a b hne => ?_, ?_⟩
    · exact (disjoint_image_iff hi).1
        ((congrArg₂ Disjoint (hk a) (hk b)).mpr (hgd (Subtype.coe_ne_coe.2 hne)))
    · refine eq_univ_of_forall fun x => ?_
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hgc.symm ▸ mem_univ (f i (0, x)) :
        f i (0, x) ∈ ⋃ a, range (g a).1)
      obtain rfl : c a = i := by
        by_contra hne
        exact disjoint_left.1 (hd hne) (hc' a ha) (mem_range_self x)
      refine mem_iUnion.2 ⟨⟨a, rfl⟩, ?_⟩
      have := (hk ⟨a, rfl⟩).symm ▸ ha
      exact hi.mem_set_image.1 this
  · intro h
    choose ι hι U g hU hgd hgc using h
    have : ∀ i, Finite (ι i) := hι
    have hcomp : ∀ a : Σ i, ι i, ∃ (V : Snglr) (k : V ⟶ Snglr.of Y.space),
        V.toSpace.IsBasic ∧ range k.1 = (fun x => f a.1 (0, x)) '' range (g a.1 a.2).1 :=
      fun a => by
        obtain ⟨V, k, hV, hk⟩ := ((hf a.1).comp
          ((g a.1 a.2).2.isOpenEmbeddingFamily (Fin 0 → ℝ))).exists_hom_range_eq (hU a.1 a.2)
        exact ⟨V, k, hV, hk.trans (range_comp (fun x => f a.1 (0, x)) (g a.1 a.2).1)⟩
    choose V k hV hk using hcomp
    refine ⟨Σ i, ι i, inferInstance, V, k, hV, fun a b hne => ?_, ?_⟩
    · refine (congrArg₂ Disjoint (hk a) (hk b)).mpr ?_
      obtain ⟨i, a⟩ := a
      obtain ⟨i', b⟩ := b
      by_cases hii : i = i'
      · subst hii
        exact (disjoint_image_iff ((hf i).isOpenEmbedding 0).injective).2
          (hgd i fun hab => hne (congrArg (Sigma.mk i) hab))
      · exact (hd hii).mono (image_subset_range _ _) (image_subset_range _ _)
    · refine eq_univ_of_forall fun y => ?_
      obtain ⟨i, x, hx⟩ := mem_iUnion.1 (hc.symm ▸ mem_univ y :
        y ∈ ⋃ i, range fun x => f i (0, x))
      obtain ⟨a, ha⟩ := mem_iUnion.1 (hgc i ▸ mem_univ x)
      exact mem_iUnion.2 ⟨⟨i, a⟩, (hk ⟨i, a⟩).symm ▸ ⟨x, ha, hx⟩⟩

end BManifold
