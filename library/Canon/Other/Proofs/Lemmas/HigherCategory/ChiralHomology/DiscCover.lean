import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscImages
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.DiagonalCover
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexCover

/-!
# Centres of discs in the members of a cover

Let open subsets in `U` indexed by the vertices of `T` contain every finite subset of `U` in one of
them, and let the part of `T` on the members containing a set be weakly contractible once one of
them contains it. Then the mapping simplex of the framed embeddings of discs with centres in the
members models those with centres in `U`, and likewise for pairs of embeddings.

## Main results

* `Canon.FramedEmbeddingFamily.isWeakEquivalence_toUnion_centresIn`
* `Canon.FramedEmbeddingFamily.isWeakEquivalence_toUnion_centresIn_prod`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set
open CartesianMonoidalCategory (fst snd)

namespace Canon.FramedEmbeddingFamily

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {k k' l : ℕ}

/-- The centres of the discs of a family move continuously. -/
theorem continuous_toFun_centre (j : FramedEmbeddingFamily M k l) (i : Fin k) :
    Continuous fun s ↦ j.toFun i (centre n) s := by
  refine Topology.IsInducing.subtypeVal.continuous_iff.2 ?_
  have h := (j.smooth i).continuousOn.comp_continuous
    (Continuous.prodMk_right (centre n).1) fun s ↦ ⟨(centre n).2, mem_univ s⟩
  exact h.congr fun s ↦ discExtend_coe _ _ _

/-- The centres of all discs of a family over all parameters. -/
def centres (j : FramedEmbeddingFamily M k l) : Set M.carrier :=
  range fun p : Fin k × TopologicalSimplex l ↦ j.toFun p.1 (centre n) p.2

theorem mem_centresIn_iff {V : Set M.carrier} {L : SimplexCategoryᵒᵖ}
    {j : FramedEmbeddingFamily M k L.unop.len} :
    j ∈ (centresIn M k V).obj L ↔ centres j ⊆ V :=
  ⟨fun h ↦ range_subset_iff.2 fun p ↦ h p.1 p.2, fun h i s ↦ h ⟨(i, s), rfl⟩⟩

variable {T : SSet.{0}} {U : Set M.carrier} {W : T _⦋0⦌ → Set M.carrier}

/-- **Centres in a cover.** The mapping simplex of the embeddings with centres in the members
models those with centres in the union. -/
theorem isWeakEquivalence_toUnion_centresIn (hW : ∀ t, IsOpen (W t)) (hWU : ∀ t, W t ⊆ U)
    (hfin : ∀ P : Set M.carrier, P.Finite → P ⊆ U → ∃ t, P ⊆ W t)
    (hcontr : ∀ K : Set M.carrier, (∃ t, K ⊆ W t) →
      IsWeakEquivalence (terminal.from (T.fullSubcomplex_o fun t ↦ K ⊆ W t : SSet.{0}))) :
    IsWeakEquivalence (SSet.mappingSimplex.toUnion (fun t ↦ centresIn M k (W t))
      (centresIn M k U) fun t ↦ centresIn_mono (hWU t)) := by
  refine SSet.mappingSimplex.isWeakEquivalence_toUnion_of_openCover
    (fun {a b} u (j : FramedEmbeddingFamily M k b) ↦ j.comap u) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    _ _ _ (fun u _ hj i s ↦ hj i (u s)) (fun t _ _ u _ hj i s ↦ hj i (u s))
    (fun {m} j hj x ↦ ?_) fun {m} j t hj ↦ ?_
  · obtain ⟨t, ht⟩ := hfin _ (finite_range fun i ↦ (j : FramedEmbeddingFamily M k m).toFun i
      (centre n) x) (range_subset_iff.2 fun i ↦ hj i x)
    exact ⟨t, ⋂ i, (fun s ↦ (j : FramedEmbeddingFamily M k m).toFun i (centre n) s) ⁻¹' W t,
      isOpen_iInter_of_finite fun i ↦ (hW t).preimage (continuous_toFun_centre _ i),
      mem_iInter.2 fun i ↦ ht ⟨i, rfl⟩, fun u hu i s ↦ mem_iInter.1 (hu ⟨s, rfl⟩) i⟩
  · convert hcontr (centres (j : FramedEmbeddingFamily M k m)) ⟨t, mem_centresIn_iff.1 hj⟩
      using 5
    exact mem_centresIn_iff

/-- Pairs of embeddings with centres in one member model those with centres in the union. -/
theorem isWeakEquivalence_toUnion_centresIn_prod (hW : ∀ t, IsOpen (W t)) (hWU : ∀ t, W t ⊆ U)
    (hfin : ∀ P : Set M.carrier, P.Finite → P ⊆ U → ∃ t, P ⊆ W t)
    (hcontr : ∀ K : Set M.carrier, (∃ t, K ⊆ W t) →
      IsWeakEquivalence (terminal.from (T.fullSubcomplex_o fun t ↦ K ⊆ W t : SSet.{0}))) :
    IsWeakEquivalence (SSet.mappingSimplex.toUnion
      (SSet.pairFamily (fun t ↦ centresIn M k (W t)) fun t ↦ centresIn M k' (W t))
      ((centresIn M k U).preimage (fst _ _) ⊓ (centresIn M k' U).preimage (snd _ _))
      fun t _ _ hj ↦ ⟨centresIn_mono (hWU t) _ hj.1, centresIn_mono (hWU t) _ hj.2⟩) := by
  refine SSet.mappingSimplex.isWeakEquivalence_toUnion_of_openCover
    (fun {a b} u (j : FramedEmbeddingFamily M k b × FramedEmbeddingFamily M k' b) ↦
      (j.1.comap u, j.2.comap u)) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    _ _ _ (fun u _ hj ↦ ⟨fun i s ↦ hj.1 i (u s), fun i s ↦ hj.2 i (u s)⟩)
    (fun t _ _ u _ hj ↦ ⟨fun i s ↦ hj.1 i (u s), fun i s ↦ hj.2 i (u s)⟩)
    (fun {m} j hj x ↦ ?_) fun {m} j t hj ↦ ?_
  · let f : Fin k ⊕ Fin k' → TopologicalSimplex m → M.carrier := Sum.elim
      (fun i s ↦ (j.1 : FramedEmbeddingFamily M k m).toFun i (centre n) s)
      fun i s ↦ (j.2 : FramedEmbeddingFamily M k' m).toFun i (centre n) s
    obtain ⟨t, ht⟩ := hfin _ (finite_range fun a ↦ f a x) (range_subset_iff.2 fun a ↦ by
      rcases a with i | i
      exacts [hj.1 i x, hj.2 i x])
    refine ⟨t, ⋂ a, f a ⁻¹' W t, isOpen_iInter_of_finite fun a ↦ (hW t).preimage ?_,
      mem_iInter.2 fun a ↦ ht ⟨a, rfl⟩, fun u hu ↦ ⟨fun i s ↦ ?_, fun i s ↦ ?_⟩⟩
    · rcases a with i | i
      exacts [continuous_toFun_centre _ i, continuous_toFun_centre _ i]
    · exact mem_iInter.1 (hu ⟨s, rfl⟩) (Sum.inl i)
    · exact mem_iInter.1 (hu ⟨s, rfl⟩) (Sum.inr i)
  · convert hcontr (centres (j.1 : FramedEmbeddingFamily M k m) ∪
      centres (j.2 : FramedEmbeddingFamily M k' m))
      ⟨t, union_subset (mem_centresIn_iff.1 hj.1) (mem_centresIn_iff.1 hj.2)⟩ using 5
    exact Iff.trans (and_congr mem_centresIn_iff mem_centresIn_iff) union_subset_iff.symm

end Canon.FramedEmbeddingFamily
