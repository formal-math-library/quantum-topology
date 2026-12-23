import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscCover
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.DiscShrinking
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.MappingSimplexMap

/-!
# Discs landing in the members of a cover

For a monotone family of open subsets of `U` which contains every finite subset of `U` in a member
and has weakly contractible parts on the members containing a given set, the mapping simplex of
the framed embeddings of discs landing in the members models those landing in `U`: shrinking the
discs compares it with the embeddings which have only their centres there.

## Main results

* `Canon.FramedEmbeddingFamily.isWeakEquivalence_toUnion_landing`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Set
open CartesianMonoidalCategory (fst snd)

namespace Canon.FramedEmbeddingFamily

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : FramedSubmanifold n E} {k : ℕ} {T : SSet.{0}} {U : Set M.carrier}
  {W : T _⦋0⦌ → Set M.carrier}

/-- **Discs in a cover.** The mapping simplex of the embeddings landing in the members models
those landing in the union. -/
theorem isWeakEquivalence_toUnion_landing (hU : IsOpen U) (hW : ∀ t, IsOpen (W t))
    (hWU : ∀ t, W t ⊆ U) (hmono : ∀ e : T _⦋1⦌, W (T.δ 1 e) ⊆ W (T.δ 0 e))
    (hfin : ∀ P : Set M.carrier, P.Finite → P ⊆ U → ∃ t, P ⊆ W t)
    (hcontr : ∀ K : Set M.carrier, (∃ t, K ⊆ W t) →
      IsWeakEquivalence (terminal.from (T.fullSubcomplex_o fun t ↦ K ⊆ W t : SSet.{0}))) :
    IsWeakEquivalence (SSet.mappingSimplex.toUnion (fun t ↦ landing M k (W t))
      (landing M k U) fun t ↦ landing_mono (hWU t)) := by
  have hle : ∀ t, landing M k (W t) ≤ (centresIn M k (W t)).preimage (𝟙 (space M k)) :=
    fun t ↦ landing_le_centresIn
  have hmap := SSet.mappingSimplex.isWeakEquivalence_map hle
    (fun e ↦ landing_mono (hmono e)) (fun e ↦ centresIn_mono (hmono e))
    fun t ↦ isWeakEquivalence_landing_centresIn M k (hW t)
  have e : SSet.mappingSimplex.toUnion (fun t ↦ landing M k (W t)) (landing M k U)
      (fun t ↦ landing_mono (hWU t)) ≫ Subfunctor.homOfLe landing_le_centresIn =
      SSet.mappingSimplex.map hle ≫ SSet.mappingSimplex.toUnion (fun t ↦ centresIn M k (W t))
        (centresIn M k U) fun t ↦ centresIn_mono (hWU t) := rfl
  refine (isWeakEquivalence_landing_centresIn M k hU).comp_iff_left.1 ?_
  rw [e]
  exact hmap.comp (isWeakEquivalence_toUnion_centresIn hW hWU hfin hcontr)

end Canon.FramedEmbeddingFamily
