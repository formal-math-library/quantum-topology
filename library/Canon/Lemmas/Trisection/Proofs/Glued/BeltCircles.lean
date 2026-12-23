/-
The belt circles of the standard handlebody, taken together.
-/
import Canon.Lemmas.FloerAnalysis.SURG.StandardMeridians
import Canon.Lemmas.Manifold3.SmoothHandlebodyModel

/-!
# Belt circles

Disjoint curves whose union is that of the belt circles of the standard handlebody are these
circles in some order.

## Main results

* `Manifold3.exists_perm_of_iUnion_eq`.
* `Manifold3.exists_perm_of_iUnion_range_eq`.
-/

open Function Set
open FloerAnalysis.Surgery Surface.StandardModel

namespace Manifold3

/-- Two finite families of disjoint connected closed sets with the same union agree up to order. -/
theorem exists_perm_of_iUnion_eq {α ι : Type*} [TopologicalSpace α] [Finite ι] {A B : ι → Set α}
    (hA : ∀ i, IsConnected (A i)) (hB : ∀ i, IsConnected (B i)) (hA' : ∀ i, IsClosed (A i))
    (hB' : ∀ i, IsClosed (B i)) (hAd : Pairwise (Disjoint on A)) (hBd : Pairwise (Disjoint on B))
    (h : ⋃ i, A i = ⋃ i, B i) : ∃ σ : Equiv.Perm ι, ∀ i, A i = B (σ i) := by
  have key : ∀ (A B : ι → Set α), (∀ i, IsConnected (A i)) → (∀ i, IsClosed (B i)) →
      Pairwise (Disjoint on B) → ⋃ i, A i = ⋃ i, B i → ∀ i, ∃ j, A i ⊆ B j := by
    intro A B hA hB hBd h i
    obtain ⟨p, hp⟩ := (hA i).nonempty
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h.le (mem_iUnion.2 ⟨i, hp⟩))
    have h1 := isPreconnected_iff_subset_of_disjoint_closed.1 (hA i).isPreconnected (B j)
      (⋃ k : {k // k ≠ j}, B k) (hB j) (isClosed_iUnion_of_finite fun k => hB k)
    refine ⟨j, (h1 ?_ ?_).resolve_right fun hn => ?_⟩
    · intro q hq
      obtain ⟨k, hk⟩ := mem_iUnion.1 (h.le (mem_iUnion.2 ⟨i, hq⟩))
      by_cases hkj : k = j
      · exact Or.inl (hkj ▸ hk)
      · exact Or.inr (mem_iUnion.2 ⟨⟨k, hkj⟩, hk⟩)
    · refine eq_empty_iff_forall_notMem.2 fun q hq => ?_
      obtain ⟨k, hk⟩ := mem_iUnion.1 hq.2.2
      exact disjoint_left.1 (hBd k.2) hk hq.2.1
    · obtain ⟨k, hk⟩ := mem_iUnion.1 (hn hp)
      exact disjoint_left.1 (hBd k.2) hk hj
  choose σ hσ using key A B hA hB' hBd h
  choose τ hτ using key B A hB hA' hAd h.symm
  have hτσ : ∀ i, τ (σ i) = i := fun i => by
    by_contra hn
    obtain ⟨p, hp⟩ := (hA i).nonempty
    exact disjoint_left.1 (hAd hn) (hτ _ (hσ i hp)) hp
  have heq : ∀ i, A i = B (σ i) := fun i => (hσ i).antisymm ((hτ _).trans (by rw [hτσ]))
  exact ⟨Equiv.ofBijective σ ⟨LeftInverse.injective hτσ,
    Finite.surjective_of_injective (LeftInverse.injective hτσ)⟩, heq⟩

/-- **Disjoint closed curves which together are the belt circles** of the standard handlebody are
the belt circles in some order. -/
theorem exists_perm_of_iUnion_range_eq {g : ℕ} {γ : Fin g → Circle → EuclideanSpace ℝ (Fin 3)}
    (hγ : ∀ i, Continuous (γ i)) (hd : Pairwise (Disjoint on fun i => range (γ i)))
    (h : ⋃ i, range (γ i) = {q ∈ frontier (smoothHandlebody g) |
      0 < q 1 ∧ ∃ i : Fin g, q 0 = -1 + (2 * (i : ℝ) + 1) / g}) :
    ∃ σ : Equiv.Perm (Fin g), ∀ i, range (γ i) = {q ∈ frontier (smoothHandlebody g) |
      q 0 = -1 + (2 * (σ i : ℝ) + 1) / g ∧ 0 < q 1} := by
  have hB : ∀ i : Fin g, {q ∈ frontier (smoothHandlebody g) |
      q 0 = -1 + (2 * (i : ℝ) + 1) / g ∧ 0 < q 1} = range (standardMeridian i) := fun i => by
    rw [range_standardMeridian, frontier_smoothHandlebody]
    rfl
  have hc : ∀ i : Fin g, Continuous (standardMeridian i) := fun i =>
    (isSmoothEmbedding_standardMeridian i).isEmbedding.continuous
  simp only [hB]
  refine exists_perm_of_iUnion_eq (fun i => isConnected_range (hγ i))
    (fun i => isConnected_range (hc i)) (fun i => (isCompact_range (hγ i)).isClosed)
    (fun i => (isCompact_range (hc i)).isClosed) hd
    (fun i j hij => disjoint_range_standardMeridian hij) (h.trans ?_)
  simp only [← hB]
  ext q
  simp only [mem_iUnion, mem_ofPred_eq]
  tauto

end Manifold3
