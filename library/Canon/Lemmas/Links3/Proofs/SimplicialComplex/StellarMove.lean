import Canon.Lemmas.Links3.Proofs.SimplicialComplex.Starring
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# Stellar moves on lists of facets in blocks

The proof about the complements of small knots checks long lists of stellar moves on complexes that
are given by their facets, in blocks. A move either fails or continues with the facets of another
complex, and one of the two complexes is the official stellar subdivision of the other with a new
vertex.

## Main results

* `Published3.Links.StellarMove.exists_of_applyMove_up`: a subdivision.
* `Published3.Links.StellarMove.exists_of_applyMove_down`: the inverse of a subdivision.
-/

open VolumeConjecture.Expansion.PathKernel Canon.FacetComplex

namespace Published3.Links.StellarMove

variable {α : Type} {N w : ℕ} {σ L : List ℕ} {bs : List (ℕ × List ℕ)}
  {k : List (ℕ × List ℕ) → Option α} {r : α}

/-- Lists with the same facets have the same complex. -/
theorem complexOfMasks_congr {L' : List ℕ} (h : ∀ t, t ∈ L ↔ t ∈ L') :
    complexOfMasks L = complexOfMasks L' :=
  PreAbstractSimplicialComplex.ext (Set.ext fun _ => by simp only [mem_complexOfMasks, h])

/-- A face can be subdivided with the vertex `w` only if `w` is new. -/
theorem singleton_notMem_of_canStar (h : canStar N w σ L = true) :
    {w} ∉ (complexOfMasks L).faces := fun ⟨_, t, ht, hw⟩ => by
  simpa [(isStarring_of_canStar h).fresh t ht] using hw w

/-- **A stellar subdivision**: the move that subdivides on the face `σ` with the new vertex `w`
continues with the official stellar subdivision. -/
theorem exists_of_applyMove_up (hv : Valid bs)
    (h : VolumeConjecture.Expansion.PathKernel.applyMove N (.up w σ) bs k = some r) :
    ∃ bs', k bs' = some r ∧ Valid bs' ∧ {w} ∉ (complexOfMasks (flat bs)).faces ∧
      complexOfMasks (flat bs') =
        (complexOfMasks (flat bs)).stellarSubdivisionB σ.toFinset w := by
  obtain ⟨bs', hk, hv', hm⟩ := applyMove_spec hv h
  rw [Kernel.applyMove_eq, Move.apply, Option.ite_none_right_eq_some, Option.some.injEq] at hm
  exact ⟨bs', hk, hv', singleton_notMem_of_canStar hm.1, by rw [← hm.2, complexOfMasks_star]⟩

/-- **The inverse of a stellar subdivision**: the move that removes the vertex `w` continues with a
complex whose official stellar subdivision on the face `σ` is the given one. -/
theorem exists_of_applyMove_down (hv : Valid bs)
    (h : VolumeConjecture.Expansion.PathKernel.applyMove N (.down w σ) bs k = some r) :
    ∃ bs', k bs' = some r ∧ Valid bs' ∧ {w} ∉ (complexOfMasks (flat bs')).faces ∧
      complexOfMasks (flat bs) =
        (complexOfMasks (flat bs')).stellarSubdivisionB σ.toFinset w := by
  obtain ⟨bs', hk, hv', hm⟩ := applyMove_spec hv h
  rw [Kernel.applyMove_eq, Move.apply] at hm
  obtain ⟨hc, hs⟩ := unstar_spec hm
  exact ⟨bs', hk, hv', singleton_notMem_of_canStar hc, by
    rw [← complexOfMasks_star, complexOfMasks_congr hs]⟩

end Published3.Links.StellarMove
