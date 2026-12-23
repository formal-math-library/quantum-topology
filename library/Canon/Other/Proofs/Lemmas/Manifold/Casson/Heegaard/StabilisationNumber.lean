import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Independent.IntersectionNumber
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Stabilisation
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse

/-!
# The intersection number after a stabilisation

Stabilising the word families of a splitting of a homology sphere changes the sign of their
intersection number.

## Main results

* `Canon.CassonHeegaard.IsSplittingPair.intersectionNumber_stabilise`
-/

noncomputable section

namespace Canon.CassonHeegaard

variable {g : ℕ} {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}

/-- A stabilisation changes the sign of the intersection number. -/
theorem IsSplittingPair.intersectionNumber_stabilise (h : IsSplittingPair wU wV) :
    intersectionNumber (stabiliseLeft wU) (stabiliseRight wV) = -intersectionNumber wU wV := by
  obtain ⟨Ψ, n, hΨ, hn⟩ := h.exists_isAmbientIsotopy_hasIntersectionNumber
  rw [h.intersectionNumber_eq hn, h.stabilise.intersectionNumber_eq (hn.stabilise h hΨ)]

end Canon.CassonHeegaard

end
