import Canon.Other.Proofs.Lemmas.FiniteType.KZ.FiveTerm
import Canon.Other.Proofs.Lemmas.FiniteType.KZ.PentagonFamily

/-!
# The pentagon relation of the KZ associator

The five-term relation at the five-term family of four strands is the pentagon relation.
-/

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸}
  {T : Fin 4 → Fin 4 → 𝔸}

/-- The pentagon relation of the KZ associator at a nilpotent infinitesimal braid family. -/
theorem phi_pentagon {n : ℕ} (h : IsNilpotentSpace I n) (hT : IsInfinitesimalBraidFamily T)
    (hI : ∀ i j, T i j ∈ I) :
    phi (T 0 1) (T 1 2 + T 1 3) * phi (T 0 2 + T 1 2) (T 2 3) =
      phi (T 1 2) (T 2 3) * phi (T 0 1 + T 0 2) (T 1 3 + T 2 3) * phi (T 0 1) (T 1 2) :=
  hT.phi_pentagon_of_five_cycle h hI ((hT.isFiveTermFamily hI).phi_five_term h)

end Canon.NilpotentODE
