import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.Framed
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaReversal
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaValue
import Canon.Other.Proofs.Lemmas.Knot.FramedUnoriented

/-!
# The classes `[ι_n Ž(L)]` do not depend on orientations

Reversing some components of a framed link leaves its class `[ι_n Ž]` unchanged (Le, Murakami and
Ohtsuki, Proposition 3.5).

## Main results

* `Canon.FiniteType.LMO.IsIotaValue.reverseComponents`.
-/

namespace Canon.FiniteType.LMO

variable {n : ℕ} {F : SpatialFramedLink} {w : TruncatedTrivalentAlgebra ℂ n}

/-- A link with some components reversed has the same class. -/
theorem IsIotaValue.reverseComponents (h : IsIotaValue n F w)
    (r : Fin F.numComponents → Bool) : IsIotaValue n (F.reverseComponents r) w := by
  obtain ⟨G, J, hG, hJ, rfl⟩ := h
  obtain ⟨e, he⟩ := hG.reverseComponents_comp
  exact ⟨G.reverseComponents (r ∘ e), _, he r, hJ.reverseComponents (r ∘ e),
    iotaSeries_reverse _ J⟩

end Canon.FiniteType.LMO
