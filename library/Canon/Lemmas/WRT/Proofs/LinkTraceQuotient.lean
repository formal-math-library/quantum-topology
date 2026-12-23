/-
The normalised trace of a banded link is a quotient of invariants of pairs.
-/
import Canon.Lemmas.Checks.Proofs.SurgeryInvariant.Pair
import Canon.Lemmas.Checks.Proofs.SurgeryInvariant.Trace

/-!
# The normalised trace of a banded link as a quotient

The normalised trace of a banded link `K` in a closed oriented 3-manifold `M` is read off a surgery
presentation.  At a complex root of unity it is the quotient of the invariant of the pair `(M, K)`
by that of `M` without a link.

## Main results

* `WRT.isLinkTrace_iff`: the statement.
-/

open scoped Manifold ContDiff
open Polynomial

namespace WRT

variable {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {k : ℕ}
  {K : Knot.Link (𝓡 3) M.carrier k}

/-- **The normalised trace** `tr_p(K) = Z_p(M, K) / Z_p(M, ∅)` of level `p = 2r` of a banded link,
at a complex root of unity `A` of order `2p`: it is the quotient of the invariant of the 3-manifold
with the link by that of the 3-manifold alone, and exists if the latter is not zero. -/
theorem isLinkTrace_iff {r : ℕ} (hr : 2 ≤ r) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (4 * r))
    (TK : Knot.Tube K) {t : ℂ} :
    IsLinkTrace A r M.orientation TK t ↔
      ∃ z₀ z : ℂ, IsPairValue (2 * r) A M.carrier M.orientation ∅ z₀ ∧
        IsPairValue (2 * r) A M.carrier M.orientation (TK.band (.refl (Fin k))) z ∧
        z₀ ≠ 0 ∧ t = z / z₀ := by
  obtain ⟨Φ, hΦ⟩ := Checks.SurgeryInvariant.exists_isPairValue_iff (M := M) (p := 2 * r) (A := A)
    (by omega) (by rwa [← mul_assoc])
  have hX : Skein.thread M.orientation A (Chebyshev.S ℂ (((2 : ℕ) : ℤ) - 1))
      (fun j q => TK j (2 * Real.pi * q.1, (q.2 : ℂ))) =
        Skein.SkeinModule.mk M.orientation ℂ A (TK.band (.refl (Fin k))) := by
    rw [show ((2 : ℕ) : ℤ) - 1 = 1 from rfl, Chebyshev.S_one]
    exact Skein.thread_X M.orientation A (TK.isBandFamily Function.injective_id) _
      (TK.bandSet_rescale id).symm
  refine Iff.trans
    (Checks.SurgeryInvariant.isColouredLinkTrace_iff hr hA (fun Λ z h => (hΦ Λ z).1 h) TK) ?_
  rw [hX]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨_, _, (hΦ _ _).2 rfl, (hΦ _ _).2 rfl, h0, (eq_div_iff h0).2 h⟩
  · rintro ⟨z₀, z, h₀, h, hz, rfl⟩
    rw [← (hΦ _ _).1 h₀, ← (hΦ _ _).1 h]
    exact ⟨hz, div_mul_cancel₀ z hz⟩

end WRT
