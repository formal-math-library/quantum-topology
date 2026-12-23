import Canon.Bridge.Proofs.BHMV.PairExistence
import Canon.Lemmas.SharedLemmasB.Proofs.BHMVPair

/-!
# The invariant of a 3-manifold with a framed link in it: two versions that agree

A proof in the library reads the invariant `⟨M, L⟩` of Blanchet, Habegger, Masbaum and Vogel from a
blackboard diagram in which some components give the manifold `M` by surgery
(`Canon.ClosedOrientedManifold.IsPairValue`). The official library has this invariant twice:
`WRT.IsPairValue` uses every surgery presentation, and `WRT.IsBHMVPairValue`, for odd `p`, those of
signature zero.

## Main results

In the namespace `Published3.Links.PairValue`:

* `isPairValue_iff`: the values are those of `WRT.IsPairValue`.
* `isBHMVPairValue_iff`: for odd `p` they are those of `WRT.IsBHMVPairValue` at the square root
  `d = η⁻¹`, for every pair that has a presentation of signature zero.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon WRT

namespace Published3.Links.PairValue

variable {M : BordismB.ClosedOrientedManifold 3} [ConnectedSpace M.carrier] {p : ℕ} {A : ℂˣ}
  {L : Canon.FramedLink (𝓡 3) M.carrier} {Λ : Skein.FramedLink (𝓡 3) M.carrier} {z : ℂ}

/-- **The invariant of a pair.** Let `L` be a framed link of the proof, given by curves with vector
fields, in the closed connected oriented 3-manifold `M`, and let `Λ` be an official framed link, a
union of annuli, in the isotopy class of `L`. For `p ≥ 3` and a primitive `2p`-th root of unity `A`
the values of the proof's invariant of `(M, L)` are the official values of that of `(M, Λ)`. -/
theorem isPairValue_iff (hp : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hL : Skein.OtherBridge.linkClass L =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ) :
    M.toOther.IsPairValue p A L z ↔ IsPairValue p A M.carrier M.orientation Λ z := by
  have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
  exact (isPairValue_ofOther_iff (M := M.toOther) hp hA hL).symm

/-- The square of `η⁻¹` is `-p / (A² - A⁻²)²`. -/
theorem eta_inv_sq (p : ℕ) (A : ℂˣ) :
    (eta p A)⁻¹ ^ 2 = -(p : ℂ) / ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) ^ 2 := by
  have hs : ((Real.sqrt p : ℝ) : ℂ) ^ 2 = p := by
    exact_mod_cast congrArg (Complex.ofReal) (Real.sq_sqrt (Nat.cast_nonneg p))
  rw [eta, inv_div, div_pow, mul_pow, Complex.I_sq, hs, neg_one_mul]

/-- **The invariant of a pair on presentations of signature zero.** For odd `p ≥ 3` and the square
root `d = η⁻¹` of `-p / (A² - A⁻²)²` the official invariant `WRT.IsBHMVPairValue`, which is computed
on the surgery presentations of signature zero, has the values of the proof's invariant, on every
pair that has such a presentation. A pair without one would have no official value. -/
theorem isBHMVPairValue_iff (hp : Odd p) (h3 : 3 ≤ p) (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
    (hL : Skein.OtherBridge.linkClass L =
      Quotient.mk (Skein.FramedLink.isotopySetoid (𝓡 3) M.carrier) Λ) :
    IsBHMVPairValue p A (eta p A)⁻¹ M.carrier M.orientation Λ z ↔
      (∃ D o f c, IsBHMVPairValue.IsDiagram D o f c M.carrier M.orientation Λ) ∧
        M.toOther.IsPairValue p A L z := by
  have hto : ∀ {w}, IsBHMVPairValue p A (eta p A)⁻¹ M.carrier M.orientation Λ w →
      M.toOther.IsPairValue p A L w := fun h =>
    (isPairValue_iff h3 hA hL).2 (SharedLemmasB.BHMVPair.isPairValue_of_isBHMVPairValue h)
  refine ⟨fun h => ⟨?_, hto h⟩, fun ⟨⟨D, o, f, c, hD⟩, h⟩ => ?_⟩
  · obtain ⟨-, -, -, -, D, o, f, c, hD, -⟩ := h
    exact ⟨D, o, f, c, hD⟩
  · have h' : IsBHMVPairValue p A (eta p A)⁻¹ M.carrier M.orientation Λ _ :=
      ⟨hp, h3, IsPrimitiveRoot.coe_units_iff.1 hA, eta_inv_sq p A, D, o, f, c, hD, rfl⟩
    have : ConnectedSpace M.toOther.carrier := ‹ConnectedSpace M.carrier›
    obtain ⟨Φ, hΦ, -⟩ := M.toOther.exists_pairFunctional h3 hA
    rwa [hΦ L z h, ← hΦ L _ (hto h')]

end Published3.Links.PairValue
