/-
The monopole valuation is invariant along linear matchings of the ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.Value
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Zero
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation.EndMatching

/-!
# Invariance along linear matchings

When centres of connected pieces differ by even classes and the data of matched pieces have
corresponding monopoles, with classes translated by half the difference of the centres and signs
changed by one sign, the values and centres of the monopole valuation are natural along linear
matchings of ends.  For the monopole counts the data are given by
`SeibergWitten.TorsionSide.Comparison.exists_datum_of_endMatching`.

## Main results

* `SeibergWitten.TorsionSide.MonopoleCounts.isEndMatchingInvariant`: the invariance.
-/

open GroupRing AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide.MonopoleCounts

attribute [local instance] TorusSystem.addCommGroupH homologyGroup

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (D : MonopoleCounts (Comparison.ofDegree fillSign glueSign))

/-- **The valuation is invariant along linear matchings of the ends**, when the data are. -/
theorem isEndMatchingInvariant (E M : TorusManifold)
    (heven : ∀ (P : TorusManifold) (m m' : P.H), ConnectedSpace P.carrier → P.IsCentre m →
      P.IsCentre m' → ∃ s : P.H, m' = m + 2 • s)
    (hdata : ∀ (P Q : (Comparison.ofDegree fillSign glueSign).Piece)
      (F : EndMatching P.manifold Q.manifold)
      (L : Fin Q.manifold.numEnds → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)), F.IsLinear L →
      ∀ (s : Q.manifold.H), Q.base.1 + 2 • s = TorusManifold.mapH F.map P.base.1 →
      ∀ (α : Q.manifold.H →+ ℤ), Q.manifold.IsAdmissible α → ∃ ν : ℤˣ, ∀ d : D.Datum Q,
        D.cl d = intClass (D.basis Q) α → ∃ d₀ : D.Datum P,
          D.cl d₀ = intClass (D.basis P) (α.comp (TorusManifold.mapH F.map)) ∧
            ∃ e : D.Zero d₀ ≃ D.Zero d,
              (∀ z, D.cls (e z) = s + TorusManifold.mapH F.map (D.cls z)) ∧
              ∀ z, D.sgn (e z) = (ν : ℤ) * D.sgn z) :
    IsEndMatchingInvariant D.valuation (Comparison.ofDegreeCentring fillSign glueSign) E M := by
  rintro F ⟨L, hL⟩ b b' α hα
  obtain ⟨s, hs⟩ := heven M _ _ b'.2.1 b'.2.2 (EndMatching.isCentre_homologyEquiv hL b.2.2)
  obtain ⟨ν, hν⟩ := hdata ⟨E, b⟩ ⟨M, b'⟩ F L hL s hs.symm α hα
  refine ⟨α s, ν, D.valueAlong_eq_of_endMatching (E := ⟨E, b⟩) (M := ⟨M, b'⟩) F hα hν, ?_⟩
  show α b'.1 + 2 * α s = α (TorusManifold.mapH F.map b.1)
  rw [show TorusManifold.mapH F.map b.1 = b'.1 + 2 • s from hs, map_add, map_nsmul, nsmul_eq_mul,
    Nat.cast_ofNat]

end SeibergWitten.TorsionSide.MonopoleCounts

end
