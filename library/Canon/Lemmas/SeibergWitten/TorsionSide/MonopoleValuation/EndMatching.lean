/-
The monopole valuation along identifications which match the ends.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndMatching
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation.Naturality

/-!
# Values along matchings of the ends

An identification which matches the ends carries the data of the second piece at a class to data
of the first.  When the monopoles correspond with one sign and their classes with one translation,
the values along the class differ by that monomial.  Decorated by centres of degrees, with the
translation half the difference of the centres, the centred values differ by the sign alone.

## Main results

* `SeibergWitten.TorsionSide.MonopoleCounts.valueAlong_eq_of_endMatching`: the values.
* `SeibergWitten.TorsionSide.MonopoleCounts.value_eq_of_endMatching`: the centred values.
-/

open GroupRing AddMonoidAlgebra Module

noncomputable section

namespace SeibergWitten.TorsionSide.MonopoleCounts

attribute [local instance] TorusSystem.addCommGroupH homologyGroup

section

variable {K : Comparison} (D : MonopoleCounts K) {E M : K.Piece}
  (F : EndMatching E.manifold M.manifold) {α : M.manifold.H →+ ℤ} {s : M.manifold.H} {ν : ℤˣ}
  (hα : M.manifold.IsAdmissible α)
  (hdata : ∀ d : D.Datum M, D.cl d = intClass (D.basis M) α → ∃ d₀ : D.Datum E,
    D.cl d₀ = intClass (D.basis E) (α.comp (TorusManifold.mapH F.map)) ∧
      ∃ e : D.Zero d₀ ≃ D.Zero d, (∀ z, D.cls (e z) = s + TorusManifold.mapH F.map (D.cls z)) ∧
        ∀ z, D.sgn (e z) = (ν : ℤ) * D.sgn z)
include hα hdata

/-- **The values along a class of matched pieces** differ by the monomial of the translation and
the sign of the monopoles. -/
theorem valueAlong_eq_of_endMatching :
    D.valuation.valueAlong M α = seriesAction (single (α s) (ν : ℤ))
      (D.valuation.valueAlong E (α.comp (TorusManifold.mapH F.map))) := by
  obtain ⟨d, hd⟩ := D.exists_datum_intClass hα
  obtain ⟨d₀, hd₀, e, hcls, hsgn⟩ := hdata d hd
  exact D.valueAlong_eq_of_equiv F.homologyEquiv ((F.isAdmissible_comp_iff α).2 hα) hα hd₀ hd e
    hcls hsgn

end

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (D : MonopoleCounts (Comparison.ofDegree fillSign glueSign))
  {E M : (Comparison.ofDegree fillSign glueSign).Piece}

/-- **The centred values of matched pieces** differ by the sign of the monopoles, when the
translation is half the difference of the centres. -/
theorem value_eq_of_endMatching (F : EndMatching E.manifold M.manifold) {α : M.manifold.H →+ ℤ}
    (hα : M.manifold.IsAdmissible α) {s : M.manifold.H}
    (hs : M.base.1 + 2 • s = TorusManifold.mapH F.map E.base.1) {ν : ℤˣ}
    (hdata : ∀ d : D.Datum M, D.cl d = intClass (D.basis M) α → ∃ d₀ : D.Datum E,
      D.cl d₀ = intClass (D.basis E) (α.comp (TorusManifold.mapH F.map)) ∧
        ∃ e : D.Zero d₀ ≃ D.Zero d, (∀ z, D.cls (e z) = s + TorusManifold.mapH F.map (D.cls z)) ∧
          ∀ z, D.sgn (e z) = (ν : ℤ) * D.sgn z) :
    (Comparison.ofDegreeCentring fillSign glueSign).value D.valuation M α =
      HahnSeries.single 0 (ν : ℤ) * (Comparison.ofDegreeCentring fillSign glueSign).value
        D.valuation E (α.comp (TorusManifold.mapH F.map)) := by
  obtain ⟨d, hd⟩ := D.exists_datum_intClass hα
  obtain ⟨d₀, hd₀, e, hcls, hsgn⟩ := hdata d hd
  refine D.value_eq_of_equiv F.homologyEquiv ((F.isAdmissible_comp_iff α).2 hα) hα hd₀ hd e
    hcls hsgn _ ?_
  show α M.base.1 + 2 * α s = α (TorusManifold.mapH F.map E.base.1)
  rw [← hs, map_add, map_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

end SeibergWitten.TorsionSide.MonopoleCounts

end
