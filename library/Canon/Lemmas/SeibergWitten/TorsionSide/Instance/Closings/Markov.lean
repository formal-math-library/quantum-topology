/-
Markov invariance of the signed centred counts of closed braids.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Closings
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Slope
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Transport.Zero
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation.EndMatching

/-!
# Markov invariance from the monopoles

A matching of two exteriors by shears is linear, so it carries centres to centres and the
translation of the classes is half the difference of the centres.  When the monopoles correspond
with that translation and with the quotient of the signs of the two closings, the signed centred
values are Markov invariant.

## Main results

* `SeibergWitten.TorsionSide.BraidClosure.Decoration.value_eq_of_isSphereMatching`
* `SeibergWitten.TorsionSide.BraidClosure.Decoration.markov_of_monopoleCounts`
-/

open GroupRing Braid

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] TorusSystem.addCommGroupH MonopoleCounts.homologyGroup

namespace BraidClosure.Decoration

variable {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
  {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
  (D : MonopoleCounts (Comparison.ofDegree fillSign glueSign))
  {Γ : ClosingSigns (geometricSystem (Comparison.ofDegree fillSign glueSign))}
  (P : Decoration Γ)

/-- **The signed centred values agree along matchings from the sphere**, when shears of the ends
carry data to data with the translation of the centres and the signs of the closings. -/
theorem value_eq_of_isSphereMatching
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hdata : ∀ (d d' : Σ x, BraidClosure x)
      (F : EndMatching (P.piece d).manifold (P.piece d').manifold),
      IsSphereMatching F →
      ∀ s : (P.piece d').manifold.H,
        (P.base d').1 + 2 • s = TorusManifold.mapH F.map (P.base d).1 →
        ∀ δ : D.Datum (P.piece d'),
          D.cl δ = intClass (D.basis (P.piece d')) (meridianClass d') →
          ∃ δ₀ : D.Datum (P.piece d),
            D.cl δ₀ = intClass (D.basis (P.piece d))
              ((meridianClass d').comp (TorusManifold.mapH F.map)) ∧
            ∃ e : D.Zero δ₀ ≃ D.Zero δ,
              (∀ z, D.cls (e z) = s + TorusManifold.mapH F.map (D.cls z)) ∧
              ∀ z, D.sgn (e z) =
                ((Γ.sign (P.closing d) * Γ.sign (P.closing d') : ℤˣ) : ℤ) * D.sgn z)
    {d d' : Σ x, BraidClosure x} (F : EndMatching (P.piece d).manifold (P.piece d').manifold)
    (hF : IsSphereMatching F) :
    HahnSeries.single 0 (Γ.sign (P.closing d) : ℤ) *
        (Comparison.ofDegreeCentring fillSign glueSign).value D.valuation (P.piece d)
          (meridianClass d) =
      HahnSeries.single 0 (Γ.sign (P.closing d') : ℤ) *
        (Comparison.ofDegreeCentring fillSign glueSign).value D.valuation (P.piece d')
          (meridianClass d') := by
  have hc := hF.comp_meridianClass
  obtain ⟨L, hL⟩ := F.exists_isLinear_of_slope fun i =>
    let ⟨k, hk⟩ := hF.exists_torusMap_eq i
    ⟨1, 0, k, 1, by simp, hk⟩
  obtain ⟨s, hs⟩ := heven _ _ (P.base d').1 (P.base d').2.1
    (EndMatching.isCentre_homologyEquiv hL (P.base d).2.2) (P.base d').2.2
  have hs' : (P.base d').1 + 2 • -s = TorusManifold.mapH F.map (P.base d).1 := by
    rw [hs]
    abel
  have hv := D.value_eq_of_endMatching (E := P.piece d) (M := P.piece d') F
    (isAdmissible_meridianClass d') hs'
    (ν := Γ.sign (P.closing d) * Γ.sign (P.closing d'))
    (fun δ hδ => hdata d d' F hF (-s) hs' δ hδ)
  erw [hc] at hv
  erw [hv]
  rw [← mul_assoc, HahnSeries.single_mul_single, add_zero, ← Units.val_mul,
    mul_left_comm, Int.units_mul_self, mul_one]

/-- **The counts of closed braids are Markov invariant**, when shears of the ends carry data to
data with the translation of the centres and the signs of the closings. -/
theorem markov_of_monopoleCounts
    (heven : ∀ (E : TorusManifold) (m m' : E.H), ConnectedSpace E.carrier → E.IsCentre m →
      E.IsCentre m' → ∃ s : E.H, m' = m + 2 • s)
    (hdata : ∀ (d d' : Σ x, BraidClosure x)
      (F : EndMatching (P.piece d).manifold (P.piece d').manifold),
      IsSphereMatching F →
      ∀ s : (P.piece d').manifold.H,
        (P.base d').1 + 2 • s = TorusManifold.mapH F.map (P.base d).1 →
        ∀ δ : D.Datum (P.piece d'),
          D.cl δ = intClass (D.basis (P.piece d')) (meridianClass d') →
          ∃ δ₀ : D.Datum (P.piece d),
            D.cl δ₀ = intClass (D.basis (P.piece d))
              ((meridianClass d').comp (TorusManifold.mapH F.map)) ∧
            ∃ e : D.Zero δ₀ ≃ D.Zero δ,
              (∀ z, D.cls (e z) = s + TorusManifold.mapH F.map (D.cls z)) ∧
              ∀ z, D.sgn (e z) =
                ((Γ.sign (P.closing d) * Γ.sign (P.closing d') : ℤˣ) : ℤ) * D.sgn z)
    (d d' : Σ x, BraidClosure x) (h : MarkovEquiv d.1 d'.1) :
    HahnSeries.single 0 (Γ.sign (P.closing d) : ℤ) *
        (Comparison.ofDegreeCentring fillSign glueSign).value D.valuation (P.piece d)
          (meridianClass d) =
      HahnSeries.single 0 (Γ.sign (P.closing d') : ℤ) *
        (Comparison.ofDegreeCentring fillSign glueSign).value D.valuation (P.piece d')
          (meridianClass d') :=
  P.markov_of_natural (fun _ _ F hF => P.value_eq_of_isSphereMatching D heven hdata F hF) d d' h

end BraidClosure.Decoration

end SeibergWitten.TorsionSide

end
