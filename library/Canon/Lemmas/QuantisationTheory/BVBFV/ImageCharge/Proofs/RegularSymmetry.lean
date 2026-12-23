/-
The regularised propagators of symmetric gauge fixings are symmetric up to smooth forms.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.JoinedSymmetric
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.RegularWidths
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricSum

/-!
# Symmetry of the regularised propagators

The regularised propagators of small widths differ from the charge by smooth forms, so with
symmetric gauge fixings of the pieces they are symmetric up to smooth forms.

## Main results

* `QuantisationTheory.BVBFV.isSymmetricUpToSmooth_regularPropagator`
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open SeamRegularisation

section Regular

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta E : P.PairForm (n + 1)}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)}
  {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {V U : Set P.M}
  {B : G.S × ℝ → P.M} {p : P.M → G.S} {δ δ' ε : ℝ} {χ ψ : P.M × P.M → ℝ}
  {R : P.PairForm (n + 1)}
  {Ψ : (z : (G.S × G.S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {C T : P.PairForm (n + 2)}

/-- **The regularised propagators of symmetric gauge fixings are symmetric up to smooth forms.** -/
theorem isSymmetricUpToSmooth_regularPropagator
    (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (h₁ : IsSymmetricUpToSmooth gf₁.propagator) (h₂ : IsSymmetricUpToSmooth gf₂.propagator)
    (h : IsRegularisation A es t ν G.seam V B p δ δ' χ ψ eta U R Ψ C T)
    (hE : ∀ x ∈ (range G.seam)ᶜ ×ˢ (range G.seam)ᶜ, E x = eta x)
    (hR : ∀ x, x.1 ≠ x.2 ∨ x.1 ∈ range G.seam → R x = E x - chargePart A χ ψ eta x +
      absolutePullback t (imageHeightForm A es ν χ) x)
    (hseam : ∀ s, ∀ᶠ y in 𝓝 (G.seam s, G.seam s), χ y = 1 ∧ ψ y = 0)
    (hε : ε ∈ Ioo 0 (δ' / 32)) :
    IsSymmetricUpToSmooth
      (regularPropagator A es t ν χ ψ eta V B p R Ψ T (imageDifferential A es ν χ) ε) := by
  have := isSymmetricUpToSmooth_add (isSymmetricUpToSmooth_chargePart h₁ h₂ hJ h hE hR hseam)
    (h.isSmoothForm_sub_chargePart hε)
  rwa [add_sub_cancel] at this

end Regular

end QuantisationTheory.BVBFV

end
