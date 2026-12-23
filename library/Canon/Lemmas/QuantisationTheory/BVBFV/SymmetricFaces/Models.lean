/-
The hidden faces of BF theory and of split Chern–Simons theory.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SymmetricFaces.Vanishing
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleGaugeData
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.BFHiddenFaces

/-!
# Hidden faces of the two models

For BF theory the hidden faces vanish for every propagator, for split Chern–Simons theory for
those symmetric up to a smooth form, as every admissible space of residual fields has.

## Main results

* `QuantisationTheory.BVBFV.hiddenFacesVanish_of_isBFOrSplitChernSimons`: **they vanish.**
-/

open scoped Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

/-- **The hidden faces of the two models vanish** on every admissible space of residual fields. -/
theorem hiddenFacesVanish_of_isBFOrSplitChernSimons {n : ℕ} {ι : Type} [hι : Fintype ι]
    [hι' : DecidableEq ι] {V : ∀ P : PolarisedManifold n, Interaction n P.M ι}
    {S : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}
    (h : IsBFOrSplitChernSimons V S Z) {P : PolarisedManifold n} {W : ResidualSpace P}
    (hW : W ∈ S P) : HiddenFacesVanish (V P) W.gaugeData := by
  have hcme := satisfiesCME_of_isBFOrSplitChernSimons h P
  have hU := isUnimodular_of_isBFOrSplitChernSimons h P
  cases h with
  | @bf _ _ i₁ hn 𝔤 _ _ b htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    exact hiddenFacesVanish_bf W.smooth_propagator b
  | @splitChernSimons _ i₁ i₂ 𝔤 _ _ B e hB he htr =>
    obtain rfl := Subsingleton.elim i₁ hι
    obtain rfl := Subsingleton.elim i₂ hι'
    exact hiddenFacesVanish_of_symmetric even_two two_ne_zero rfl W.smooth_propagator hW
      (fun _ _ => rfl) hcme hU

end QuantisationTheory.BVBFV
