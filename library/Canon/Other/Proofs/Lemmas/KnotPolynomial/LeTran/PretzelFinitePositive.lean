import Canon.Other.Proofs.Lemmas.KnotPolynomial.LeTran.PretzelBottom
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.MeridianCurve

/-!
# Finiteness for the `(-2, 3, 2n + 1)` pretzel knots with `n ≥ 3`

The meridian curve and the resolved bottom curves give both relations within the arc bounds, so
the localised skein module of the model knot is finitely generated.

## Main results

* `Canon.PretzelTwoThree.localizedSkeinModule_modelKnot_finite_of_three_le`
-/

noncomputable section

open scoped LaurentPolynomial

-- Needed to find the module structures over a localisation.
set_option maxSynthPendingDepth 3

namespace Canon.PretzelTwoThree

/-- For `n ≥ 3` the model knot of `(-2, 3, 2n + 1)` has a finitely generated localised skein
module. -/
theorem localizedSkeinModule_modelKnot_finite_of_three_le {n : ℤ} (hn : 3 ≤ n) :
    Module.Finite LocalizedMeridianRing (modelKnot n).LocalizedSkeinModule := by
  lift n to ℕ using by omega
  have hn' : 3 ≤ n := by exact_mod_cast hn
  exact localizedSkeinModule_modelKnot_finite hn'
    (fun e h₀ h₁ h₂ a b => exists_meridian_relation n e h₀ h₁ h₂ a b)
    fun e h₀ h₁ h₂ k l => exists_arcRelation_bottom hn' e h₀ h₁ h₂ k l

end Canon.PretzelTwoThree

end
