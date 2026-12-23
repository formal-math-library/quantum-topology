/-
Factorizability of pointed braided categories.
-/
import Canon.Lemmas.TensorCat.Shimizu.Consequences
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.ToricLifts
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Factorizability of pointed braided categories

* `TensorCat.VecG.isFactorizable_iff_nondegenerate`: graded vector spaces are factorizable
  exactly when the pairing `c(g, h) c(h, g)` is non-degenerate.
* `TensorCat.VecG.isFactorizable_toric`, `TensorCat.VecG.not_nonempty_iso_toric`: the toric
  code is factorizable, and its factorization bifunctor is not symmetric in the two variables.
-/

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open groupCohomology.mulAbelianCocycles₃ (toCocycle)

variable {k : Type} [Field k] [IsAlgClosed k] {G : Type} [CommGroup G] [Finite G]
  (ζ : mulAbelianCocycles₃ G kˣ)

/-- Graded vector spaces are factorizable exactly when the pairing `c(g, h) c(h, g)` is
non-degenerate. -/
theorem isFactorizable_iff_nondegenerate :
    IsFactorizable k (VecG k (toCocycle ζ)) ↔
      ∀ g : G, (∀ h : G, ζ.1.2 g h * ζ.1.2 h g = 1) → g = 1 := by
  have hF := VecG.isFusion (k := k) (ω := toCocycle ζ)
  have := hF.toIsMultifusion.toIsFiniteAbelian
  have : Simple (𝟙_ (VecG k (toCocycle ζ))) := hF.simple_unit
  exact isFactorizable_iff_hasTrivialMugerCenter.trans hasTrivialMugerCenter_iff

/-- The toric code is factorizable. -/
theorem isFactorizable_toric :
    IsFactorizable ℂ (VecG ℂ (toCocycle (toricCocycle ℂ))) :=
  (isFactorizable_iff_nondegenerate _).2 (toricCocycle_nondegenerate two_ne_zero)

/-- In the toric code the values of the factorization bifunctor at `(δ_g, 𝟙)` and at
`(𝟙, δ_g)` differ for `g ≠ 1`. -/
theorem not_nonempty_iso_toric {g : Multiplicative (ZMod 2 × ZMod 2)} (hg : g ≠ 1) :
    ¬ Nonempty
      (((factorizationBifunctor (VecG ℂ (toCocycle (toricCocycle ℂ)))).obj
          (single ℂ _ g)).obj (𝟙_ _) ≅
        ((factorizationBifunctor (VecG ℂ (toCocycle (toricCocycle ℂ)))).obj (𝟙_ _)).obj
          (single ℂ _ g)) :=
  not_nonempty_iso_centralLifts_toric two_ne_zero hg

end VecG

end TensorCat
