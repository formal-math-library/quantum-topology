/-
The two lifts to the centre in pointed braided categories.
-/
import Canon.Lemmas.TensorCat.Shimizu.CentralLifts
import Canon.Lemmas.TensorCat.VecG.SuperModels

/-!
# The two lifts to the centre of graded vector spaces

* `TensorCat.VecG.not_nonempty_iso_centralLifts_toric`: in the toric code the product of the two
  lifts is not symmetric in the two variables.
-/

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open groupCohomology.mulAbelianCocycles₃ (toCocycle)

/-- In the toric code the product of the two lifts takes values at `(δ_g, 𝟙)` and at `(𝟙, δ_g)`
that are not isomorphic, for `g ≠ 1`. -/
theorem not_nonempty_iso_centralLifts_toric {k : Type} [Field k] (h2 : (2 : k) ≠ 0)
    {g : Multiplicative (ZMod 2 × ZMod 2)} (hg : g ≠ 1) :
    ¬ Nonempty
      ((DrinfeldCenter.ofBraided (VecG k (toCocycle (toricCocycle k)))).obj (single k _ g) ⊗
          (DrinfeldCenter.ofReverseBraided _).obj (𝟙_ _) ≅
        (DrinfeldCenter.ofBraided (VecG k (toCocycle (toricCocycle k)))).obj (𝟙_ _) ⊗
          (DrinfeldCenter.ofReverseBraided _).obj (single k _ g)) := fun ⟨z⟩ =>
  hg (toricCocycle_nondegenerate h2 g fun x =>
    (mugerCenter_iff _).1 (mugerCenter_of_centralLifts_iso z) PUnit.unit x)

end VecG

end TensorCat
