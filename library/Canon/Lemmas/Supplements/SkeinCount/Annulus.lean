/-
The Euler characteristic of the annulus.
-/
import Canon.Lemmas.Manifold.CircleProdEuler
import Canon.Lemmas.SkeinCount.Elliptic.Pieces

/-!
# The Euler characteristic of the annulus

The annulus has Euler characteristic zero (`Supplements.SkeinCount.eulerCharacteristic_annulus`).
-/

namespace Supplements.SkeinCount

open AlgebraicTopology

/-- The annulus has Euler characteristic zero. -/
theorem eulerCharacteristic_annulus : eulerCharacteristic Canon.Models.Annulus.Ann = 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have : ContractibleSpace unitInterval := (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
  have e : Canon.Models.Annulus.Ann ≃ₜ Circle × unitInterval :=
    (AddCircle.homeomorphCircle one_ne_zero).prodCongr (Homeomorph.refl _)
  rw [eulerCharacteristic_eq_of_homotopyEquiv e.toHomotopyEquiv]
  exact (Manifold.eulerCharacteristic_circle_prod_eq_zero
    isHomologyFinite_of_contractibleSpace).2

end Supplements.SkeinCount
