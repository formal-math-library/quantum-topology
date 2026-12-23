import Canon.Bridge.Proofs.InfinityCat.Sifted.UliftSifted
import Canon.Lemmas.DerivedGeometry.DGModule.GeneratorValues
import Canon.Lemmas.DerivedGeometry.DGModule.ValueCoefficients
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.DeRhamLine.TowerModel

/-!
# The values over the tower of thickenings

For a module `M` at a point `y` the last coefficient maps the values of `M` over the thickening
of order `i + 1` to those over the algebra of `y`.  Over each stage these maps identify the values
with a finite power, and after the exponential map they identify the maps out of the free module
on countably many generators at `y` with the countable power, the `i`-th component being the
`i`-th value divided by `i!`.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial Limits

namespace SatakeTheory.RankOne.SSet.Ulift

open _root_.SSet.Ulift

/-- Lifting a map into a product keeps lifting against monomorphisms. -/
theorem rlp_pi_lift_map {ι : Type} {X : SSet.{u}} {Y : ι → SSet.{u}} (f : ∀ i, X ⟶ Y i)
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp (Pi.lift f)) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (Pi.lift fun i => SSet.uliftFunctor.{u + 1}.map (f i)) := by
  have : PreservesLimitsOfSize.{0, 0} SSet.uliftFunctor.{u + 1, u} :=
    inferInstanceAs (PreservesLimitsOfSize.{0, 0}
      ((Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj CategoryTheory.uliftFunctor.{u + 1, u}))
  rw [← map_lift_piComparison]
  exact MorphismProperty.comp_mem _ _ _ ((rlp_monomorphisms_map_iff.{u + 1} _).2 h)
    fun _ _ _ _ => inferInstance

end SatakeTheory.RankOne.SSet.Ulift

end
