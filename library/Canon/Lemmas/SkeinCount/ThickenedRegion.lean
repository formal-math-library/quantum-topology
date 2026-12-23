/-
The skein of a plane region for counts is the framed skein of the thickened region.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.Coefficients
import Canon.Lemmas.SkeinStructure.PlacedSkein.Equiv

/-!
# The skein of a thickened region

The skein `SkeinCount.CountSkein F` of a plane region `F` is made of framed closed curves in space.
It is the framed HOMFLYPT skein `Homfly.FramedSkein` of the thickened surface
`SkeinCount.thickening F`, an oriented threefold, with Ekholm's and Shende's relations for the
variables `a` and `z`.

## Main result

* `SkeinCount.exists_countSkeinEquiv`: the isomorphism.
-/

open Homfly (ClosedLink ClosedSkein FramedSkein)
open Skein SkeinStructure.PlacedSkein
open scoped Manifold LaurentPolynomial LaurentSeries

noncomputable section

namespace SkeinCount

/-- **The skein for counts is the framed skein of the thickened surface**, in which a crossing
change is `z` times the smoothing, a positive twist of the framing is `a` and a circle is
`(a - a⁻¹) / z`.  A link of bands goes to the framed curves whose framed points it runs through. -/
theorem exists_countSkeinEquiv (F : Set ℂ) {δ : ℚ[T;T⁻¹]⸨X⸩}
    (hδ : δ * HahnSeries.single 1 1 = framingVar.val - framingVar⁻¹.val) :
    ∃ e : FramedSkein (thickeningOrientation F) framingVar.val (HahnSeries.single 1 1) δ
        ≃ₗ[ℚ[T;T⁻¹]⸨X⸩] CountSkein F,
      ∀ {n : ℕ} {b : Fin n → ℝ × ℝ → thickening F} (hb : IsBandFamily (𝓡 3) b) {T : ClosedLink F},
        IsBandsOf Subtype.val b T.1 →
          e (FramedSkein.mk _ _ _ δ b hb) = ClosedSkein.mk 1 framingVar⁻¹ _ T := by
  have h1 : (HahnSeries.single (-1) 1 : ℚ[T;T⁻¹]⸨X⸩) * HahnSeries.single 1 1 = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, mul_one]
    rfl
  have hz : (↑rootVar - ↑rootVar⁻¹ : ℚ[T;T⁻¹]⸨X⸩) = HahnSeries.single 1 1 :=
    LowDimensionalTopology.OoguriVafa.halfPower_sub_inv _
  have h := exists_thickeningEquiv F framingVar⁻¹ (z := HahnSeries.single 1 1) (δ := δ)
    (IsUnit.of_mul_eq_one _ ((mul_comm _ _).trans h1)) (by rw [inv_inv, hδ])
  rw [inv_inv, ← hz] at h
  rw [← hz]
  exact h

end SkeinCount
