import Canon.Lemmas.SkeinStructure.PlaneCurve.Twist.Germ
import Canon.PlaneCurve.HilbertSeries

/-!
# The series of the nested Hilbert schemes of a germ in two pairs of variables

The series of the nested punctual Hilbert schemes of a plane curve germ is written in the proofs in
the variables `Q` and `A` (`SkeinStructure.PlaneCurve.germSeries`). The official series is the same
series for `Q = q²` and `A = a²`.
-/

open LaurentPolynomial (T)

noncomputable section

namespace Published3.Links.GermSeries

/-- The substitution `A = a²` from the polynomials in `A` to the Laurent polynomials in `a`. -/
def squareVariable : Polynomial ℤ →ₐ[ℤ] LaurentPolynomial ℤ :=
  Polynomial.toLaurentAlg.comp (Polynomial.expand ℤ 2)

/-- The substitution `A = a²` is injective. -/
theorem squareVariable_injective : Function.Injective squareVariable :=
  Polynomial.toLaurent_injective.comp (Polynomial.expand_injective two_pos)

/-- The official series of the nested punctual Hilbert schemes of a germ is the series in `Q` and
`A` for `Q = q²` and `A = a²`: its coefficient at `q ^ (2 l)` is that at `Q ^ l`, and it has no
others. -/
theorem germSeries_agreement (f : PlaneCurve.convergentSeries) :
    PlaneCurve.nestedHilbertSeries f =
      HahnSeries.ofPowerSeries ℤ (LaurentPolynomial ℤ) (PowerSeries.mk fun n =>
        if Even n then
          squareVariable (PowerSeries.coeff (n / 2) (SkeinStructure.PlaneCurve.germSeries f))
        else 0) := by
  have h (n : ℕ) :
      squareVariable (PowerSeries.coeff n (SkeinStructure.PlaneCurve.germSeries f)) = ∑ᶠ m : ℕ,
        (AlgebraicTopology.eulerCharacteristic (PlaneCurve.nestedHilbertSpace f n m) :
          LaurentPolynomial ℤ) * (-T 2) ^ m := by
    rw [SkeinStructure.PlaneCurve.germSeries, PowerSeries.coeff_mk]
    refine (squareVariable.toRingHom.toAddMonoidHom.map_finsum_of_injective
      squareVariable_injective _).trans (finsum_congr fun m => ?_)
    simp [squareVariable]
  simp only [h]
  rfl

end Published3.Links.GermSeries

end
