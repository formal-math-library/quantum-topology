import Canon.Lemmas.MainEquivalence.Frame.WeightedCohomology

/-!
# Operators that meet the characteristic variety cleanly

The operators of weighted coordinates may meet the characteristic variety of a module along an
affine space with coordinates `ξ_j`, for `j` in a set `J` of coordinates of weight at most zero.

## Main definitions

* `WeightedCoordinates.origin`: the ideal of the point where all symbols vanish.
* `WeightedCoordinates.IsClean`: the operators meet the characteristic variety cleanly.
-/

noncomputable section

namespace DifferentialFrame.WeightedCoordinates

variable {A R D : Type*} [CommRing A] [CommRing R] [Ring D] [Algebra A R] [Algebra A D] {n : ℕ}
  {Φ : DifferentialFrame R D n} (W : Φ.WeightedCoordinates A)

/-- The ideal of the points where the symbols of all operators and partners vanish. -/
def origin : Ideal (MvPolynomial (Fin n) R) :=
  Ideal.span (Set.range W.symbol ∪ Set.range W.partnerSymbol)

/-- **The operators meet the characteristic variety cleanly** in directions `J` of weight at most
zero: on the intersection the coordinates `ξ_j` determine the point, and near the origin the
operators `x_j` vanish on the characteristic variety where the other operators do. -/
structure IsClean (J : Finset (Fin n)) (M : Type*) [AddCommGroup M] [Module D M] : Prop where
  weight_nonpos : ∀ j ∈ J, W.weight j ≤ 0
  partnerSymbol_mem : ∀ P ∈ Φ.characteristicPrimes M, (∀ i, W.symbol i ∈ P.asIdeal) →
    (∀ j ∈ J, W.partnerSymbol j ∈ P.asIdeal) → ∀ i, W.partnerSymbol i ∈ P.asIdeal
  symbol_mem : ∀ P ∈ Φ.characteristicPrimes M, P.asIdeal ⊔ W.origin ≠ ⊤ →
    (∀ i ∉ J, W.symbol i ∈ P.asIdeal) → ∀ j ∈ J, W.symbol j ∈ P.asIdeal

end DifferentialFrame.WeightedCoordinates

end
