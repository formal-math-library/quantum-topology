import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.CohomologyWeights
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.RationalEigenvalues

/-!
# Mixed sheaves with coefficients in the algebraic closure

A sheaf with coefficients in the algebraic closure of the `ℓ`-adic numbers is mixed, if it has a
finite filtration with pointwise pure quotients, whose weights are the pointwise weights of the
sheaf. For an `ℓ`-adic sheaf this is the same as a filtration by `ℓ`-adic sheaves. So the weights of
a complex are at most `v` if and only if those of its cohomology sheaf in degree `j` are at most
`v + j`, for every `j`.

## Main definitions

* `WebsterWilliamson.IsPureIn U`: the sheaves with coefficients in the algebraic closure that are
  pointwise pure of a weight in the set `U`.

## Main results

* `WebsterWilliamson.hasPointwiseWeights_iff_large`: the pointwise weights of an `ℓ`-adic sheaf.
* `WebsterWilliamson.Adic.hasWeightLE_iff_hasFiniteFiltration`: the weights of a complex.
-/

open CategoryTheory Idempotents Limits TensorProduct DerivedCategory
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {U : Set ℤ}

/-- The sheaves with coefficients in the algebraic closure that are pointwise pure of a weight in
the set `U`. -/
def IsPureIn (U : Set ℤ) : ObjectProperty (LargeSheaf S F E) := fun V ↦ ∃ u ∈ U, IsPureLarge u V

instance : (IsPureIn U : ObjectProperty (LargeSheaf S F E)).IsClosedUnderSubobjects where
  prop_of_mono i _ := fun ⟨u, hu, h⟩ ↦ ⟨u, hu, (IsPureLarge u).prop_of_mono i h⟩

/-- A Weil sheaf is mixed, if a map to a mixed sheaf with coefficients in the algebraic closure
kills no map to the sheaf. -/
theorem hasPointwiseWeights_of_isRationallyMono (hU : U.Nonempty)
    {V : WeilSystem S F (IntegerRing E)} {W : LargeSheaf S F E}
    {φ : (toLargeSheaf S F E).obj V ⟶ W} (hφ : ScalarExtension.IsRationallyMono φ)
    (hW : HasFiniteFiltration (IsPureIn U) W) : HasPointwiseWeights V U := by
  refine ScalarExtension.HasFiniteFiltration.of_isRationallyMono (Q := hasPureWeight S F _ U)
    (Q' := IsPureIn U) (fun W hW ↦ ?_) (fun φ hφ ⟨u, hu, h⟩ ↦
      ⟨u, hu, isPointwisePure_of_isRationallyMono hφ h⟩) hW φ hφ
  obtain ⟨u, hu⟩ := hU
  have h (P : GeometricPoint S F) (n : ℕ) (f : frobeniusPoint^[n] P.toPoint ≅ P.toPoint) :=
    (Rep.isZero_iff _ _ _).1 ((largeStalk E f).map_isZero hW)
  exact ⟨u, hu, fun P n f hn α v hv ↦ (hv ((h P n f).elim _ _)).elim⟩

/-- The pointwise weights of a Weil sheaf are those of the sheaf with coefficients in the algebraic
closure. -/
theorem hasPointwiseWeights_iff_large (hU : U.Nonempty) {V : WeilSystem S F (IntegerRing E)} :
    HasPointwiseWeights V U ↔ HasFiniteFiltration (IsPureIn U) ((toLargeSheaf S F E).obj V) :=
  ⟨fun h ↦ HasFiniteFiltration.map_functor (Q' := hasPureWeight S F _ U)
    (fun _ ⟨u, hu, h⟩ ↦ ⟨u, hu, isPureLarge_of_isPointwisePure h⟩) h,
    hasPointwiseWeights_of_isRationallyMono hU (ScalarExtension.isRationallyMono_id V)⟩

/-- A sheaf with coefficients in the algebraic closure is mixed with pointwise weights in the set
`U` if and only if it has a finite filtration whose quotients are pointwise pure with weights in
`U`. -/
theorem Adic.RationalSheaf.hasPointwiseWeights_iff_hasFiniteFiltration (hU : U.Nonempty)
    {M : Adic.RationalSheaf S F E} :
    M.HasPointwiseWeights U ↔ HasFiniteFiltration (IsPureIn U) M := by
  refine ⟨fun ⟨V, hV, ⟨r⟩⟩ ↦ ?_, fun h ↦ ?_⟩
  · exact (HasFiniteFiltration (IsPureIn U)).prop_of_mono r.i
      ((hasPointwiseWeights_iff_large hU).1 hV)
  · obtain ⟨V, φ, hφ, r⟩ := ScalarExtension.exists_isRationallyMono M
    exact ⟨V, hasPointwiseWeights_of_isRationallyMono hU hφ h, r⟩

/-- A complex has weights at most `v` if and only if its cohomology sheaf in degree `j` has a finite
filtration whose quotients are pointwise pure with weights at most `v + j`, for every `j`. -/
theorem Adic.hasWeightLE_iff_hasFiniteFiltration [S.IsAlgebraic] [NeZero (ℓ : k)]
    {K : Adic.RationalComplex S F E} {v : ℤ} : Adic.HasWeightLE v K ↔ ∀ j,
      HasFiniteFiltration (IsPureIn (Set.Iic (v + j))) ((Adic.cohomologySheaf S F E j).obj K) :=
  Adic.hasWeightLE_iff_cohomologySheaf.trans (forall_congr' fun _ ↦
    Adic.RationalSheaf.hasPointwiseWeights_iff_hasFiniteFiltration Set.nonempty_Iic)

end WebsterWilliamson
