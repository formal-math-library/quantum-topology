import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.CohomologyWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.VarietyDuality

/-!
# Duality exchanges the bounds for the weights

The dual of a complex `K` on a smooth stack is `RHom(K, Λ)` for the constant sheaf `Λ`. If its
weights are at most `-v`, then the weights of `K` are at least `v`. On a smooth variety, the converse
holds as well. So the weights of a complex on the quotient of a smooth variety by a group are at
least `v` if and only if the weights of the dual of the underlying complex are at most `-v`.

## Main results

* `WebsterWilliamson.Adic.hasWeightGE_of_hasWeightLE_dual`: complexes on a smooth stack.
* `WebsterWilliamson.Adic.hasWeightGE_iff_hasWeightLE_dual`: complexes on a smooth variety.
* `WebsterWilliamson.Adic.hasWeightGE_iff_hasWeightLE_dual_forgetGroup`: complexes on the quotient
  of a smooth variety.
-/

open CategoryTheory DerivedCategory Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.Adic

open QuotientStack ScalarExtension

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E] {v : ℤ}
  {K L : (constructibleComplex S F E).FullSubcategory}

/-- The upper bounds for the weights of a complex are those of the cohomology sheaves of a
lattice. -/
theorem hasWeightLE_ofLattice_iff : HasWeightLE v ((ofLattice S F E).obj L) ↔
    ∀ j, HasPointwiseWeights ((Plus.homologyFunctor _ j).obj L.obj).obj (Set.Iic (v + j)) := by
  refine hasWeightLE_iff_cohomologySheaf.trans (forall_congr' fun j ↦ ?_)
  let e := (ofKaroubiIso (R := IntegerRing E) (AlgebraicClosure ℚ_[ℓ]) (latticeSheaf S F E j)).app L
  refine .trans ?_ (RationalSheaf.hasPointwiseWeights_iff Set.nonempty_Iic)
  exact ⟨fun ⟨V, hV, ⟨r⟩⟩ ↦ ⟨V, hV, ⟨(Retract.ofIso e.symm).trans r⟩⟩,
    fun ⟨V, hV, ⟨r⟩⟩ ↦ ⟨V, hV, ⟨(Retract.ofIso e).trans r⟩⟩⟩

/-- The upper bounds for the weights of the dual `L` of a complex `K`. -/
theorem hasWeightLE_dual_iff (e : (dualComplex S F E).obj (op K.obj) ≅ Plus.ι.obj L.obj) :
    HasWeightLE v ((ofLattice S F E).obj L) ↔ ∀ j, HasPointwiseWeights
      ((Weil.dualHomology S F (IntegerRing E) ℓ j).obj
        (op ((adicι S F E).mapDerivedPlus.obj K.obj))) (Set.Iic (v + j)) := by
  refine hasWeightLE_ofLattice_iff.trans (forall_congr' fun j ↦ ?_)
  obtain ⟨i⟩ := nonempty_dualComplex_homology_iso (S := S) (F := F) (E := E) j
  let i' : ((extSystem S F E j).obj (op K.obj)).obj
      ((Plus.singleFunctor _ 0).obj (constantSheaf S F E)) ≅
        ((Plus.homologyFunctor _ j).obj L.obj).obj :=
    i.symm.app (op K.obj) ≪≫ (DerivedCategory.homologyFunctor _ j ⋙ (IsModule ℓ).ι).mapIso e
  exact .trans ⟨fun h ↦ h.of_iso i', fun h ↦ h.of_iso i'.symm⟩
    (hasPointwiseWeights_extSystem_iff K.property Set.nonempty_Iic j)

/-- **Weights and duality.** If the dual `L` of a complex `K` on a smooth stack has weights at most
`-v`, then `K` has weights at least `v`. -/
theorem hasWeightGE_of_hasWeightLE_dual (hS : S.HasSmoothSpace)
    (e : (dualComplex S F E).obj (op K.obj) ≅ Plus.ι.obj L.obj)
    (h : HasWeightLE (-v) ((ofLattice S F E).obj L)) : HasWeightGE v ((ofLattice S F E).obj K) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  exact hasWeightGE_ofLattice_iff_hasChartWeights.2 (Weil.hasChartWeights_of_dualHomology hS
    (cohomologyProperty_cartesianSystem (latticeComplex_mapDerivedPlus S F E K))
      ((hasWeightLE_dual_iff e).1 h))

/-- **Weights and duality.** A complex `K` on a smooth variety has weights at least `v` if and only
if its dual `L` has weights at most `-v`. -/
theorem hasWeightGE_iff_hasWeightLE_dual
    [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (S.Group A)] (hS : S.HasSmoothSpace)
    (e : (dualComplex S F E).obj (op K.obj) ≅ Plus.ι.obj L.obj) :
    HasWeightGE v ((ofLattice S F E).obj K) ↔ HasWeightLE (-v) ((ofLattice S F E).obj L) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  rw [hasWeightGE_ofLattice_iff_hasChartWeights, hasWeightLE_dual_iff e]
  exact Weil.hasChartWeights_iff_of_subsingleton hS
    (cohomologyProperty_cartesianSystem (latticeComplex_mapDerivedPlus S F E K))

/-- **Weights and duality.** A complex `K` on the quotient of a smooth variety by a group has weights
at least `v` if and only if the dual `L` of the underlying complex on the variety has weights at most
`-v`. -/
theorem hasWeightGE_iff_hasWeightLE_dual_forgetGroup (hS : S.HasSmoothSpace)
    {L : (constructibleComplex S.spaceStack F E).FullSubcategory}
    (e : (dualComplex S.spaceStack F E).obj (op ((forgetGroup S F E).obj K).obj) ≅
      Plus.ι.obj L.obj) :
    HasWeightGE v ((ofLattice S F E).obj K) ↔ HasWeightLE (-v) ((ofLattice _ F E).obj L) :=
  hasWeightGE_forgetGroup_iff.symm.trans (hasWeightGE_iff_hasWeightLE_dual hS e)

end WebsterWilliamson.Adic
