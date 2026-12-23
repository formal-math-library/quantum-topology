import Canon.HigherCat.NCategory
import Canon.HigherCat.PostnikovTower
import Canon.Lemmas.HigherCat.BoundaryFilling
import Canon.Lemmas.HigherCat.BoundaryFillingInvariance
import Canon.Lemmas.HigherCat.ToComponents
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.PairEquivalence
import Canon.Lemmas.SSet.DiscreteOfNullSpheres

/-!
# n-categories are (n, n)-categories

An n-category, `HigherCat.IsNCategory`, is an `(∞, n)`-category whose n-morphisms between two
parallel (n-1)-morphisms form a homotopically discrete space. In an `(n + j, n)`-category,
`HigherCat.IsTruncatedInftyNCategory`, these spaces have no homotopy groups above degree `j`. For
`j = 0` the two notions agree.

## Main results

* `SharedLemmasB.TruncatedNCategories.isHomotopicallyDiscrete_iff`: for Kan complexes.
* `SharedLemmasB.TruncatedNCategories.isNCategory_iff`: the comparison.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace SharedLemmasB.TruncatedNCategories

/-- A Kan complex is homotopically discrete exactly when it is 0-truncated. -/
theorem isHomotopicallyDiscrete_iff (K : SSet.{u}) [hK : SSet.KanComplex K] :
    IsHomotopicallyDiscrete K ↔ IsTruncatedSpace 0 K := by
  refine ⟨fun h => ⟨hK, fun k hk => ?_⟩, fun h => ?_⟩
  · exact (IsWeakEquivalence.exists_comp_eq_iff (∂Δ[k]).ι h).2
      fun a => exists_boundary_ι_comp_eq_discrete hk a
  · obtain ⟨g, hg, hg'⟩ := SSet.isHomotopyEquivalence_componentsUnit ⟨K, hK⟩ fun n s =>
      h.2 _ (by omega) s
    exact (isWeakEquivalence_toComponents_iff_exists K).2
      ⟨_, _, isWeakEquivalence_of_homotopyInverse _ g (Quot.sound hg) (Quot.sound hg')⟩

/-- The n-categories are the `(n, n)`-categories. -/
theorem isNCategory_iff {n : ℕ} (X : NUpleSimplicialSpace.{u} n) :
    IsNCategory X ↔ IsTruncatedInftyNCategory 0 X := by
  induction n with
  | zero =>
    refine and_congr_right fun h => ?_
    have : SSet.KanComplex X.core := h.2.1 (zeroIndex 0)
    exact isHomotopicallyDiscrete_iff X.core
  | succ n ih =>
    refine and_congr_right fun h => forall₂_congr fun x y => (ih _).trans ?_
    exact and_iff_right (HigherFusion.PairEquivalence.isCompleteNFoldSegal_homSpace h x y)

end SharedLemmasB.TruncatedNCategories
