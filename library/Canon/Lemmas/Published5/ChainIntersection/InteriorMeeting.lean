/-
Simplices that meet in interior points only miss each other's boundary.
-/
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Knot.Blanchfield.CrossingIndex

/-!
# Simplices that meet in interior points only

* `AlgebraicTopology.chainsDisjoint_single`: each of them misses the boundary of the other.
-/

open CategoryTheory Simplicial Opposite Set

namespace AlgebraicTopology

variable {E : Type} [TopologicalSpace E]

/-- Simplices that meet in interior points only miss each other's boundary. -/
theorem chainsDisjoint_single {σ : (TopCat.toSSet.obj (TopCat.of E)) _⦋1⦌}
    {τ : (TopCat.toSSet.obj (TopCat.of E)) _⦋2⦌}
    (h : ∀ x y, SingularSimplex.toMap σ x = SingularSimplex.toMap τ y →
      (∀ i, 0 < x.1 i) ∧ ∀ i, 0 < y.1 i) (m n : ℤ) :
    ChainsDisjoint (singularChainBoundary E 1 (Finsupp.single σ m)) (Finsupp.single τ n) ∧
      ChainsDisjoint (Finsupp.single σ m) (singularChainBoundary E 2 (Finsupp.single τ n)) := by
  have hr : ∀ {n : ℕ} (ρ : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌) (k : ℤ),
      Finsupp.single ρ k ∈ singularChainsIn E (range (SingularSimplex.toMap ρ)) n :=
    fun ρ => single_mem_singularChainsIn_of_forall_mem _ fun z => mem_range_self z
  constructor
  · refine ChainsDisjoint.of_mem (singularChainBoundary_single_mem σ m) (hr τ n)
      (disjoint_left.2 ?_)
    rintro _ ⟨x, ⟨i, hi⟩, rfl⟩ ⟨y, hy⟩
    exact ((h x y hy.symm).1 i).ne' hi
  · refine ChainsDisjoint.of_mem (hr σ m) (singularChainBoundary_single_mem τ n)
      (disjoint_left.2 ?_)
    rintro _ ⟨x, rfl⟩ ⟨y, ⟨i, hi⟩, hy⟩
    exact ((h x y hy.symm).2 i).ne' hi

end AlgebraicTopology
