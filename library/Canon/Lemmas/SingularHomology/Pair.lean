/-
The long exact sequence of a pair in terms of elements.
-/
import Canon.AlgebraicTopology.RelativeHomology
import Canon.Lemmas.SingularHomology.RelativeFunctor
import Canon.Lemmas.SingularHomology.CycleClass
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# The exact sequence of a pair, in terms of elements

The long exact sequence of a pair `(A, B)` of subsets of a space, for the relative homology
`AlgebraicTopology.relativeHomology`, stated on elements with the calculus of classes of cycles
of `Canon/Lemmas/SingularHomology/CycleClass.lean`.

## Main results

* `AlgebraicTopology.relativeHomology.boundary_eq_zero_iff`,
  `AlgebraicTopology.relativeHomology.inclusionHomologyMap_eq_zero_iff`,
  `AlgebraicTopology.relativeHomology.fromAbsolute_eq_zero_iff`: exactness of the sequence of a
  pair at its three kinds of terms.
* `AlgebraicTopology.relativeHomology.boundary_cycleClass`: the connecting map on the class of
  a relative cycle.
-/

open CategoryTheory Limits Hurewicz

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

section Pair

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (h : B ⊆ A)

/-- The map `H_n(B; R) → H_n(A; R)` induced by the inclusion of a subset `B ⊆ A`. -/
noncomputable def inclusionHomologyMap (n : ℕ) :
    (singularChainComplexB R B).homology n ⟶ (singularChainComplexB R A).homology n :=
  HomologicalComplex.homologyMap (inclusionChainMap R A B h) n

/-- Exactness of the sequence of a pair at `H_{n+1}(A, B)`: a relative class has vanishing
boundary exactly when it comes from `H_{n+1}(A)`. -/
theorem relativeHomology.boundary_eq_zero_iff (n : ℕ) (z : relativeHomology R A B h (n + 1)) :
    (relativeHomology.boundary R A B h n).hom z = 0 ↔
      ∃ x, (relativeHomology.fromAbsolute R A B h (n + 1)).hom x = z := by
  constructor
  · intro hz
    exact (ShortComplex.moduleCat_exact_iff _).1
      ((pairShortComplex_shortExact R A B h).homology_exact₃ (n + 1) n rfl) z hz
  · rintro ⟨x, rfl⟩
    have h1 := relativeHomology.fromAbsolute_comp_boundary R A B h n
    exact congrArg (fun f => f.hom x) h1

/-- Exactness of the sequence of a pair at `H_n(B)`: a class of `B` dies in `A` exactly when it
is the boundary of a relative class. -/
theorem relativeHomology.inclusionHomologyMap_eq_zero_iff (n : ℕ)
    (y : (singularChainComplexB R B).homology n) :
    (inclusionHomologyMap R A B h n).hom y = 0 ↔
      ∃ z, (relativeHomology.boundary R A B h n).hom z = y := by
  constructor
  · intro hy
    exact (ShortComplex.moduleCat_exact_iff _).1
      ((pairShortComplex_shortExact R A B h).homology_exact₁ (n + 1) n rfl) y hy
  · rintro ⟨z, rfl⟩
    have h1 := (pairShortComplex_shortExact R A B h).δ_comp (n + 1) n rfl
    exact congrArg (fun f => f.hom z) h1

/-- Exactness of the sequence of a pair at `H_n(A)`: a class of `A` dies in `H_n(A, B)` exactly
when it comes from `H_n(B)`. -/
theorem relativeHomology.fromAbsolute_eq_zero_iff (n : ℕ)
    (x : (singularChainComplexB R A).homology n) :
    (relativeHomology.fromAbsolute R A B h n).hom x = 0 ↔
      ∃ y, (inclusionHomologyMap R A B h n).hom y = x := by
  constructor
  · intro hx
    exact (ShortComplex.moduleCat_exact_iff _).1
      ((pairShortComplex_shortExact R A B h).homology_exact₂ n) x hx
  · rintro ⟨y, rfl⟩
    have h1 : inclusionHomologyMap R A B h n ≫ relativeHomology.fromAbsolute R A B h n = 0 := by
      have h2 := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
        (inclusionChainMap_toRelativeChainComplex R h)
      simp only [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_zero] at h2
      exact h2
    exact congrArg (fun f => f.hom y) h1

/-- The connecting map of a pair on elements: if the boundary of a chain `x₂` of `A` is the
image of a chain `x₁` of `B`, then the connecting map `H_{n+1}(A, B) → H_n(B)` sends the class
of `x₂` modulo `B` to the class of `x₁`. -/
theorem relativeHomology.boundary_cycleClass (n : ℕ)
    (x₂ : (singularChainComplexB R A).X (n + 1)) (x₁ : (singularChainComplexB R B).X n)
    (hx : ((inclusionChainMap R A B h).f n).hom x₁ =
      ((singularChainComplexB R A).d (n + 1) n).hom x₂) :
    (relativeHomology.boundary R A B h n).hom
        (cycleClass R (relativeChainComplex R A B h) (n + 1)
          (((toRelativeChainComplex R A B h).f (n + 1)).hom x₂)) =
      cycleClass R (singularChainComplexB R B) n x₁ :=
  δ_cycleClass R (pairShortComplex_shortExact R A B h) n x₂ x₁ hx

/-- The map from absolute to relative homology sends the class of a cycle of `A` to the class
of its image among the relative chains. -/
theorem relativeHomology.fromAbsolute_cycleClass (n : ℕ)
    (x : (singularChainComplexB R A).X n) (hx : IsCycle R (singularChainComplexB R A) n x) :
    (relativeHomology.fromAbsolute R A B h n).hom (cycleClass R (singularChainComplexB R A) n x) =
      cycleClass R (relativeChainComplex R A B h) n
        (((toRelativeChainComplex R A B h).f n).hom x) :=
  homologyMap_cycleClass R (toRelativeChainComplex R A B h) n x hx

end Pair

end AlgebraicTopology
