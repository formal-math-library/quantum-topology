import Canon.Lemmas.SingularHomology.PairExcision

/-!
# Homology of a space along a subset

For a subset `A` of a space `Y` the relative homology `H_i(Y, Y ∖ A; R)` is the homology of `Y`
along `A`, written `H_i(Y | A; R)`; for `B ⊆ A` the inclusion of pairs gives the restriction
`H_i(Y | A; R) → H_i(Y | B; R)`.  This file fixes the notation for these modules and maps, and
the two properties of a closed set `A` that are proved for compact subsets of manifolds by
induction over unions: the vanishing of `H_i(Y | A; R)` above a degree `n`, and the detection of
the classes of `H_n(Y | A; R)` by their restrictions to the points of `A`.

## Main definitions

* `AlgebraicTopology.homologyAlong R A i`: the module `H_i(Y | A; R) = H_i(Y, Y ∖ A; R)`.
* `AlgebraicTopology.homologyAlong.restrict R h i`: the restriction
  `H_i(Y | A; R) → H_i(Y | B; R)` for `h : B ⊆ A`.
* `AlgebraicTopology.VanishesAlongAbove R n A`: `H_i(Y | A; R) = 0` for every `i > n`.
* `AlgebraicTopology.IsDetectedAlong R n A`: a class of `H_n(Y | A; R)` whose restriction to
  every point of `A` vanishes is zero.
-/

open CategoryTheory Limits Set

universe u v

namespace AlgebraicTopology

variable (R : Type v) [CommRing R] {Y : Type u} [TopologicalSpace Y]

/-- The homology `H_i(Y | A; R) = H_i(Y, Y ∖ A; R)` of a space `Y` along a subset `A`: the
relative singular homology of the pair formed by `Y` and the complement of `A`. -/
noncomputable abbrev homologyAlong (A : Set Y) (i : ℕ) : ModuleCat.{max u v} R :=
  relativeHomology R (univ : Set Y) Aᶜ (subset_univ _) i

/-- The restriction `H_i(Y | A; R) → H_i(Y | B; R)` for `B ⊆ A`, induced by the inclusion of the
pair `(Y, Y ∖ A)` into the pair `(Y, Y ∖ B)`. -/
noncomputable def homologyAlong.restrict {A B : Set Y} (h : B ⊆ A) (i : ℕ) :
    homologyAlong R A i ⟶ homologyAlong R B i :=
  relativeHomology.map R (ContinuousMap.id Y) (subset_univ _) (subset_univ _) (mapsTo_univ _ _)
    (fun _ hx => compl_subset_compl.2 h hx) i

/-- The restriction along `A ⊆ A` is the identity. -/
theorem homologyAlong.restrict_self (A : Set Y) (i : ℕ) :
    homologyAlong.restrict R (Subset.refl A) i = 𝟙 _ :=
  relativeHomology.map_id R _ _ _ i

/-- Restrictions compose. -/
theorem homologyAlong.restrict_comp {A B C : Set Y} (h : B ⊆ A) (h' : C ⊆ B) (i : ℕ) :
    homologyAlong.restrict R h i ≫ homologyAlong.restrict R h' i =
      homologyAlong.restrict R (h'.trans h) i :=
  relativeHomology.map_id_comp_map_id R _ _ _ _ _ _ _ _ _ i

/-- Restrictions compose, on elements. -/
theorem homologyAlong.restrict_restrict {A B C : Set Y} (h : B ⊆ A) (h' : C ⊆ B) (i : ℕ)
    (α : homologyAlong R A i) :
    (homologyAlong.restrict R h' i).hom ((homologyAlong.restrict R h i).hom α) =
      (homologyAlong.restrict R (h'.trans h) i).hom α :=
  congrArg (fun f => f.hom α) (homologyAlong.restrict_comp R h h' i)

/-- The homology of `Y` along `A` vanishes in every degree above `n`. -/
def VanishesAlongAbove (n : ℕ) (A : Set Y) : Prop :=
  ∀ i, n < i → ∀ α : homologyAlong R A i, α = 0

/-- The classes of `H_n(Y | A; R)` are detected by the points of `A`: a class whose restriction
to `H_n(Y | x; R)` vanishes for every point `x` of `A` is zero. -/
def IsDetectedAlong (n : ℕ) (A : Set Y) : Prop :=
  ∀ α : homologyAlong R A n,
    (∀ x (hx : x ∈ A), (homologyAlong.restrict R (singleton_subset_iff.2 hx) n).hom α = 0) →
      α = 0

end AlgebraicTopology
