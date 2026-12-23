import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.Chains
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.Families

/-!
# The functions on the loci of a braid word

Let a semi-invariant function be given for every coordinate of the linear stack of a braid word. The
functions on a closed substack and on its intersections with the loci form a complex, which is exact
in positive degrees.

## Main results

* `WebsterWilliamson.exactAt_lociComplex`: the complex is exact in positive degrees.
-/

open CategoryTheory Limits StatementNotions.WebsterWilliamson.Edge

noncomputable section

namespace WebsterWilliamson

open QuotientStack

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ} {w : List (Fin (n - 1) × Bool)}

theorem exactAt_lociComplex (c : Coordinate w → SemiInvariant S) (J : Finset (Coordinate w)) {p : ℤ}
    (hp : 0 < p) : ((lociComplex (regularFunctor F ℓ c)).obj J).ExactAt p := by
  refine exactAt_cubeComplex (Z := withLoci.obj J ⋙ semiInvariantSets c) (fun T ↦ ?_) hp
  rintro _ ⟨j, hj, rfl⟩
  obtain hj | hj := Finset.mem_union.1 hj
  · exact .inl ⟨j, Finset.mem_union_left _ hj, rfl⟩
  · obtain ⟨b, hb, hj⟩ := Finset.mem_biUnion.1 hj
    exact .inr (Set.mem_iUnion₂.2 ⟨b, hb, j, Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨b, Finset.mem_singleton_self b, hj⟩), rfl⟩)

end WebsterWilliamson
