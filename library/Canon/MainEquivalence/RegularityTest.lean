import Canon.Lemmas.MainEquivalence.Nilpotency.RootDecomposition

/-!
# A test for regular nilpotent tangent vectors

Let `λ` be a dominant weight that is positive on all simple coroots, `V` the irreducible
representation with highest weight `λ` and `m` the value of `λ` at the sum of the positive coroots.
The `m`-th power of a sum `v` of negative root vectors carries the highest weight vector to a lowest
one and kills all other weight vectors, and it is zero exactly when `v` has no part at some simple
root.  So the regular nilpotent vectors over any field are the ones with `v ^ m ≠ 0` in `V`, and
then the line of `v ^ m` is the Borel subalgebra of `v`.

## Main definitions

* `HopfAlgebra.RegularityTest`: a representation, also a larger one, with these properties.
-/

noncomputable section

universe u

namespace HopfAlgebra

variable {k H Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι Y : Type*} [AddCommGroup Λ]
  [AddCommGroup Y] [Fintype ι]

/-- A generating representation and a highest weight vector of it, such that a fixed power of a sum
of negative root vectors kills all other weight vectors, and kills this one if a simple coordinate
vanishes. -/
structure RegularityTest (D : CellDatum k H ι Λ Y) (b : D.P.Base) where
  /-- The dimension of the representation. -/
  n : ℕ
  /-- The representation. -/
  rep : WeightRep D.torus n
  /-- The number of the highest weight vector. -/
  top : Fin n
  /-- The exponent. -/
  exponent : ℕ
  adjoin_eq_top : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ rep.c p.1 p.2) = ⊤
  exists_rootMat_top_ne_zero {i : ι} (hi : b.IsPos i) : ∃ q, rep.rootMat i top q ≠ 0
  mat_x_top {K : Type u} [Field K] [Algebra k K] {i : ι} (hi : ¬ b.IsPos i) (r : K) (q : Fin n) :
    rep.mat (D.x i r) top q = (1 : Matrix (Fin n) (Fin n) K) top q
  pow_apply_eq_zero {K : Type u} [Field K] [Algebra k K] {a : ι → K} (ha : ∀ i, b.IsPos i → a i = 0)
    (p : Fin n) {q : Fin n} (hq : q ≠ top) :
    (rep.tangentMat (bigCellTangent D.isRootHom (0, a)) ^ exponent) p q = 0
  ne_zero_of_pow_ne_zero {K : Type u} [Field K] [Algebra k K] {a : ι → K}
    (ha : ∀ i, b.IsPos i → a i = 0)
    (h : rep.tangentMat (bigCellTangent D.isRootHom (0, a)) ^ exponent ≠ 0) {i : ι}
    (hi : b.height i = -1) : a i ≠ 0
  pow_ne_zero {K : Type u} [Field K] [Algebra k K] {a : ι → K} (ha : ∀ i, b.IsPos i → a i = 0)
    (ha' : ∀ i, b.height i = -1 → a i ≠ 0) :
    rep.tangentMat (bigCellTangent D.isRootHom (0, a)) ^ exponent ≠ 0

end HopfAlgebra
