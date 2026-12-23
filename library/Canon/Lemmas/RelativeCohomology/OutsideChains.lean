/-
Singular chains modulo those carried by a subset, on the simplices outside it.
-/
import Canon.Lemmas.AlgebraicTopology.ChainSupport
import Canon.Lemmas.Algebra.Homology.DualQuasiIso

/-!
# The chains of a pair, on the simplices outside the subset

The singular chains of `X` modulo those carried by `S` are the free group on the singular
simplices which do not lie in `S`.

## Main definitions

* `AlgebraicTopology.OutsideSimplex X S n`: the singular simplices not lying in `S`.
* `AlgebraicTopology.toOutside S n`: the projection of the chains.
* `AlgebraicTopology.outsideBoundary S n`: the boundary of the quotient complex.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] (S : Set X)

/-- The singular simplices of `X` which do not lie in `S`. -/
abbrev OutsideSimplex (n : ℕ) : Type u :=
  {σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ // ¬∀ t, SingularSimplex.toMap σ t ∈ S}

/-- The projection of the chains to the simplices which do not lie in `S`. -/
def toOutside (n : ℕ) : singularChain X n →ₗ[ℤ] (OutsideSimplex S n →₀ ℤ) :=
  Finsupp.lcomapDomain Subtype.val Subtype.val_injective

/-- The boundary of the chains modulo those carried by `S`. -/
def outsideBoundary (n : ℕ) : (OutsideSimplex S (n + 1) →₀ ℤ) →ₗ[ℤ] (OutsideSimplex S n →₀ ℤ) :=
  toOutside S n ∘ₗ singularChainBoundary X (n + 1) ∘ₗ Finsupp.lmapDomain ℤ ℤ Subtype.val

/-- The projection is onto. -/
theorem toOutside_surjective (n : ℕ) : Function.Surjective (toOutside S n) :=
  (Finsupp.leftInverse_lcomapDomain_mapDomain _ Subtype.val_injective).surjective

/-- The projection kills exactly the chains carried by `S`. -/
theorem toOutside_eq_zero_iff {n : ℕ} {c : singularChain X n} :
    toOutside S n c = 0 ↔ c ∈ singularChainsIn X S n := by
  rw [mem_singularChainsIn_iff]
  constructor
  · intro h σ hσ
    by_contra hne
    exact Finsupp.mem_support_iff.1 hσ (DFunLike.congr_fun h ⟨σ, hne⟩)
  · intro h
    ext σ
    by_contra hne
    exact σ.2 (h σ.1 (Finsupp.mem_support_iff.2 hne))

/-- The kernel of the projection is the chains carried by `S`. -/
theorem ker_toOutside (n : ℕ) : LinearMap.ker (toOutside S n) = singularChainsIn X S n :=
  Submodule.ext fun _ => toOutside_eq_zero_iff S

/-- The projection commutes with the boundaries. -/
theorem toOutside_singularChainBoundary (n : ℕ) (c : singularChain X (n + 1)) :
    toOutside S n (singularChainBoundary X (n + 1) c) =
      outsideBoundary S n (toOutside S (n + 1) c) := by
  set c' : singularChain X (n + 1) := Finsupp.mapDomain Subtype.val (toOutside S (n + 1) c)
  have h : c - c' ∈ singularChainsIn X S (n + 1) := by
    rw [← toOutside_eq_zero_iff, map_sub, sub_eq_zero]
    exact (Finsupp.leftInverse_lcomapDomain_mapDomain _ Subtype.val_injective
      (toOutside S (n + 1) c)).symm
  have h' : (singularChainBoundary X (n + 1) (c - c') : singularChain X n) ∈
      singularChainsIn X S n := singularChainBoundary_mem_singularChainsIn (n := n + 1) h
  rw [← toOutside_eq_zero_iff] at h'
  erw [map_sub, map_sub, sub_eq_zero] at h'
  exact h'

end AlgebraicTopology
