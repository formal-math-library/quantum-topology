/-
Normalised chains on oriented simplices as a quotient of the chains on a simplicial set.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.SimplexPairing
import Canon.Lemmas.StatementNotions.OpenModuli.OrientedSimplices

/-!
# Chains on oriented simplices

The chains of an oriented simplicial set are a quotient of the chains of its underlying simplicial
set, compatibly with boundaries.

## Main results

* `StatementNotions.OpenModuli.OrientedSimplicialSet.boundary_boundary`: the boundary of a boundary
  is zero.
-/

open CategoryTheory Simplicial StatementNotions.ChainPairing

universe u

noncomputable section

namespace StatementNotions.OpenModuli.OrientedSimplicialSet

variable {K : Type u} [CommRing K] {d : ℤ} {X : OrientedSimplicialSet.{u}}

variable (K d X) in
/-- The class of a chain of the underlying simplicial set. -/
def ofSimplicial (n : ℕ) :
    (X.simplices.chainComplex (ModuleCat.of K K)).X n →ₗ[K] X.Chains K d :=
  chainLift K fun σ => chain K d σ

theorem ofSimplicial_simplexChain {n : ℕ} (σ : X.simplices _⦋n⦌) :
    ofSimplicial K d X n (simplexChain K σ) = chain K d σ := chainLift_simplexChain K _ σ

theorem boundary_ofSimplicial (n : ℕ)
    (x : (X.simplices.chainComplex (ModuleCat.of K K)).X (n + 1)) :
    boundary K d X (ofSimplicial K d X (n + 1) x) =
      ofSimplicial K d X n (((X.simplices.chainComplex (ModuleCat.of K K)).d (n + 1) n).hom x) := by
  refine LinearMap.congr_fun (f := boundary K d X ∘ₗ ofSimplicial K d X (n + 1))
    (g := ofSimplicial K d X n ∘ₗ _) (chain_ext K fun σ => ?_) x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ofSimplicial_simplexChain, boundary_chain,
    d_simplexChain, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul, ofSimplicial_simplexChain, ← Int.cast_smul_eq_zsmul K]
  push_cast
  rfl

/-- The boundary of a vertex is zero. -/
theorem boundary_ofSimplicial_zero (x : (X.simplices.chainComplex (ModuleCat.of K K)).X 0) :
    boundary K d X (ofSimplicial K d X 0 x) = 0 := by
  refine LinearMap.congr_fun (f := boundary K d X ∘ₗ ofSimplicial K d X 0)
    (g := 0) (chain_ext K fun σ => ?_) x
  rw [LinearMap.comp_apply, ofSimplicial_simplexChain, boundary_chain]
  rfl

theorem boundary_boundary (x : X.Chains K d) : boundary K d X (boundary K d X x) = 0 := by
  refine LinearMap.congr_fun (f := boundary K d X ∘ₗ boundary K d X) (g := 0)
    (chains_ext fun {n} σ => ?_) x
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← ofSimplicial_simplexChain]
  rcases n with _ | _ | n
  · rw [boundary_ofSimplicial_zero, map_zero]
  · rw [boundary_ofSimplicial, boundary_ofSimplicial_zero]
  · rw [boundary_ofSimplicial, boundary_ofSimplicial]
    refine (congrArg _ (congr(ModuleCat.Hom.hom
      $((X.simplices.chainComplex (ModuleCat.of K K)).d_comp_d (n + 1 + 1) (n + 1) n)
      (simplexChain K σ)))).trans (map_zero _)

theorem faceSum_mem {n : ℕ} (σ : X.simplices _⦋n⦌) :
    faceSum n σ ∈ X.ofDegree K d (n + d * X.degree σ - 1) := by
  cases n with
  | zero => exact zero_mem _
  | succ n =>
    refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
    convert chain_mem (K := K) (d := d) (X.simplices.δ i σ) using 2
    rw [show X.degree (X.simplices.δ i σ) = X.degree σ from X.degree_map (SimplexCategory.δ i) σ]
    push_cast
    ring

theorem boundary_mem {m : ℤ} {x : X.Chains K d} (hx : x ∈ X.ofDegree K d m) :
    boundary K d X x ∈ X.ofDegree K d (m - 1) :=
  mem_of_mem_ofDegree _ _ (fun n σ e => by rw [boundary_chain]; exact e ▸ faceSum_mem σ) hx

end StatementNotions.OpenModuli.OrientedSimplicialSet

end
