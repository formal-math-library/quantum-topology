/-
The bundle of maps between two vector bundles on a curve.
-/
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Lambda.Lines
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The bundle of maps between two vector bundles

## Main results

* `SatakeTheory.CoarseFunctor.Lambda.isLatticeFamily_homLattice`: it is a vector bundle.
-/

open AlgebraicSet CurveField Module

namespace SatakeTheory.CoarseFunctor.Lambda

variable {k K V V' : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] [AddCommGroup V'] [Module k V'] [Module K V']
  [IsScalarTower k K V']

/-- The maps between the lattices of two bases. -/
theorem homLattice_basisLattice {ι ι' : Type*} [Fintype ι] [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] (b : Basis ι K V) (b' : Basis ι' K V') (x : Place k K) :
    homLattice (fun x => basisLattice b x) (fun x => basisLattice b' x) x =
      basisLattice (b.linearMap b') x := by
  ext T
  have h : ∀ i j, (b.linearMap b').repr T (i, j) = b'.repr (T (b j)) i := fun i j => by
    simp [Basis.linearMap, Matrix.stdBasis, LinearMap.toMatrix_apply]
  simp only [mem_homLattice, mem_basisLattice, Prod.forall, h]
  constructor
  · intro hT i j
    exact hT _ (self_mem_basisLattice b x j) i
  · intro hT v hv i
    rw [← b.sum_repr v, map_sum, map_sum, Finsupp.finsetSum_apply]
    refine sum_mem fun j _ => ?_
    rw [map_smul, map_smul, Finsupp.smul_apply]
    exact mul_mem (hv j) (hT i j)

/-- **The bundle of maps between two vector bundles is a vector bundle.** -/
theorem isLatticeFamily_homLattice {L : Place k K → Submodule k V} {L' : Place k K → Submodule k V'}
    (hL : IsLatticeFamily L) (hL' : IsLatticeFamily L') : IsLatticeFamily (homLattice L L') := by
  classical
  obtain ⟨b₀, hb₀⟩ := hL.exists_generic
  obtain ⟨b₀', hb₀'⟩ := hL'.exists_generic
  have e : Fin (finrank K V') × Fin (finrank K V) ≃ Fin (finrank K (V →ₗ[K] V')) :=
    Fintype.equivFinOfCardEq (finrank_eq_card_basis (b₀.linearMap b₀')).symm
  have key : ∀ (b : Basis (Fin (finrank K V)) K V) (b' : Basis (Fin (finrank K V')) K V')
      (x : Place k K), L x = basisLattice b x → L' x = basisLattice b' x →
        homLattice L L' x = basisLattice ((b.linearMap b').reindex e) x := fun b b' x h h' => by
    ext T
    rw [mem_homLattice, h, h', ← mem_homLattice (L := fun x => basisLattice b x)
      (L' := fun x => basisLattice b' x), homLattice_basisLattice]
    simp only [mem_basisLattice, Basis.repr_reindex_apply]
    exact e.symm.forall_congr_right.symm
  refine ⟨fun x => ?_, (b₀.linearMap b₀').reindex e, (hb₀.union hb₀').subset fun x hx => ?_⟩
  · obtain ⟨b, hb⟩ := hL.exists_basis x
    obtain ⟨b', hb'⟩ := hL'.exists_basis x
    exact ⟨_, key b b' x hb hb'⟩
  · by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hn
    exact hx (key b₀ b₀' x hn.1 hn.2)

end SatakeTheory.CoarseFunctor.Lambda
