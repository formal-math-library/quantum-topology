import Canon.Lemmas.Soergel.Rasmussen.LastRow
import Canon.Lemmas.Soergel.Rasmussen.TowerBalanced
import Canon.Lemmas.Soergel.Rasmussen.WideEdgeDivide
import Canon.Lemmas.Soergel.Rasmussen.WideEdgeLift
import Canon.Lemmas.Soergel.Rasmussen.WideEdgeRows
import Canon.Lemmas.Soergel.Rasmussen.WideEdgeSeq

/-!
# Concentration for one wide edge on the last two strands

Let `W` be a balanced complex of graded bimodules over `n` variables and `u` a list of braid
generators on `n` strands such that the homology of the Hochschild homology of the tower of `u`
over `W` is concentrated in the top degree. This file proves that the same holds, over `n + 1`
variables, for the tower of `u` over `B ⊗ W[y]`, where `B` is the wide edge on an old strand and
the new strand: `Soergel.BimoduleComplex.isConcentrated_bsOn_bfun_extend`.

The proof is `Soergel.KoszulConcentrated.of_last` for the last row of the tower. The kernel and
the cokernel of the operator `θ` of the new strand are both the tower over `W[y]`
(`WideEdgeSeq.lean`), whose first `n` rows are concentrated (`WideEdgeRows.lean`); on the
cokernel the operator `π` of the new strand is `N + 1` times the `N`-th power of the new
variable, which has the divided difference at zero as a left inverse (`WideEdgeDivide.lean`);
and the cycles of the cokernel lift to cycles (`WideEdgeLift.lean`).
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

/-- **One wide edge on the last two strands.** If `W` is balanced and the tower of a list `u` of
generators over `W` is concentrated, then so is the tower of `u`, read on one more strand, over
`B ⊗ W[y]`, where `B` is the wide edge on the strand `a` and the new strand, provided that
`N + 1` is invertible. -/
theorem isConcentrated_bsOn_bfun_extend (N : ℕ) (hN : IsUnit ((N + 1 : ℕ) : k))
    (W : BimoduleComplex k n) (hW : W.IsBalanced N) (a : Fin n) (u : List (Fin (n - 1)))
    (h : (bsOn u W).IsConcentrated N) :
    (bsOn (u.map liftGen) (Bfun a.castSucc (Fin.last n) W.extend)).IsConcentrated N := by
  have hab : a.castSucc ≠ Fin.last n := Fin.castSucc_ne_last a
  have hE : W.extend.xl (Fin.last n) = W.extend.xr (Fin.last n) := extend_xl_last_eq_xr_last W
  have hv : ∀ i ∈ u.map liftGen, lo (n + 1) i ≠ Fin.last n ∧ hi (n + 1) i ≠ Fin.last n :=
    fun i hi => lo_ne_last_and_hi_ne_last_of_mem_map_liftGen hi
  have h₁ := koszulConcentrated_bsOn_map_liftGen_extend N W u h
  refine KoszulConcentrated.of_last _ _ _ _ _ _
    (fun i j => LinearMap.ext fun y => theta_comm_apply _ i j y)
    (arcOp_comm _ N) (theta_comp_arcOp_comm _ N) ?_
    (bsOnMap (u.map liftGen) (bfunKer a.castSucc (Fin.last n) W.extend))
    (bsOnMap (u.map liftGen) (bfunMul a.castSucc (Fin.last n) W.extend))
    (bsOnMap_injective _ bfunKer_injective) (range_bsOnMap_bfunKer _ hab hE hv)
    (bsOnMap_surjective _ bfunMul_surjective) (ker_bsOnMap_bfunMul _ hab hE hv)
    (fun i y => bsOnMap_bfunKer_theta _ hab i.castSucc y)
    (fun i y => bsOnMap_bfunKer_arcOp _ hab N i.castSucc y)
    (fun i y => bsOnMap_bfunMul_theta _ hab i.castSucc y)
    (fun i y => bsOnMap_bfunMul_arcOp _ hab N i.castSucc y)
    ((bsOn (u.map liftGen) W.extend).xl (Fin.last n))
    (bsOnMap (u.map liftGen) (Y := W.extend) (Z := W.extend)
      (divDiff (0 : W.carrier →ₗ[k] W.carrier)))
    ((N + 1 : ℕ) : k) hN N (bsOnMap_divDiff_comp_xl_last u W)
    (fun i => bsOnMap_divDiff_comp_theta_castSucc u W i)
    (fun i => bsOnMap_divDiff_comp_arcOp_castSucc u W N i)
    (fun x => bsOnMap_bfunMul_arcOp_self _ hab hE hv N x)
    (exists_koszulDiff_eq_zero_bsOnMap W.extend hE a.castSucc hab _ hv _
      (fun w => bfunMul_freeLeftToBfun hab w)) h₁ h₁
  rw [Finset.sum_congr rfl fun i _ => theta_comp_arcOp _ N i]
  exact (hW.extend.bfun hab).bsOn _

end BimoduleComplex

end Soergel
