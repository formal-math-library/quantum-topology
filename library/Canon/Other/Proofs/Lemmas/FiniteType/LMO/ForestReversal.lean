import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Forest

/-!
# The forests read backwards

Reading the points in the opposite order multiplies `T^n_m` by `(-1)^m`, the sign with which
reversing a solid circle acts on a diagram with `m` points on it (Le, Murakami and Ohtsuki,
Lemma 2.3 and Proposition 3.3).
-/

namespace Canon.FiniteType.LMO

open LeggedGraph

variable {R : Type} [CommRing R] [Algebra ℚ R]

/-- A tree read backwards. -/
theorem rev_treeOn : ∀ b, mapLegsCls R Fin.revPerm (treeOn R b) = (-1 : R) ^ b • treeOn R b
  | 0 => by rw [treeOn, map_zero, smul_zero]
  | 1 => by rw [treeOn, map_zero, smul_zero]
  | k + 2 => by
    rw [treeOn, rev_combTree, pow_add (-1 : R) k 2, neg_one_sq, mul_one]

/-- The forest read backwards. -/
theorem rev_forest : ∀ n m : ℕ,
    mapLegsCls R Fin.revPerm (forest R n m) = (-1 : R) ^ m • forest R n m
  | 0, 0 => by
    rw [pow_zero, one_smul, Subsingleton.elim (Fin.revPerm : Equiv.Perm (Fin 0)) (Equiv.refl _)]
    exact mapLegsCls_refl _
  | 0, m + 1 => by rw [forest, map_zero, smul_zero]
  | n + 1, m => by
    rw [forest_succ, map_smul, map_sum, smul_comm ((-1 : R) ^ m),
      Finset.smul_sum (r := (-1 : R) ^ m)]
    congr 1
    refine Fintype.sum_equiv Fin.revPerm.finsetCongr _ _ fun S => ?_
    set E : Fin S.card ⊕ Fin Sᶜ.card ≃ Fin m :=
      ((Equiv.sumCongr Fin.revPerm Fin.revPerm).trans (finSumEquivOfFinset rfl rfl)).trans
        Fin.revPerm
    have hterm : forestTerm R n (Fin.revPerm.finsetCongr S) =
        mapLegsCls R E (unionCls R (treeOn R S.card) (forest R n Sᶜ.card)) := by
      refine forestTerm_eq n _ E (fun i j h => ?_) (fun i j h => ?_) fun x => ?_
      · simpa [E] using (Finset.orderEmbOfFin S rfl).strictMono (Fin.rev_lt_rev.2 h)
      · simpa [E] using (Finset.orderEmbOfFin Sᶜ rfl).strictMono (Fin.rev_lt_rev.2 h)
      · rw [Equiv.finsetCongr_apply, show E x = Fin.revPerm
            (finSumEquivOfFinset rfl rfl (Equiv.sumCongr Fin.revPerm Fin.revPerm x)) from rfl,
          Finset.mem_map_equiv, Equiv.symm_apply_apply, finSumEquivOfFinset_mem]
        rcases x with i | i <;> simp
    have hsign : (-1 : R) ^ m = (-1) ^ S.card * (-1) ^ Sᶜ.card := by
      rw [← pow_add, Finset.card_add_card_compl, Fintype.card_fin]
    rw [hterm, forestTerm, blockTerm, mapLegsCls_trans,
      show (finSumEquivOfFinset rfl rfl).trans Fin.revPerm =
        (Equiv.sumCongr Fin.revPerm Fin.revPerm).trans E from Equiv.ext fun x => by
          rcases x with i | i <;> simp [E],
      ← mapLegsCls_trans]
    have hu : mapLegsCls R (Equiv.sumCongr Fin.revPerm Fin.revPerm)
        (unionCls R (treeOn R S.card) (forest R n Sᶜ.card)) =
        ((-1 : R) ^ m) • unionCls R (treeOn R S.card) (forest R n Sᶜ.card) := by
      rw [← unionCls_mapLegsCls, rev_treeOn,
        rev_forest n, LinearMap.map_smul₂, map_smul, smul_smul, hsign]
    rw [hu, map_smul]

end Canon.FiniteType.LMO
