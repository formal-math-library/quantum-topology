/-
The pivotal element of the restricted quantum group of type A is the pivot of `O_q(SL_n)`.
-/
import Canon.Lemmas.Tilting.PivotalElement
import Canon.Lemmas.VerlindeSL.TiltingModules.Pairing
import Canon.VerlindeSL.Category

/-!
# The pivotal element in the pairing with `O_q(SL_n)`

The element `K_{2ρ}` of the restricted quantum group of type `A_m` acts on the basis vector `e_a` of
the vector representation by `q ^ (m - 2 a)`.  So evaluation at `K_{2ρ}` is the pivot character of
`O_q(SL_(m+1))`.

## Main results

* `QuantumGroup.TypeAVector.rootExp_twoRho`
* `VerlindeSL.toFunctional_K_twoRho`
-/

namespace QuantumGroup.TypeAVector

variable {m : ℕ}

/-- The exponents of `K_μ` on the vector representation add up to `0`. -/
theorem sum_rootExp (μ : Fin m →₀ ℤ) : ∑ a, rootExp m a μ = 0 := by
  have h : ∑ a, rootExp m a = 0 := by
    refine Finsupp.addHom_ext fun i x => ?_
    have hx : Finsupp.single i x = x • Finsupp.single i 1 := by simp
    rw [hx, map_zsmul, AddMonoidHom.finsetSum_apply]
    simp only [rootExp_single]
    rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single fun _ : Fin (m + 1) => (1 : ℤ)]
    simp
  rw [← AddMonoidHom.finsetSum_apply, h, AddMonoidHom.zero_apply]

/-- The exponent of `K_{2ρ}` on the basis vector `e_a` of the vector representation. -/
theorem rootExp_twoRho (a : Fin (m + 1)) :
    rootExp m a (CartanDatum.typeA m).twoRho = m - 2 * a := by
  have h1 : ∀ a : Fin (m + 1), rootExp m a (CartanDatum.typeA m).twoRho =
      rootExp m 0 (CartanDatum.typeA m).twoRho - 2 * a := fun a => by
    induction a using Fin.induction with
    | zero => simp
    | succ i ih =>
      have h := (isWeightExp_rootExp m).1 i (CartanDatum.typeA m).twoRho
      rw [one_mul, RestrictedUq.pairing_twoRho _ (CartanDatum.isFiniteType_typeA m),
        show (CartanDatum.typeA m).d i = 1 from rfl, ih, Fin.val_castSucc] at h
      rw [Fin.val_succ]
      push_cast at h ⊢
      linarith
  have h2 := sum_rootExp (CartanDatum.typeA m).twoRho
  have h3 : (∑ i ∈ Finset.range (m + 1), (i : ℤ)) * 2 = (m + 1) * m := by
    have h := Finset.sum_range_id_mul_two (m + 1)
    rw [Nat.add_sub_cancel] at h
    rw [← Nat.cast_sum]
    exact_mod_cast h
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun i => (i : ℤ)) (m + 1), mul_comm 2, h3, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, ← mul_sub, mul_eq_zero] at h2
  rw [h1]
  omega

end QuantumGroup.TypeAVector

namespace VerlindeSL

open QuantumGroup

variable {m : ℕ} (q : ℂˣ)

/-- Evaluation at `K_{2ρ}` is the pivot character of `O_q(SL_(m+1))`. -/
theorem toFunctional_K_twoRho (x : (OqSL ℂ q (m + 1)).1) :
    TypeAVector.toFunctional q x (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA m)) ℂ q
      (CartanDatum.typeA m).twoRho) = pivot q (m + 1) x := by
  set K := RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA m)) ℂ q
    (CartanDatum.typeA m).twoRho with hK
  have hg : IsGroupLikeElem ℂ K := RestrictedUq.isGroupLikeElem_K _ ℂ q _
  let f : (OqSL ℂ q (m + 1)).1 →ₐ[ℂ] ℂ := AlgHom.ofLinearMap
    (LinearMap.applyₗ K ∘ₗ (WithConv.linearEquiv ℂ _).toLinearMap ∘ₗ
      (TypeAVector.toFunctional q).toLinearMap) (by simp [hg.counit_eq_one])
    fun a b => by simp [LinearMap.convMul_apply, hg.comul_eq_tmul_self]
  have hf : f = pivot q (m + 1) := by
    refine OqSL.hom_ext fun i j => ?_
    have h : f (OqSL.x i j) = TypeAVector.restrictedRep m ℂ q K i j :=
      congrArg (fun g => g K) (TypeAVector.toFunctional_x q i j)
    have hi : (i : ℕ) ≤ m := Nat.lt_succ_iff.1 i.2
    rw [h, hK, TypeAVector.restrictedRep_K, TypeAVector.rootTorus, Matrix.diagonal_apply,
      TypeAVector.rootExp_twoRho, pivot_x, pivotWeight, Nat.add_sub_cancel,
      Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ q.ne_zero,
      Nat.cast_sub hi]
    refine if_congr Iff.rfl (congrArg _ ?_) rfl
    ring
  exact DFunLike.congr_fun hf x

end VerlindeSL
