/-
The twist of the category of SU(2) at level one.
-/
import Canon.Lemmas.Tilting.LowRank.Rank
import Canon.Lemmas.Tilting.LowRank.Twist
import Canon.Lemmas.Verlinde.RankOneCharacter

/-!
# The twist of `SU(2)` at level one

At level one the category of the quantum group of type `A₁` has a simple object of highest weight
`1`, the semion, whose twist is `exp(πi/2)`.

## Main result

* `Published3.exists_twist_ne_id`: the twist of the R-matrix is not the identity.
-/

open CategoryTheory QuantumGroup QuantumGroup.CartanDatum Tilting

namespace Published3

/-- The twist of the category of `SU(2)` at level one is not trivial. -/
theorem exists_twist_ne_id
    [BraidedCategory
      (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 1 ^ (typeA 1).index))]
    {θ : 𝟭 (quantumGroupCategory (typeA 1) ((typeA 1).levelRMatrixRoot 1 ^ (typeA 1).index)) ≅ 𝟭 _}
    (h : quantumGroupCategory.IsRMatrixRibbon (typeA 1) ((typeA 1).levelRMatrixRoot 1) θ) :
    ∃ X, θ.hom.app X ≠ 𝟙 X := by
  have hC := isSimple_typeA (n := 1) le_rfl
  have ho := hC.orderOf_levelRMatrixRoot_zpow_index_sq 1
  rw [typeA_lacingNumber le_rfl, typeA_dualCoxeterNumber, one_mul] at ho
  have hx : (fun _ => 1 : Fin 1 → ℤ) ∈
      (typeA 1).alcove (orderOf (((typeA 1).levelRMatrixRoot 1 ^ (typeA 1).index) ^ 2)) := by
    rw [ho, mem_alcove_typeA le_rfl]
    simp
  obtain ⟨-, hS, -, -⟩ := quantumGroupCategory.isFusion (typeA 1) _ hC
    (fun hn => absurd (by rw [typeA_lacingNumber le_rfl]; exact one_dvd _) hn)
    (fun _ => by rw [ho, typeA_lacingNumber le_rfl, Nat.div_one, typeA_dualCoxeterNumber]; omega)
  obtain ⟨⟨T, hT⟩, hs⟩ := hS _ hx
  have := hs T hT
  refine ⟨(quantumGroupCategory.functor (typeA 1) _).obj T, fun h1 => ?_⟩
  rw [quantumGroupCategory.twist_app_functor_obj (typeA 1) _ hC h hx hT,
    Verlinde.TypeA1.scaledWeightForm_eq, Verlinde.TypeA1.scaledWeightForm_eq] at h1
  have h2 : ((typeA 1).levelRMatrixRoot 1 : ℂ) ^ 3 = 1 :=
    smul_left_injective ℂ (id_nonzero _) (h1.trans (one_smul ℂ _).symm)
  have h3 : ((typeA 1).levelRMatrixRoot 1 : ℂ) ^ 6 = -1 := by
    rw [levelRMatrixRoot, Units.val_mk0, ← Complex.exp_nat_mul, typeA_lacingNumber le_rfl,
      typeA_dualCoxeterNumber, Verlinde.TypeA1.index_eq, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    ring
  rw [show 6 = 3 * 2 from rfl, pow_mul, h2] at h3
  norm_num at h3

end Published3
