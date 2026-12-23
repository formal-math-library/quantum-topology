import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.ToricCode.Operators
import Canon.TensorCat.FusionRank
import Canon.TensorCat.QuantumDimension
import Canon.TensorCat.ToricCode
import Canon.TensorCat.ToricCode.Rigid
import Canon.TensorCat.TotalQuantumDimension

/-!
# The toric code category and the code space

The toric code category has four classes of simple objects, each of quantum dimension `1`, so its
total quantum dimension is `2`; the ground space of the toric code Hamiltonian is the code space.

## Main results

* `ToricCode.groundSpace_hamiltonian_one_eq_codeSpace`: the ground space is the code space.
* `ToricCode.quantumDimension_simpleClass`, `ToricCode.totalQuantumDimension_eq_two`: the quantum
  dimensions of the toric code category.
-/

namespace ToricCode

open CategoryTheory MonoidalCategory TensorCat groupCohomology.mulAbelianCocycles₃

/-- The ground space of the toric code Hamiltonian with unit couplings is the code space. -/
theorem groundSpace_hamiltonian_one_eq_codeSpace (L : ℕ) [NeZero L] :
    Quantum.groundSpace (hamiltonian L 1 1) = codeSpace L :=
  SetLike.coe_injective (coe_groundSpace_hamiltonian L 1 1 one_pos one_pos)

/-- The toric code category has four classes of simple objects. -/
theorem rank_category_eq_four : TensorCat.rank TensorCat.ToricCode.1 = 4 := by
  have h := VecG.rank_eq ℂ (toCocycle TensorCat.ToricCode.cocycle)
  rw [Nat.card_eq_fintype_card] at h
  exact h.trans (by decide)

/-- Every simple class of the toric code category has quantum dimension `1`. -/
theorem quantumDimension_simpleClass (c : SimpleClass TensorCat.ToricCode.1) :
    TensorCat.quantumDimension ℂ TensorCat.ToricCode.twist c.out = 1 := by
  obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv ℂ (toCocycle TensorCat.ToricCode.cocycle)).surjective c
  exact (if_pos (VecG.isRibbon_twist TensorCat.ToricCode.cocycle)).trans
    (VecG.ribbonScalarDim_twist_out TensorCat.ToricCode.cocycle g)

/-- The total quantum dimension of the toric code category is `2`. -/
theorem totalQuantumDimension_eq_two :
    TensorCat.totalQuantumDimension TensorCat.ToricCode.twist = 2 := by
  rw [TensorCat.totalQuantumDimension, show premodularDim ℂ TensorCat.ToricCode.twist = 4 from
    (VecG.premodularDim_twist TensorCat.ToricCode.cocycle).trans (by
      rw [Nat.card_eq_fintype_card]; norm_num [Fintype.card_prod, ZMod.card])]
  rw [show ((4 : ℂ)).re = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq zero_le_two]

end ToricCode
