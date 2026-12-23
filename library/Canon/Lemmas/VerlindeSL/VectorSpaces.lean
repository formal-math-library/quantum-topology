/-
The Verlinde categories of level 0 are the category of vector spaces.
-/
import Canon.Lemmas.TensorCat.UnitSums
import Canon.Lemmas.TensorCat.VecFusion
import Canon.Lemmas.VerlindeSL.RetractPower

/-!
# The Verlinde categories of level `0`

Level `0` is the case where `q ^ 2` has order `n ≥ 2`.

* `VerlindeSL.sum_pivotWeight_eq_zero_iff_orderOf`: this is the case where the quantum dimension
  `∑ i, q ^ (n - 1 - 2 i)` of the vector comodule vanishes.
* `VerlindeSL.Ver.exists_bicone_unit`: every object of the Verlinde category of `SL_n` is a direct
  sum of finitely many copies of the unit object.
* `VerlindeSL.Ver.isTensorEquivalent_fgModuleCat`: the Verlinde category is tensor equivalent to the
  category of finite-dimensional vector spaces, by the functor of morphisms out of the unit object
  (`TensorCat.isTensorEquivalent_fgModuleCat_of_unit`); so it is a fusion category
  (`VerlindeSL.Ver.isFusion_of_orderOf_eq`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup TensorCat

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- When the order of `q ^ 2` is infinite or at least `n ≥ 2`, the quantum dimension of the vector
comodule vanishes exactly at level `0`. -/
theorem sum_pivotWeight_eq_zero_iff_orderOf (hn : 2 ≤ n)
    (hq : orderOf (q ^ 2) = 0 ∨ n ≤ orderOf (q ^ 2)) :
    ∑ i, pivotWeight q n i = 0 ↔ orderOf (q ^ 2) = n := by
  have hpow (m : ℕ) : ((q : ℂ) ^ 2) ^ m = 1 ↔ (q ^ 2) ^ m = 1 := by
    rw [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_one]
  rw [sum_pivotWeight_eq_zero_iff q (by omega), hpow, ← orderOf_dvd_iff_pow_eq_one, ne_eq,
    ← pow_one ((q : ℂ) ^ 2), hpow, pow_one, ← orderOf_eq_one_iff]
  refine ⟨fun ⟨_, h⟩ => hq.elim (fun h0 => ?_) (Nat.le_of_dvd (by omega) h).antisymm, fun h => ?_⟩
  · rw [h0, zero_dvd_iff] at h
    omega
  · exact ⟨by omega, h.dvd⟩

/-- At level `0` every object of the Verlinde category is a direct sum of finitely many copies of
the unit object. -/
theorem Ver.exists_bicone_unit (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = n) (X : (Ver q n).1) :
    ∃ (m : ℕ) (b : Bicone fun _ : Fin m => 𝟙_ (Ver q n).1), b.pt = X ∧ Nonempty b.IsBilimit := by
  have hq : orderOf (q ^ 2) = 0 ∨ n ≤ orderOf (q ^ 2) := .inr hl.ge
  let S : Unit → (Ver q n).1 := fun _ => 𝟙_ (Ver q n).1
  have h1 : 𝟙 (𝟙_ (Ver q n).1) ∈ sumFactorsThrough S (𝟙_ (Ver q n).1) (𝟙_ (Ver q n).1) :=
    id_mem_sumFactorsThrough (S := S) ()
  have hS : ∀ a b, 𝟙 (S a ⊗ S b) ∈ sumFactorsThrough S (S a ⊗ S b) (S a ⊗ S b) := fun _ _ =>
    id_mem_sumFactorsThrough_of_iso (λ_ (𝟙_ (Ver q n).1)) h1
  have hV := id_mem_sumFactorsThrough_of_isZero (S := S) (Ver.isZero_vector_iff.2
    ((sum_pivotWeight_eq_zero_iff_orderOf hn hq).2 hl))
  exact exists_bicone_of_id_mem_sumFactorsThrough (k := ℂ) Ver.exists_eq_smul_id_unit
    Ver.id_unit_ne_zero (id_mem_sumFactorsThrough_quotient (by omega) hq h1 hS hV X)

/-- At level `0` the Verlinde category is tensor equivalent to the category of finite-dimensional
vector spaces. -/
theorem Ver.isTensorEquivalent_fgModuleCat (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = n) :
    IsTensorEquivalent ℂ (Ver q n).1 (FGModuleCat.{0} ℂ) := by
  have : HasFiniteBiproducts (Ver q n).1 := Ver.hasFiniteBiproducts
  refine isTensorEquivalent_fgModuleCat_of_unit Ver.bijective_algebraMap_end_unit
    fun X => ?_
  obtain ⟨m, b, rfl, ⟨hb⟩⟩ := Ver.exists_bicone_unit hn hl X
  exact ⟨m, b.ι, b.π, IsBilimit.total hb⟩

/-- At level `0` the Verlinde category is a fusion category. -/
theorem Ver.isFusion_of_orderOf_eq (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = n) :
    IsFusion ℂ (Ver q n).1 :=
  have := fgModuleCat_isFusion (k := ℂ)
  (Ver.isTensorEquivalent_fgModuleCat hn hl).symm.isFusion

end VerlindeSL
