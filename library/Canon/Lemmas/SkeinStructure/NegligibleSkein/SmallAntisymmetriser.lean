/-
The quantum antisymmetriser on at most one strand.
-/
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.Homfly.SUNSkein.ColumnImage

/-!
# The antisymmetriser on at most one strand

* `SkeinStructure.NegligibleSkein.antisymmetriser_of_le_one`: it is the identity.
-/

open CategoryTheory MonoidalCategory QuantumGroup

universe w v u

noncomputable section

namespace SkeinStructure.NegligibleSkein

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- On no strand and on one strand the antisymmetriser is the identity. -/
theorem antisymmetriser_of_le_one (x s : kˣ) (X : C) {n : ℕ} (hn : n ≤ 1) :
    Homfly.antisymmetriser x s X n = 𝟙 (BraidRep.tensorPow X n) := by
  have hsub : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin n))) = {1} :=
    Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun p _ => Subsingleton.elim _ _⟩
  rw [Homfly.antisymmetriser, hu, Finset.sum_singleton, Garside.Perm.invCount_one, pow_zero,
    Homfly.SymColour.positivePermBraid_one', Nat.choose_eq_zero_of_lt (by omega), pow_zero, mul_one,
    Homfly.braidSumEnd, MonoidAlgebra.lift_single, map_one, one_smul]
  have hq : qFactorial s n = 1 := by
    interval_cases n <;>
      simp [qFactorial, qInt]
  rw [hq, inv_one, one_smul]
  rfl

end SkeinStructure.NegligibleSkein

end
