/-
The last Artin relator of a braid word.
-/
import Canon.Lemmas.Burau.MultiFox

/-!
# The last Artin relator

The Artin automorphism of a braid word fixes the product of all the generators, so the last Artin
relator follows from the others (`StandardForms.Torres.artinRelator_last_mem`).
-/

namespace StandardForms.Torres

variable {n : ℕ}

/-- **The last Artin relator follows from the others.** -/
theorem artinRelator_last_mem (w : List (Fin (n + 1 - 1) × Bool)) :
    Braid.artinRelator w (Fin.last n) ∈
      Subgroup.normalClosure (Set.range fun k : Fin n => Braid.artinRelator w k.castSucc) := by
  set H := Subgroup.normalClosure (Set.range fun k : Fin n => Braid.artinRelator w k.castSucc)
  set φ := QuotientGroup.mk' H
  have hk : ∀ k : Fin n,
      φ (Braid.artinWordEquiv w (FreeGroup.of k.castSucc)) = φ (FreeGroup.of k.castSucc) :=
    fun k => by
      have h : φ (Braid.artinRelator w k.castSucc) = 1 :=
        (QuotientGroup.eq_one_iff _).2 (Subgroup.subset_normalClosure ⟨k, rfl⟩)
      rw [Braid.artinRelator, map_mul, map_inv, inv_mul_eq_one] at h
      exact h.symm
  have hinit : ∀ j ≤ n, φ (Braid.artinWordEquiv w (Braid.initialProd (n + 1) j)) =
      φ (Braid.initialProd (n + 1) j) := by
    intro j hj
    induction j with
    | zero => simp [Braid.initialProd_zero]
    | succ j ih =>
      rw [Braid.initialProd_succ_of_lt (Nat.lt_succ_of_lt hj), map_mul, map_mul, map_mul,
        ih (Nat.le_of_lt hj), show (⟨j, Nat.lt_succ_of_lt hj⟩ : Fin (n + 1)) =
          Fin.castSucc ⟨j, hj⟩ from rfl, hk]
  have h := Braid.artinWordEquiv_initialProd w
  rw [Braid.initialProd_succ_of_lt (Nat.lt_succ_self n), map_mul] at h
  have h' := congrArg φ h
  rw [map_mul, map_mul, hinit n le_rfl] at h'
  refine (QuotientGroup.eq_one_iff _).1 ?_
  change φ (Braid.artinRelator w (Fin.last n)) = 1
  rw [Braid.artinRelator, map_mul, map_inv, inv_mul_eq_one]
  exact (mul_left_cancel h').symm

end StandardForms.Torres
