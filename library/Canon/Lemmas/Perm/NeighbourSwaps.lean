/-
Properties of lists that every exchange of neighbours reverses.
-/
import Mathlib.GroupTheory.Perm.Fin

/-!
# Properties of lists that every exchange of neighbours reverses

* `Equiv.Perm.comp_iff_of_swap`: such a property is kept by the even permutations and reversed by
  the odd ones.
-/

namespace Equiv.Perm

/-- A property of lists that every exchange of neighbours reverses is kept by the even permutations
and reversed by the odd ones. -/
theorem comp_iff_of_swap {α : Type*} {n : ℕ} {R : (Fin (n + 1) → α) → Prop} {v : Fin (n + 1) → α}
    (h : ∀ (σ : Perm (Fin (n + 1))) (i : Fin n),
      R (v ∘ σ ∘ swap i.castSucc i.succ) ↔ ¬ R (v ∘ σ)) (π : Perm (Fin (n + 1))) :
    R (v ∘ π) ↔ (R v ↔ sign π = 1) := by
  have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin n => swap i.castSucc i.succ) := by
    rw [mclosure_swap_castSucc_succ]
    trivial
  induction hπ using Submonoid.closure_induction_right with
  | one => simp
  | mul_right σ hσ τ hτ ih =>
    obtain ⟨i, rfl⟩ := hτ
    have hs : sign (swap i.castSucc i.succ) = -1 := sign_swap (Fin.castSucc_lt_succ (i := i)).ne
    refine (h σ i).trans ((not_congr ih).trans ?_)
    rw [map_mul, hs]
    rcases Int.units_eq_one_or (sign σ) with h1 | h1 <;> simp [h1]

end Equiv.Perm
