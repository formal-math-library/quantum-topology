/-
Permutations of all parallels from those that keep the directions and one exchange.
-/
import Canon.Lasagna.Cable
import Mathlib.Algebra.Group.Submonoid.Finite
import Mathlib.GroupTheory.Perm.Sign

/-!
# Generators of the permutations of parallels

The permutations of all parallels of a cable, component by component, are products of those that
keep the directions and of the exchange of the last two parallels of opposite directions of one
component.

## Main results

* `StatementNotions.permutation_induction`.
-/

open Lasagna

namespace StatementNotions

variable {m : ℕ}

/-- **Generators.**  What holds for the permutations that keep the directions, for the exchange of
the last two parallels of opposite directions, and for products, holds for all permutations. -/
theorem permutation_induction
    {P : ∀ c : (Fin m → ℕ) × (Fin m → ℕ), (∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) → Prop}
    (keep : ∀ c (τ : CablePerm c), P c fun i => Equiv.sumCongr (τ i).1 (τ i).2)
    (exchange : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ)) (i : Fin m),
      P (addPair k i) (Pi.mulSingle i (Equiv.swap (.inl ⟨k.1 i, by simp [addPair]⟩)
        (.inr ⟨k.2 i, by simp [addPair]⟩))))
    (mul : ∀ c σ τ, P c σ → P c τ → P c (σ * τ)) (c : (Fin m → ℕ) × (Fin m → ℕ))
    (σ : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) : P c σ := by
  classical
  have single : ∀ (i : Fin m) (α : Equiv.Perm (Fin (c.1 i))) (β : Equiv.Perm (Fin (c.2 i))),
      P c (Pi.mulSingle i (Equiv.sumCongr α β)) := fun i α β => by
    have h := keep c (Pi.mulSingle i (α, β))
    have e : (fun j => Equiv.sumCongr
        ((Pi.mulSingle i (α, β) : CablePerm c) j).1 ((Pi.mulSingle i (α, β) : CablePerm c) j).2) =
        Pi.mulSingle (M := fun j => Equiv.Perm (Fin (c.1 j) ⊕ Fin (c.2 j))) i
          (Equiv.sumCongr α β) := funext fun j => by
      rcases eq_or_ne j i with rfl | h
      · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
        exact Equiv.Perm.sumCongr_one
    rwa [e] at h
  let H : Submonoid (∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) :=
    { carrier := {σ | P c σ}
      mul_mem' := fun ha hb => mul c _ _ ha hb
      one_mem' := by
        have h := keep c 1
        have e : (fun i => Equiv.sumCongr ((1 : CablePerm c) i).1 ((1 : CablePerm c) i).2) =
          (1 : ∀ i, Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))) :=
            funext fun i => Equiv.Perm.sumCongr_one
        rwa [e] at h }
  have mixed : ∀ (i : Fin m) (x : Fin (c.1 i)) (y : Fin (c.2 i)),
      P c (Pi.mulSingle i (Equiv.swap (.inl x) (.inr y))) := fun i x y => by
    obtain ⟨k, rfl⟩ : ∃ k, c = addPair k i := ⟨(fun j => c.1 j - (Pi.single i 1 : Fin m → ℕ) j,
      fun j => c.2 j - (Pi.single i 1 : Fin m → ℕ) j), by
        refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
          rcases eq_or_ne j i with rfl | h <;> simp [addPair, *] <;> have := x.2 <;> have := y.2 <;>
          omega⟩
    let p : Fin ((addPair k i).1 i) := ⟨k.1 i, by simp [addPair]⟩
    let q : Fin ((addPair k i).2 i) := ⟨k.2 i, by simp [addPair]⟩
    have h := mul _ _ _ (single i (Equiv.swap x p) (Equiv.swap y q))
      (mul _ _ _ (exchange k i) (single i (Equiv.swap x p) (Equiv.swap y q)))
    rw [← Pi.mulSingle_mul, ← Pi.mulSingle_mul] at h
    have e : Equiv.sumCongr (Equiv.swap x p) (Equiv.swap y q) *
        (Equiv.swap (Sum.inl p) (Sum.inr q) * Equiv.sumCongr (Equiv.swap x p) (Equiv.swap y q)) =
        Equiv.swap (Sum.inl x) (Sum.inr y) := by
      rw [← mul_assoc, Equiv.mul_swap_eq_swap_mul, mul_assoc]
      have h1 : Equiv.sumCongr (Equiv.swap x p) (Equiv.swap y q) *
          Equiv.sumCongr (Equiv.swap x p) (Equiv.swap y q) = 1 := by
        ext z
        rcases z with z | z <;> simp
      rw [h1, mul_one]
      simp
    rwa [e] at h
  have swap : ∀ (i : Fin m) (π : Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i))), Pi.mulSingle i π ∈ H :=
    fun i π => by
      have hle : (⊤ : Submonoid (Equiv.Perm (Fin (c.1 i) ⊕ Fin (c.2 i)))) ≤
          H.comap (MonoidHom.mulSingle (fun j => Equiv.Perm (Fin (c.1 j) ⊕ Fin (c.2 j))) i) := by
        rw [← Equiv.Perm.mclosure_isSwap, Submonoid.closure_le]
        rintro _ ⟨a, b, -, rfl⟩
        rcases a with x | x <;> rcases b with y | y
        · have h := single i (Equiv.swap x y) 1
          have e : Equiv.sumCongr (Equiv.swap x y) (1 : Equiv.Perm (Fin (c.2 i))) =
              Equiv.swap (Sum.inl x) (Sum.inl y) := Equiv.Perm.sumCongr_swap_refl _ _
          rwa [e] at h
        · exact mixed i x y
        · have h := mixed i y x
          rwa [Equiv.swap_comm] at h
        · have h := single i 1 (Equiv.swap x y)
          have e : Equiv.sumCongr (1 : Equiv.Perm (Fin (c.1 i))) (Equiv.swap x y) =
              Equiv.swap (Sum.inr x) (Sum.inr y) := Equiv.Perm.sumCongr_refl_swap _ _
          rwa [e] at h
      exact hle (Submonoid.mem_top π)
  exact Submonoid.pi_mem_of_mulSingle_mem (H := H) σ fun i => swap i (σ i)

end StatementNotions
