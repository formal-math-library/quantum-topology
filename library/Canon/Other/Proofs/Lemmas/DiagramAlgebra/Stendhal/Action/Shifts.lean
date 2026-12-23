import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Commutes

/-!
# A potential for the shifts of the action on `T^lam`

Regrading the contents by a potential turns shifts that change by `d i * loopIndex + c i` along a
strand of colour `i` into constant ones. Such a potential is a linear function minus half the
form, an integer as the form is even.

## Main statements

* `Canon.Stendhal.Components.exists_shiftPotential`: the potential exists.
-/

noncomputable section

namespace Canon

universe u

open Finsupp (single)

variable {I : Type u} (D : CartanDatum I)

/-- The form on the root lattice is even. -/
lemma CartanDatum.two_dvd_form_self (x : I →₀ ℤ) : 2 ∣ D.form x x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, LinearMap.add_apply]
    rw [D.form_comm y x]
    omega
  | single i m =>
    rw [D.form_single, D.dot_self]
    exact ⟨m * (m * D.d i), by ring⟩

namespace Stendhal.Components

variable {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

/-- For any `c` there is a function of the content whose step along a colour `i` is `d i` times
the loop index plus `c i`. -/
theorem exists_shiftPotential (c : I → ℤ) :
    ∃ f : (I →₀ ℕ) → ℤ, ∀ ν i,
      f (ν + single i 1) - f ν = D.d i * loopIndex D lam ν i + c i := by
  let z : (I →₀ ℕ) → (I →₀ ℤ) := fun ν => ν.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero
  let s : I → ℤ := fun i => D.d i * ∑ m, (lam m i : ℤ) + c i + D.d i
  refine ⟨fun ν => (ν.sum fun i n => (n : ℤ) * s i) - D.form (z ν) (z ν) / 2, fun ν i => ?_⟩
  have hform : D.form (z ν) (single i 1) = ν.sum fun b n => (n : ℤ) * (D.d i * D.a i b) := by
    induction ν using Finsupp.induction_linear with
    | zero => simp [z]
    | add x y hx hy =>
      have hadd : z (x + y) = z x + z y := by ext j; simp [z]
      rw [hadd, map_add, LinearMap.add_apply, hx, hy,
        Finsupp.sum_add_index' (h := fun b (n : ℕ) => (n : ℤ) * (D.d i * D.a i b)) (by simp)
          (fun b m n => by push_cast; ring)]
    | single b n =>
      have hs : z (single b n) = single b (n : ℤ) := by ext j; simp [z]
      rw [hs, D.form_single, Finsupp.sum_single_index (by simp), CartanDatum.dot, D.symmetrizable]
      ring
  have hz : z (ν + single i 1) = z ν + single i 1 := by
    ext j
    rcases eq_or_ne i j with rfl | h <;> simp [z, *]
  have hsum : (ν.sum fun b n => (n : ℤ) * (D.d i * D.a i b)) =
      D.d i * ν.sum fun b n => (n : ℤ) * D.a i b := by
    rw [Finsupp.mul_sum]
    exact Finsupp.sum_congr fun b _ => by ring
  obtain ⟨h, hh⟩ := D.two_dvd_form_self (z ν)
  dsimp only
  rw [Finsupp.sum_add_index' (h := fun j (n : ℕ) => (n : ℤ) * s j) (by simp)
      (fun b m n => by push_cast; ring), Finsupp.sum_single_index (by simp), hz]
  simp only [map_add, LinearMap.add_apply]
  rw [D.form_comm (single i 1) (z ν), D.form_single,
    D.dot_self, hform, hsum, hh, loopIndex, Int.mul_ediv_cancel_left h (by norm_num)]
  set S := D.d i * ν.sum fun b n => (n : ℤ) * D.a i b with hS
  rw [show 2 * h + S + (S + 1 * (1 * (2 * (D.d i : ℤ)))) = 2 * (h + S + D.d i) by ring,
    Int.mul_ediv_cancel_left _ (by norm_num)]
  simp only [s, mul_sub, ← hS]
  push_cast
  ring

end Stendhal.Components

end Canon

end
