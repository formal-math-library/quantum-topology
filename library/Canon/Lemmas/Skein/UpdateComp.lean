/-
Replacing one band of a family, and composing the bands with a map.
-/
import Mathlib.Data.Real.Basic

/-!
# Replacing one band of a family

## Main results

* `Skein.update_comp_left`: replacing a band commutes with composing all the bands with a map.
-/

namespace Skein

/-- Replacing a band commutes with composing all the bands with a map. -/
theorem update_comp_left {M N : Type*} {n : ℕ} (g : M → N) (b : Fin n → ℝ × ℝ → M) (k : Fin n)
    (a : ℝ × ℝ → M) :
    Function.update (fun i p => g (b i p)) k (fun p => g (a p)) =
      fun i p => g (Function.update b k a i p) := by
  funext i p
  by_cases hi : i = k
  · subst hi
    simp
  · simp [Function.update_of_ne hi]

end Skein
