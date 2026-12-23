import Canon.Geometry.Manifold.FlatConnection.Moduli
import Canon.Lemmas.StableMappingClass.Torelli.TableAut

/-!
# The surface word as a list of numbers

The computations with tables of words write the letters of the free group on `a i`, `b i` as
numbers: `2 i` is `a i`, `2 (g + i)` is `b i`, and the next number is the inverse.  In these
numbers the list `StableMappingClass.WordTable.surfaceWord` is `FlatConnection.surfaceWord`, letter
by letter, and both have the same value in every group.

## Main results

* `Published3.Links.SurfaceWordLetters.map_letterNumber_surfaceWord`
* `Published3.Links.SurfaceWordLetters.eval_surfaceWord`
-/

open StableMappingClass

namespace Published3.Links.SurfaceWordLetters

variable {g : ℕ}

/-- The number of a letter: `a i` has the number `2 i`, `b i` the number `2 (g + i)`, and the
inverse of a letter has the next number. -/
def letterNumber (y : (Fin g × Fin 2) × Bool) : ℕ :=
  2 * (g * y.1.2 + y.1.1) + cond y.2 0 1

/-- Different letters have different numbers. -/
theorem letterNumber_injective : Function.Injective (letterNumber (g := g)) := by
  rintro ⟨⟨i, s⟩, b⟩ ⟨⟨j, t⟩, c⟩ h
  have hi := i.2
  have hj := j.2
  fin_cases s <;> fin_cases t <;> cases b <;> cases c <;>
    simp [letterNumber, Fin.ext_iff] at h ⊢ <;> omega

/-- The numbers of letters are read as the letters. -/
theorem letter_letterNumber {G : Type*} [Group G] (x : ℕ → G) (y : (Fin g × Fin 2) × Bool) :
    WordTable.letter x (letterNumber y) =
      cond y.2 (x (g * y.1.2 + y.1.1)) (x (g * y.1.2 + y.1.1))⁻¹ := by
  obtain ⟨i, b⟩ := y
  have h : ∀ n : ℕ, WordTable.letter x (2 * n + 1) = (x n)⁻¹ := fun n => by
    rw [WordTable.letter, if_neg (by omega), show (2 * n + 1) / 2 = n by omega]
  cases b
  · exact h _
  · simp [letterNumber, WordTable.letter]

variable (g)

/-- **The surface word**: the list of numbers is the list of the numbers of the letters of the
surface word. -/
theorem map_letterNumber_surfaceWord :
    (FlatConnection.surfaceWord g).map letterNumber = WordTable.surfaceWord g := by
  simp [FlatConnection.surfaceWord, WordTable.surfaceWord, letterNumber, List.flatMap,
    List.map_flatten, Function.comp_def]
  rfl

/-- The list of numbers has the value of the surface word in every group. -/
theorem eval_surfaceWord {G : Type*} [Group G] (x : ℕ → G) :
    WordTable.eval x (WordTable.surfaceWord g) =
      FreeGroup.lift (fun i : Fin g × Fin 2 => x (g * i.2 + i.1))
        (FreeGroup.mk (FlatConnection.surfaceWord g)) := by
  rw [← map_letterNumber_surfaceWord, WordTable.eval, List.map_map, FreeGroup.lift_mk]
  exact congrArg List.prod (List.map_congr_left fun y _ => letter_letterNumber x y)

end Published3.Links.SurfaceWordLetters
