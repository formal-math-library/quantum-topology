/-
The holonomy of the figure-eight triangulation modulo two.
-/
import Canon.KnotResurgence.CuspLoop
import Canon.Lemmas.TuraevViro.IdealExamples
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.NumberTheory.Divisors

/-!
# The holonomy of the figure-eight triangulation modulo two

The regular shapes of the figure-eight triangulation put its vertices at Eisenstein integers and
fractions of them.  Modulo two these are points of the projective line over the field with four
elements, on which the holonomy acts by even permutations.  Six tetrahedra meet at each edge.
-/

namespace Published3.FigureEightReduction

open TuraevViro.IdealExamples

/-- The vertices of the two tetrahedra on the projective line over the field with the elements
`0`, `1`, `w`, `w + 1`; the points `∞`, `0`, `1`, `w`, `w + 1` are numbered in this order. -/
def place (t : Bool) : Fin 4 → Fin 5 :=
  if t then ![4, 1, 3, 2] else ![0, 1, 2, 3]

/-- The holonomy through the faces. -/
def move : Fin 4 → alternatingGroup (Fin 5) :=
  ![1, ⟨Equiv.swap 0 1 * Equiv.swap 3 4, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 4 * Equiv.swap 4 3,
      Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩,
    ⟨Equiv.swap 0 3 * Equiv.swap 2 4, Equiv.Perm.mem_alternatingGroup.2 (by decide)⟩]

theorem move_smul_place : ∀ f b : Fin 4, b ≠ f →
    move f • place true (figureEightPerm f b) = place false b := by
  decide

/-- Each edge of the figure-eight triangulation belongs to six edges of tetrahedra. -/
theorem minimalPeriod_eq (x : Bool × Equiv.Perm (Fin 4)) :
    Function.minimalPeriod (fun y : Bool × Equiv.Perm (Fin 4) =>
      ((figureEight.neighbourSide y.1 (y.2 2)).1,
        figureEight.gluingPerm y.1 (y.2 2) * y.2 * Equiv.swap 2 3)) x = 6 := by
  set f := fun y : Bool × Equiv.Perm (Fin 4) => ((figureEight.neighbourSide y.1 (y.2 2)).1,
    figureEight.gluingPerm y.1 (y.2 2) * y.2 * Equiv.swap 2 3)
  have key : ∀ x, f^[6] x = x ∧ f^[3] x ≠ x ∧ f^[2] x ≠ x := by decide +kernel
  obtain ⟨h6, h3, h2⟩ := key x
  have hp : ∀ n, Function.minimalPeriod f x ∣ n → f^[n] x = x := fun n hn =>
    Function.isPeriodicPt_iff_minimalPeriod_dvd.2 hn
  have h := Nat.mem_divisors.2 ⟨Function.IsPeriodicPt.minimalPeriod_dvd h6, by norm_num⟩
  rw [show Nat.divisors 6 = {1, 2, 3, 6} by decide] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h
  · exact absurd (hp 2 (h ▸ one_dvd _)) h2
  · exact absurd (hp 2 (h ▸ dvd_rfl)) h2
  · exact absurd (hp 3 (h ▸ dvd_rfl)) h3
  · exact h

end Published3.FigureEightReduction
