/-
Returning arcs of lifted curves are pushed across their wall.
-/
import Canon.Lemmas.Skein.Punctured.ReturnInner
import Canon.Lemmas.Skein.Punctured.ReturnPush
import Canon.Lemmas.Skein.Punctured.StraightMove

/-!
# Returning arcs of lifted curves are pushed across their wall

A lifted simple closed curve of the once-punctured torus which crosses the walls transversally
and has a returning arc is carried by a straight move to a curve with fewer wall points: after a
symmetry of the walls the arc lies to the right of a vertical wall; an innermost such arc is
squeezed, with two short collars, into a thin box to the left of the wall.  The class of the
curve in the skein algebra changes by a scalar.

## Main results

* `Skein.Punctured.isPushable_of_hasReturn`: a curve with a returning arc can be pushed.
* `Skein.Punctured.exists_of_hasReturn`: its class is a multiple of the class of a curve with
  fewer wall points.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein.Punctured

open Skein.TorusProductToSum Set

variable (o' : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) Surface.puncturedTorus)
  (R : Type*) [CommRing R] (A : Rˣ)

/-- A lifted curve transverse to the walls with a returning arc to the right of a vertical wall
can be pushed. -/
theorem isPushable_of_isRightReturn {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (ht : IsTransverse c) (h : ∃ a b m, IsRightReturn c a b m) : IsPushable c w := by
  obtain ⟨a, b, m, hr, hin⟩ := exists_innermost_isRightReturn hc ht h
  exact isPushable_of_innermost hc ht hr hin

/-- A lifted curve transverse to the walls with a returning arc can be pushed. -/
theorem isPushable_of_hasReturn {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (ht : IsTransverse c) (h : HasReturn c) : IsPushable c w := by
  rcases exists_isRightReturn_of_hasReturn hc h with h | h | h | h
  · exact isPushable_of_isRightReturn hc ht h
  · exact isPushable_of_negX (isPushable_of_isRightReturn hc.negX (ht.negX hc) h)
  · exact isPushable_of_swap (isPushable_of_isRightReturn hc.swap (ht.swap hc) h)
  · exact isPushable_of_swap (isPushable_of_negX
      (isPushable_of_isRightReturn hc.swap.negX ((ht.swap hc).negX hc.swap) h))

/-- **A returning arc.**  A curve with a returning arc is moved to a curve with fewer wall
points: an innermost returning arc is pushed across its wall. -/
theorem exists_of_hasReturn {c : ℝ → ℝ × ℝ} {w : ℤ × ℤ} (hc : IsPLoop c w)
    (ht : IsTransverse c) (h : HasReturn c) :
    ∃ c' : ℝ → ℝ × ℝ, IsPLoop c' w ∧ IsTransverse c' ∧ wallCount c' < wallCount c ∧
      ∃ r : R, pClass o' R A ![c] = r • pClass o' R A ![c'] := by
  obtain ⟨c', hc', ht', hlt, hmove⟩ := isPushable_of_hasReturn hc ht h
  have hmulti : ∀ {c₁ : ℝ → ℝ × ℝ}, IsPLoop c₁ w → IsPMulti ![c₁] := fun {c₁} h₁ =>
    ⟨fun i => ⟨w, by simpa using h₁⟩, fun i j _ _ _ => Subsingleton.elim i j⟩
  exact ⟨c', hc', ht', hlt, exists_smul_pClass_of_lMove o' R A (hmulti hc) (hmulti hc')
    fun i => by simpa using hmove⟩

end Skein.Punctured
