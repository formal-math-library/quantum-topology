/-
The corner values of the ideal triangle for n = 1.
-/
import Canon.Lemmas.Skein.QuantumTorus
import Canon.Lemmas.Skein.SLnSkein.OneWebCharacter
import Canon.QuantumTrace.SLn.TriangleMap.Basic

/-!
# `1`-webs

For `n = 1` the corner values of the triangle are `1`: the character of the stated skein algebra
with the value `1` on every web has them.

## Main results

* `Skein.slnCornerValue_of_one`, `Skein.slnReverseCornerValue_of_one`: the corner values.
-/

namespace Skein

variable {S : Type*} [TopologicalSpace S] {R : Type*} [CommRing R] {F E' : Type*}

/-- For `n = 1` there are no small vertices. -/
theorem isEmpty_smallVertex_one : IsEmpty (Surface.SmallVertex 1) :=
  ⟨fun b => by have := b.2; simp [Fin.fin_one_eq_zero] at this⟩

/-- The exponents for `n = 1` vanish. -/
theorem triangleExponent_of_one (τ : Surface.IdealTriangulation S F E') (f : F)
    (k : Surface.SmallVertex 1 → ℤ) : triangleExponent τ f k = 0 := by
  have := isEmpty_smallVertex_one
  funext v
  simp [triangleExponent]

variable [Fintype F] (w : Rˣ) (τ : Surface.IdealTriangulation S F E') (f : F) (a : Fin 3)
  (s t : Fin 1)

/-- The corner values for `n = 1` are `1`. -/
theorem slnCornerValue_of_one : slnCornerValue w τ f a s t = 1 := by
  have h : climbingPaths (n := 1) ((t : ℕ) + 1) ((s : ℕ) + 1) true = {0} := by
    ext p
    simp [climbingPaths, funext_iff, Fin.fin_one_eq_zero, Subsingleton.elim p 0]
  rw [slnCornerValue, if_pos (Subsingleton.elim t s).le, h, Finset.sum_singleton,
    triangleExponent_of_one, QuantumTorus.e_zero]

/-- The reversed corner values for `n = 1` are `1`. -/
theorem slnReverseCornerValue_of_one : slnReverseCornerValue w τ f a s t = 1 := by
  have h : climbingPaths (n := 1) (1 - (s : ℕ)) (1 - (t : ℕ)) false = {0} := by
    ext p
    simp [climbingPaths, funext_iff, Fin.fin_one_eq_zero, Subsingleton.elim p 0]
  rw [slnReverseCornerValue, if_pos (Subsingleton.elim t s).le, h, Finset.sum_singleton,
    triangleExponent_of_one, QuantumTorus.e_zero]

end Skein
