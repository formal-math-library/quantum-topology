import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.ClosedBraid.State
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Triangle

/-!
# The braid relation as a slide of a triangle

For positive crossings the two sides of the braid relation are conjugate by the slide of the
triangle that they bound.
-/

namespace Canon

namespace SkeinState

open BraidGroup

variable {Y : Type*} [DecidableEq Y] {n : ℕ}

/-- On top of a stack the two sides of a braid relation differ by a slide of the triangle. -/
lemma insertPerm_slide {i j : Fin (n - 1)} (hij : (i : ℕ) + 1 = j) {x y z : Y}
    {o : Y ⊕ Fin n → Bool} (hzy : (.inl z : Y ⊕ Fin n) ≠ .inl y)
    (hyx : (.inl y : Y ⊕ Fin n) ≠ .inl x) (hxz : (.inl x : Y ⊕ Fin n) ≠ .inl z)
    (hx : o (.inl x) = false) (hy : o (.inl y) = false) (hz : o (.inl z) = false) :
    insertPerm (x, j) * insertPerm (y, i) * insertPerm (z, j) * slidePerm (.inl z) (.inl y)
      (.inl x) o =
      slidePerm (.inl z) (.inl y) (.inl x) o *
        (insertPerm (z, i) * insertPerm (y, j) * insertPerm (x, i)) := by
  have hne : left i ≠ right i ∧ left i ≠ right j ∧ right i ≠ right j ∧ left j = right i := by
    simp [left, right, Fin.ext_iff, hij]
    omega
  obtain ⟨hab, hac, hbc, hjl⟩ := hne
  simp only [ne_eq, Sum.inl.injEq] at hzy hyx hxz
  refine Equiv.ext fun u => ?_
  simp only [Equiv.Perm.mul_apply, insertPerm, slidePerm, hjl, hx, hy, hz, Bool.not_false]
  set a := left i
  set b := right i
  set c := right j
  rcases u with ⟨w | p, _ | _⟩
  rotate_left 3
  · -- a marker on top
    by_cases h₁ : p = a <;> by_cases h₂ : p = b <;> by_cases h₃ : p = c <;>
      simp_all [Equiv.swap_apply_def, Ne.symm]
  all_goals first
    | (simp [Equiv.swap_apply_def]; done)
    | (by_cases h₁ : w = x <;> by_cases h₂ : w = y <;> by_cases h₃ : w = z <;>
        simp_all [Equiv.swap_apply_def, Ne.symm])

end SkeinState

end Canon
