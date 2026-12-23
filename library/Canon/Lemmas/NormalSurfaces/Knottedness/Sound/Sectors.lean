/-
Sectors between marks that follow one another.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Trivial

/-!
# Sectors

A sector stays at one vertex, and a mark follows and is followed by one mark only.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- A sector stays at one vertex. -/
theorem Sector.sameCycle {x y : Fin C.size} (h : C.Sector x y) : C.turn.SameCycle x y :=
  let ⟨_, _, n, _, e, _⟩ := h
  ⟨n, by simpa using e⟩

/-- A mark follows one mark only. -/
theorem Sector.left_unique {x x' y : Fin C.size} (h : C.Sector x y) (h' : C.Sector x' y) :
    x = x' := by
  obtain ⟨hx, -, n, hn, e, hfree⟩ := h
  obtain ⟨hx', -, m, hm, e', hfree'⟩ := h'
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · have : x = (C.turn ^ (m - n)) x' := (C.turn ^ n).injective (by
      rw [e, ← Perm.mul_apply, ← pow_add, show n + (m - n) = m by omega, e'])
    exact absurd hx (by rw [this, hfree' _ (by omega) (by omega)]; exact Bool.false_ne_true)
  · exact (C.turn ^ n).injective (e.trans e'.symm)
  · have : x' = (C.turn ^ (n - m)) x := (C.turn ^ m).injective (by
      rw [e', ← Perm.mul_apply, ← pow_add, show m + (n - m) = n by omega, e])
    exact absurd hx' (by rw [this, hfree _ (by omega) (by omega)]; exact Bool.false_ne_true)

/-- One mark follows a mark. -/
theorem Sector.unique {x y y' : Fin C.size} (h : C.Sector x y) (h' : C.Sector x y') :
    y = y' := by
  obtain ⟨-, hy, n, hn, e, hfree⟩ := h
  obtain ⟨-, hy', m, hm, e', hfree'⟩ := h'
  rcases lt_trichotomy n m with hlt | rfl | hlt
  · exact absurd hy (by rw [← e, hfree' n hn hlt]; exact Bool.false_ne_true)
  · exact e.symm.trans e'
  · exact absurd hy' (by rw [← e', hfree m hm hlt]; exact Bool.false_ne_true)

end NormalSurfaces.Knottedness.PatternedComplex
