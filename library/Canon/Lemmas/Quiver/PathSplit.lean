/-
Splitting paths of a quiver.
-/
import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Splitting paths of a quiver

A path of a quiver can be cut at every place, and two ways of writing one path as a
composite are related by a path between the two middle vertices. These facts are stated
here for paths between arbitrary vertices, so that the middle vertices of the two
decompositions need not be known to agree beforehand.

## Main results

* `Quiver.Path.exists_eq_comp_of_comp_eq_comp`: if `p₁.comp p₂ = q₁.comp q₂` and `p₁` is not
  longer than `q₁`, then `q₁ = p₁.comp r` and `p₂ = r.comp q₂` for some path `r`.
* `Quiver.Path.eq_of_comp_eq_comp_of_length_eq`: two decompositions of a path with first
  parts of the same length agree.
* `Quiver.Path.exists_eq_cons_comp_toPath_comp`: a path can be cut around two consecutive
  arrows.
-/

namespace Quiver.Path

variable {V : Type*} [Quiver V]

/-- If a path is written in two ways as a composite, and the first part of the first way is
not longer than that of the second, then the two ways differ by a path between the middle
vertices. -/
theorem exists_eq_comp_of_comp_eq_comp {x y y' z : V} (p₁ : Path x y) (p₂ : Path y z)
    (q₁ : Path x y') (q₂ : Path y' z) (h : p₁.comp p₂ = q₁.comp q₂)
    (hl : p₁.length ≤ q₁.length) : ∃ r : Path y y', q₁ = p₁.comp r ∧ p₂ = r.comp q₂ := by
  induction q₂ with
  | nil => exact ⟨p₂, h.symm, rfl⟩
  | cons q₂ e ih =>
    cases p₂ with
    | nil =>
      exfalso
      have hlen := congrArg length h
      rw [comp_nil, comp_cons, length_cons, length_comp] at hlen
      omega
    | cons p₂ e' =>
      rw [comp_cons, comp_cons] at h
      obtain rfl := obj_eq_of_cons_eq_cons h
      have h₁ := eq_of_heq (heq_of_cons_eq_cons h)
      have h₂ := eq_of_heq (hom_heq_of_cons_eq_cons h)
      obtain ⟨r, hr₁, hr₂⟩ := ih p₂ h₁
      exact ⟨r, hr₁, by rw [hr₂, h₂, comp_cons]⟩

/-- Two ways of writing a path as a composite with first parts of the same length agree. -/
theorem eq_of_comp_eq_comp_of_length_eq {x y y' z : V} (p₁ : Path x y) (p₂ : Path y z)
    (q₁ : Path x y') (q₂ : Path y' z) (h : p₁.comp p₂ = q₁.comp q₂)
    (hl : p₁.length = q₁.length) : y = y' ∧ HEq p₁ q₁ ∧ HEq p₂ q₂ := by
  obtain ⟨r, hr₁, hr₂⟩ := exists_eq_comp_of_comp_eq_comp p₁ p₂ q₁ q₂ h (Nat.le_of_eq hl)
  have hr : r.length = 0 := by
    have hlen := congrArg length hr₁
    rw [length_comp] at hlen
    omega
  obtain rfl := eq_of_length_zero r hr
  obtain rfl := eq_nil_of_length_zero r hr
  rw [comp_nil] at hr₁
  rw [nil_comp] at hr₂
  exact ⟨rfl, heq_of_eq hr₁.symm, heq_of_eq hr₂⟩

/-- A path of length at least `j + 2` can be cut around its arrows number `j + 1` and
`j + 2`. -/
theorem exists_eq_cons_comp_toPath_comp {x z' : V} (P : Path x z') (j : ℕ)
    (hj : j + 2 ≤ P.length) :
    ∃ (a b c : V) (p : Path x a) (f : a ⟶ b) (g : b ⟶ c) (q : Path c z'),
      P = (p.cons f).comp (g.toPath.comp q) ∧ p.length = j := by
  obtain ⟨c, p', q, hpq, hp'⟩ := P.exists_eq_comp_of_le_length hj
  cases p' with
  | nil => rw [length_nil] at hp'; omega
  | cons p'' g =>
    cases p'' with
    | nil => rw [length_cons, length_nil] at hp'; omega
    | cons p f =>
      refine ⟨_, _, _, p, f, g, q, ?_, ?_⟩
      · rw [hpq, ← comp_assoc, comp_toPath_eq_cons]
      · rw [length_cons, length_cons] at hp'
        omega

/-- Two paths that start with an arrow and are equal have the same first arrow and the same
remainder. -/
theorem toPath_comp_eq_toPath_comp {x y y' z : V} (f : x ⟶ y) (q : Path y z) (f' : x ⟶ y')
    (q' : Path y' z) (h : f.toPath.comp q = f'.toPath.comp q') :
    y = y' ∧ HEq f f' ∧ HEq q q' := by
  obtain ⟨rfl, h₁, h₂⟩ := eq_of_comp_eq_comp_of_length_eq f.toPath q f'.toPath q' h rfl
  exact ⟨rfl, hom_heq_of_cons_eq_cons (eq_of_heq h₁), h₂⟩

end Quiver.Path
