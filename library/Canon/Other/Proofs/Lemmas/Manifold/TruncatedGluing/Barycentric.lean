import Canon.Other.Proofs.Manifold.GluedTriangulation
import Mathlib.GroupTheory.Perm.Sign

/-!
# Flags of a gluing and its barycentric subdivision

A flag of a gluing is a tetrahedron with an order `π` of its vertices. The move number `j < 3`
exchanges the vertices in the places `j` and `j + 1`, and the move number `3` goes through the face
opposite the last vertex. The barycentric subdivision has a tetrahedron for each flag, whose vertex
`j` is the centre of the simplex on the first `j + 1` vertices, and is glued by the moves with the
labels of the vertices kept.

## Main definitions

* `Canon.TetrahedralGluing.Flag`, `Canon.TetrahedralGluing.move`;
* `Canon.TetrahedralGluing.Cell`: the flags up to the moves of given numbers;
* `Canon.TetrahedralGluing.barycentric`: the subdivision;
* `Canon.TetrahedralGluing.IsSigned`: signs with opposite orientations induced on glued faces,
  and `Canon.TetrahedralGluing.flagSign`, the sign of a flag.

## Main results

* `Canon.TetrahedralGluing.flagSign_move`: each move changes the sign.
-/

namespace Canon

namespace TetrahedralGluing

variable (T : TetrahedralGluing)

/-- A tetrahedron with an order of its vertices. -/
abbrev Flag : Type := T.Tetrahedron × Equiv.Perm (Fin 4)

/-- The neighbouring flag with the number `j`. -/
def move (j : Fin 4) (x : T.Flag) : T.Flag :=
  if j = 3 then ((T.partner (x.1, x.2 3)).1, T.vertexMap (x.1, x.2 3) * x.2)
  else (x.1, x.2 * Equiv.swap j (j + 1))

theorem move_three (x : T.Flag) :
    T.move 3 x = ((T.partner (x.1, x.2 3)).1, T.vertexMap (x.1, x.2 3) * x.2) := if_pos rfl

theorem move_of_ne {j : Fin 4} (h : j ≠ 3) (x : T.Flag) :
    T.move j x = (x.1, x.2 * Equiv.swap j (j + 1)) := if_neg h

theorem partner_move_three (x : T.Flag) :
    ((T.move 3 x).1, (T.move 3 x).2 3) = T.partner (x.1, x.2 3) := by
  rw [move_three]
  exact Prod.ext rfl (T.vertexMap_opposite (x.1, x.2 3))

theorem move_move (j : Fin 4) (x : T.Flag) : T.move j (T.move j x) = x := by
  by_cases h : j = 3
  · subst h
    conv_lhs => rw [move_three, partner_move_three, T.partner_partner, T.vertexMap_partner]
    rw [move_three, ← Equiv.Perm.inv_def, inv_mul_cancel_left]
  · simp [move_of_ne T h, mul_assoc]

theorem move_ne (j : Fin 4) (x : T.Flag) : T.move j x ≠ x := by
  by_cases h : j = 3
  · subst h
    intro e
    exact T.partner_ne (x.1, x.2 3) (by rw [← partner_move_three, e])
  · rw [move_of_ne T h]
    intro e
    have := mul_eq_left.1 (congrArg Prod.snd e)
    rw [Equiv.swap_eq_one_iff] at this
    exact absurd this (by revert h; fin_cases j <;> decide)

/-- Two flags are related over `J` when a move with a number in `J` takes one to the other. -/
def CellRel (J : Finset (Fin 4)) (x y : T.Flag) : Prop := ∃ j ∈ J, y = T.move j x

/-- The flags up to the moves with numbers in `J`; without the number `d` these are the simplices
of dimension `d`. -/
def Cell (J : Finset (Fin 4)) : Type := Quot (T.CellRel J)

/-- The cell of a flag. -/
def cell (J : Finset (Fin 4)) (x : T.Flag) : T.Cell J := Quot.mk _ x

instance (J : Finset (Fin 4)) : Finite (T.Cell J) := inferInstanceAs (Finite (Quot _))

noncomputable instance (J : Finset (Fin 4)) : Fintype (T.Cell J) := Fintype.ofFinite _

theorem cell_move {J : Finset (Fin 4)} {j : Fin 4} (hj : j ∈ J) (x : T.Flag) :
    T.cell J (T.move j x) = T.cell J x :=
  (Quot.sound ⟨j, hj, rfl⟩).symm

variable {T} in
/-- A function of flags that no move in `J` changes, as a function of cells. -/
def Cell.lift {α : Type*} {J : Finset (Fin 4)} (g : T.Flag → α)
    (hg : ∀ j ∈ J, ∀ x, g (T.move j x) = g x) : T.Cell J → α :=
  Quot.lift g fun x _ ⟨j, hj, hy⟩ => hy ▸ (hg j hj x).symm

/-- The barycentric subdivision; only centres of ideal vertices are ideal. -/
def barycentric : TetrahedralGluing where
  Tetrahedron := T.Flag
  partner f := (T.move f.2 f.1, f.2)
  vertexMap _ := 1
  partner_partner f := Prod.ext (T.move_move f.2 f.1) rfl
  partner_ne f := fun e => T.move_ne f.2 f.1 (congrArg Prod.fst e)
  vertexMap_opposite _ := rfl
  vertexMap_partner _ := rfl
  IsIdealCorner x v := v = 0 ∧ T.IsIdealCorner x.1 (x.2 0)
  isIdealCorner_glue := by
    rintro ⟨⟨t, π⟩, j⟩ v hv
    simp only [Equiv.Perm.one_apply]
    refine and_congr_right fun hv0 => ?_
    subst hv0
    by_cases h : j = 3
    · subst h
      rw [move_three]
      exact T.isIdealCorner_glue (t, π 3) (π 0) fun e => absurd (π.injective e) (by decide)
    · rw [move_of_ne T h]
      simp only [Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne hv fun e => ?_]
      clear hv
      revert h e
      revert j
      decide

/-- Signs on the tetrahedra that induce opposite orientations on glued faces. -/
def IsSigned (σ : T.Tetrahedron → ℤˣ) : Prop :=
  ∀ f, σ (T.partner f).1 = -σ f.1 * Equiv.Perm.sign (T.vertexMap f)

/-- The sign of a flag: that of its tetrahedron times that of its order. -/
def flagSign (σ : T.Tetrahedron → ℤˣ) (x : T.Flag) : ℤˣ := σ x.1 * Equiv.Perm.sign x.2

variable {T} {σ : T.Tetrahedron → ℤˣ}

theorem flagSign_move (h : T.IsSigned σ) (j : Fin 4) (x : T.Flag) :
    T.flagSign σ (T.move j x) = -T.flagSign σ x := by
  by_cases hj : j = 3
  · subst hj
    rw [move_three, flagSign, flagSign, map_mul, h (x.1, x.2 3), mul_assoc,
      ← mul_assoc (Equiv.Perm.sign _), Int.units_mul_self, one_mul, neg_mul]
  · rw [move_of_ne T hj, flagSign, flagSign, map_mul,
      Equiv.Perm.sign_swap (by revert hj; fin_cases j <;> decide)]
    simp

/-- The signs of the flags are signs for the subdivision. -/
theorem isSigned_flagSign (h : T.IsSigned σ) : T.barycentric.IsSigned (T.flagSign σ) := fun f => by
  simpa [barycentric] using flagSign_move h f.2 f.1

end TetrahedralGluing

end Canon
