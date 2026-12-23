import Canon.Lemmas.Links3.Proofs.NormalSurface.PieceCoordinates
import Canon.Lemmas.Links3.Proofs.NormalSurface.SphereCandidate
import Canon.Lemmas.NormalSurfaces.Decide.NonLinkSphere
import Canon.Lemmas.NormalSurfaces.Verifier.StepCheck

/-!
# The check of a crushing step

The verifier of a crushing step reads a gluing of tetrahedra and a surface from lists of numbers. It
computes the coefficients of the matching equations modulo a number `p`, and tests that the surface
has squares, but neither octagons nor two types of squares in a tetrahedron. Both are the official
notions.

## Main results

* `cast_matchingCoef_eq`: the coefficients are those of the official matching equations.
* `isQuadList_iff`: the test for squares is the official condition `HasOneSquareType`, for the
  coordinates without octagons that have a square.
-/

open NormalSurfaces NormalSurface TetrahedralGluing

namespace Published3.Links.StepList

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- **The coefficients of the matching equations.** The coefficient that the verifier reads from the
list of the gluing is the official one modulo `p`. The equation of the corner `b` of the face `a` of
the tetrahedron `t` has the number `16 t + 4 a + b`. -/
theorem cast_matchingCoef_eq {p : ℕ} [NeZero p]
    (c : {c : (Fin n × Fin 4) × Fin 4 // c.2 ≠ c.1.2}) (i : Fin n × Fin 10) :
    (matchingCoef p g.numberList (16 * c.1.1.1 + 4 * c.1.1.2 + c.1.2) (10 * i.1 + i.2) : ZMod p) =
      NormalSurface.matchingEquations g c i := by
  obtain ⟨⟨⟨t, a⟩, b⟩, h⟩ := c
  rw [← SphereCandidate.matchingRow_eq g (t, a) h, matchingCoef, matchingRow]
  simp only [show (10 * (i.1 : ℕ) + i.2) / 10 = i.1 by omega,
    show (10 * (i.1 : ℕ) + i.2) % 10 = i.2 by omega,
    show (16 * (t : ℕ) + 4 * a + b) / 16 = t by omega,
    show (16 * (t : ℕ) + 4 * a + b) / 4 % 4 = a by omega,
    show (16 * (t : ℕ) + 4 * a + b) % 4 = b by omega, g.partnerAt_numberList t a,
    g.partnerFaceAt_numberList t a, g.imageAt_numberList t a b, beq_iff_eq, ← Fin.ext_iff,
    arcNat_eq]
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (NeZero.pos p), ZMod.natCast_self]
  split_ifs <;> simp [sub_eq_add_neg]

/-- **The test for squares.** The coordinates of triangles, squares and octagons pass the test
exactly when there are no octagons, some square, and at most one type of square in each
tetrahedron. -/
theorem isQuadList_iff (x : Fin n × Fin 10 → ℕ) :
    isQuadList g.numberList (coordinateList x) = true ↔
      (∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0) ∧
        (∃ t, ∃ k : Fin 10, 4 ≤ k.val ∧ x (t, k) ≠ 0) ∧
          HasOneSquareType fun p : Fin n × Fin 7 => x (p.1, p.2.castLE (by norm_num)) := by
  have hoct : octagonCount x = 0 ↔ ∀ t (k : Fin 10), 7 ≤ k.val → x (t, k) = 0 :=
    ⟨apply_eq_zero_of_octagonCount, fun h => Finset.sum_eq_zero fun t _ => by
      simp [h t 7 le_rfl, h t 8 (by decide), h t 9 (by decide)]⟩
  rw [NormalSurfaces.isQuadList_iff, hoct, and_left_comm]
  refine and_congr_right fun h => and_comm.trans (and_congr (exists_congr fun t => ?_)
    (PieceCoordinates.isCompatible_iff_hasOneSquareType h))
  rw [Ne, squareTypes_eq_none_iff, not_forall]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨_, Nat.le_add_left 4 k, hk⟩
  · rintro ⟨k, hk, hx⟩
    have h7 : k.val < 7 := not_le.1 fun h' => hx (h t k h')
    refine ⟨⟨k - 4, by omega⟩, ?_⟩
    simpa only [Nat.sub_add_cancel hk] using hx

end Published3.Links.StepList
