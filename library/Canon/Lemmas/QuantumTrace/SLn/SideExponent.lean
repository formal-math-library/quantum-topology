/-
The exponents of the corner values on the sides of the triangle.
-/
import Canon.Lemmas.QuantumTrace.SLn.CornerMatrix

/-!
# The values of the triangle map on the sides

The exponents of all the monomials of a corner value agree on the sides of the triangle: on the
side of an end with state `x` the small vertex with the coordinate `i` has the exponent
`SLnTriangle.sideExponent n x i`, where `i` is the coordinate of the second vertex of the side at
a tail and of the first one at a head, and on the third side the exponents vanish
(`SLnTriangle.cornerPoint_value_top`, `SLnTriangle.cornerPoint_value_bottom`).  This is
the homogeneity that lets products of values over the faces descend to the glued torus.
-/

open Finset

namespace SLnTriangle

open Surface

/-- The exponent at the small vertex with the coordinate `i` of a side on which an arc ends with
the state `x`. -/
def sideExponent (n x i : ℕ) : ℤ := (if i ≤ x then (n : ℤ) else 0) - ((n : ℤ) - i)

variable {n : ℕ}

/-- The exponents on the sides in an entry of the top matrix. -/
theorem cornerPoint_value_top {s t : Fin n} (a : Fin 3) {v : Point n → ℤ}
    (hv : v ∈ pathExponents n s t) (b : SmallVertex n) :
    ((b.1 (a + 2) : ℕ) = 0 → v (cornerPoint a b) = sideExponent n s (b.1 (a + 1))) ∧
      ((b.1 (a + 1) : ℕ) = 0 → v (cornerPoint a b) = sideExponent n t (b.1 (a + 2))) ∧
      ((b.1 a : ℕ) = 0 → v (cornerPoint a b) = 0) := by
  have hs := coord_sum a b
  have := s.2
  obtain ⟨χ, hχ, rfl⟩ := (mem_pathExponents_iff (by omega) (by omega) t.2 v).1 hv
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e : cornerPoint a b = ⟨(n - (b.1 (a + 1) : ℕ), 0), by omega, by omega⟩ :=
      Subtype.ext (Prod.ext rfl h)
    have hi := hχ.left_iff (n - (b.1 (a + 1) : ℕ)) ⟨by omega, by omega⟩
    rw [e]
    simp only [regionExponent, sideExponent, hi]
    split_ifs <;> omega
  · have e : cornerPoint a b = ⟨(n, (b.1 (a + 2) : ℕ)), by omega, le_rfl⟩ :=
      Subtype.ext (Prod.ext (by simp [cornerPoint, cornerPair, h]) rfl)
    have hi := hχ.right_iff (b.1 (a + 2) : ℕ) ⟨by omega, le_rfl⟩
    rw [e]
    simp only [regionExponent, sideExponent, hi]
    split_ifs <;> omega
  · have e : cornerPoint a b =
        ⟨((b.1 (a + 2) : ℕ), (b.1 (a + 2) : ℕ)), le_rfl, by omega⟩ :=
      Subtype.ext (Prod.ext (by simp [cornerPoint, cornerPair]; omega) rfl)
    have hi := hχ.bottom_iff (b.1 (a + 2) : ℕ) ⟨le_rfl, by omega⟩
    rw [e]
    simp only [regionExponent, hi]
    split_ifs <;> omega

/-- The exponents on the sides in an entry of the bottom matrix. -/
theorem cornerPoint_value_bottom {s t : Fin n} (a : Fin 3) {v : Point n → ℤ}
    (hv : v ∈ pathExponents n (n + t) s) (b : SmallVertex n) :
    ((b.1 (a + 2) : ℕ) = 0 → v (cornerPoint (a + 1) b) = sideExponent n s (b.1 a)) ∧
      ((b.1 (a + 1) : ℕ) = 0 → v (cornerPoint (a + 1) b) = sideExponent n t (b.1 a)) ∧
      ((b.1 a : ℕ) = 0 → v (cornerPoint (a + 1) b) = 0) := by
  obtain ⟨h1, h2, -, -⟩ := fin_three_add a
  have hs := coord_sum a b
  have := t.2
  obtain ⟨χ, hχ, rfl⟩ := (mem_pathExponents_iff (by omega) (by omega) s.2 v).1 hv
  have hp : cornerPoint (a + 1) b = ⟨(n - (b.1 (a + 2) : ℕ), (b.1 a : ℕ)), by omega, by omega⟩ :=
    Subtype.ext (Prod.ext (by simp [cornerPoint, cornerPair, h1])
      (by simp [cornerPoint, cornerPair, h2]))
  rw [hp]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e : (⟨(n - (b.1 (a + 2) : ℕ), (b.1 a : ℕ)), by omega, by omega⟩ : Point n) =
        ⟨(n, (b.1 a : ℕ)), by omega, le_rfl⟩ :=
      Subtype.ext (Prod.ext (by simp; omega) rfl)
    have hi := hχ.right_iff (b.1 a : ℕ) ⟨by omega, le_rfl⟩
    rw [e]
    simp only [regionExponent, sideExponent, hi]
    split_ifs <;> omega
  · have e : (⟨(n - (b.1 (a + 2) : ℕ), (b.1 a : ℕ)), by omega, by omega⟩ : Point n) =
        ⟨((b.1 a : ℕ), (b.1 a : ℕ)), le_rfl, by omega⟩ :=
      Subtype.ext (Prod.ext (by simp; omega) rfl)
    have hi := hχ.bottom_iff (b.1 a : ℕ) ⟨le_rfl, by omega⟩
    rw [e]
    simp only [regionExponent, sideExponent, hi]
    split_ifs <;> omega
  · have e : (⟨(n - (b.1 (a + 2) : ℕ), (b.1 a : ℕ)), by omega, by omega⟩ : Point n) =
        ⟨(n - (b.1 (a + 2) : ℕ), 0), by omega, by omega⟩ :=
      Subtype.ext (Prod.ext rfl h)
    have hi := hχ.left_iff (n - (b.1 (a + 2) : ℕ)) ⟨by omega, by omega⟩
    rw [e]
    simp only [regionExponent, hi]
    split_ifs <;> omega

variable {R : Type*} [CommRing R] {B : Type*} [Ring B] [Algebra R B]

/-- An entry of the transport matrix lies in the span of the values at its exponents. -/
theorem transportSum_mem_span (y : (Point n → ℤ) → B) (I J : ℕ) {P : Set B}
    (h : ∀ v ∈ pathExponents n I J, y v ∈ P) : transportSum n y I J ∈ Submodule.span R P :=
  list_sum_mem fun _ hx => by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hx
    exact Submodule.subset_span (h v hv)

end SLnTriangle
