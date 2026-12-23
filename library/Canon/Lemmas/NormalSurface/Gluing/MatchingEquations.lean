/-
The matching equations of piece coordinates in a gluing of tetrahedra.
-/
import Canon.Lemmas.NormalSurface.Gluing.Indecomposable
import Canon.NormalSurface.Gluing

/-!
# Matching equations

In a face of a tetrahedron a piece leaves normal arcs, each cutting one corner off the other two.
`NormalSurface.arcNumber k a b` is the number of arcs that a piece of type `k` leaves in the face
`a` around the corner `b`, for the ten types of `NormalSurface.IsPieceOfType`; it agrees with the
numbers of crossings on the edges (`NormalSurface.arcNumber_add_arcNumber_disc` and
`NormalSurface.arcNumber_add_arcNumber_octagon`).  The matching equations of a gluing say that
glued faces have the same number of arcs around glued corners.  There are `16 * n` of them with
coefficients `0`, `1` and `-1`, so their indecomposable solutions are bounded by a computable
function of `n` alone.

## Main definitions

* `NormalSurface.arcNumber`: the arcs of the ten types of pieces.
* `TetrahedralGluing.matchingEquations`: the equations.
-/

namespace NormalSurface

/-- The number of normal arcs that a piece of the type `k` leaves in the face opposite `a` around
the corner `b`.  A triangle leaves one at its own corner; a square that separates `0, j` from the
others leaves one at the corner that goes with `a`; an octagon that meets the edge `0 j` twice
leaves one at each of the other two corners. -/
def arcNumber (k : Fin 10) (a b : Fin 4) : ℕ :=
  if a = b then 0
  else if k.val < 4 then (if b.val = k.val then 1 else 0)
  else if k.val < 7 then (if a.val ^^^ b.val = k.val - 3 then 1 else 0)
  else if a.val ^^^ b.val = k.val - 6 then 0 else 1

/-- At most one arc of a piece cuts a given corner of a given face. -/
theorem arcNumber_le_one (k : Fin 10) (a b : Fin 4) : arcNumber k a b ≤ 1 := by
  unfold arcNumber
  split_ifs <;> omega

/-- The vertices that a disc of each of the seven disc types separates from the others, in the
order of `IsPieceOfType`. -/
def separatedCorners : Fin 7 → Finset (Fin 4) :=
  ![{0}, {1}, {2}, {3}, {0, 1}, {0, 2}, {0, 3}]

/-- The first seven types are the discs separating these vertices. -/
theorem isPieceOfType_disc (k : Fin 7) :
    IsPieceOfType (k.castLE (by norm_num)) = IsDiscSeparating (separatedCorners k) := by
  fin_cases k <;> rfl

/-- In either face at an edge, the arcs of a disc cross the edge once if it separates the ends and
never otherwise. -/
theorem arcNumber_add_arcNumber_disc : ∀ (k : Fin 7) (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
    arcNumber (k.castLE (by norm_num)) a b + arcNumber (k.castLE (by norm_num)) a c =
      if (b ∈ separatedCorners k ↔ c ∉ separatedCorners k) then 1 else 0 := by
  decide

/-- The permutations that name the three octagons, in the order of `IsPieceOfType`. -/
def octagonPerm : Fin 3 → Equiv.Perm (Fin 4) :=
  ![1, Equiv.swap 1 2, Equiv.swap 1 3]

/-- The last three types are the octagons of these permutations. -/
theorem isPieceOfType_octagon (k : Fin 3) :
    IsPieceOfType (k.natAdd 7) = IsOctagonOfType (octagonPerm k) := by
  fin_cases k <;> rfl

/-- In either face at an edge, the arcs of an octagon cross the edge twice if it is one of its two
doubled edges and once otherwise. -/
theorem arcNumber_add_arcNumber_octagon : ∀ (k : Fin 3) (a b c : Fin 4), a ≠ b → a ≠ c → b ≠ c →
    arcNumber (k.natAdd 7) a b + arcNumber (k.natAdd 7) a c =
      if ({b, c} : Finset (Fin 4)) = {octagonPerm k 0, octagonPerm k 1} ∨
          ({b, c} : Finset (Fin 4)) = {octagonPerm k 2, octagonPerm k 3} then 2 else 1 := by
  decide

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type*} [DecidableEq τ] (g : TetrahedralGluing τ)

/-- The coefficient of the piece type `i` in the equation of the face `f` at its corner `b`: the
arcs around `b` on the one side less the arcs around the glued corner on the other. -/
def matchingRow (f : τ × Fin 4) (b : Fin 4) (i : τ × Fin 10) : ℤ :=
  (if i.1 = f.1 then (arcNumber i.2 f.2 b : ℤ) else 0) -
    if i.1 = (g.partner f).1 then (arcNumber i.2 (g.partner f).2 (g.vertexMap f b) : ℤ) else 0

/-- The coefficients of the matching equations are `0`, `1` and `-1`. -/
theorem abs_matchingRow_le (f : τ × Fin 4) (b : Fin 4) (i : τ × Fin 10) :
    |g.matchingRow f b i| ≤ 1 := by
  have h₁ := arcNumber_le_one i.2 f.2 b
  have h₂ := arcNumber_le_one i.2 (g.partner f).2 (g.vertexMap f b)
  rw [abs_le]
  simp only [matchingRow]
  split_ifs <;> omega

/-- The number of arcs in the face `f` around its corner `b`, for pieces in the numbers `x`. -/
def arcSum (x : τ × Fin 10 → ℕ) (f : τ × Fin 4) (b : Fin 4) : ℕ :=
  ∑ k, arcNumber k f.2 b * x (f.1, k)

section Fintype

variable [Fintype τ]

/-- A matching equation says that two arc numbers agree. -/
theorem sum_matchingRow_mul (x : τ × Fin 10 → ℕ) (f : τ × Fin 4) (b : Fin 4) :
    ∑ i, g.matchingRow f b i * (x i : ℤ) =
      (arcSum x f b : ℤ) - arcSum x (g.partner f) (g.vertexMap f b) := by
  simp [matchingRow, arcSum, Fintype.sum_prod_type, sub_mul, Finset.sum_sub_distrib, ite_mul]

end Fintype

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The matching equations of a gluing of `n` tetrahedra, one for each face and each corner. -/
def matchingEquations : List (Fin n × Fin 10 → ℤ) :=
  (List.finRange n).flatMap fun t => (List.finRange 4).flatMap fun a =>
    (List.finRange 4).map fun b => g.matchingRow (t, a) b

/-- There are `16 * n` matching equations. -/
theorem length_matchingEquations : g.matchingEquations.length = 16 * n := by
  simp [matchingEquations, List.length_flatMap, mul_comm]

/-- Coordinates solve the matching equations exactly when glued faces have the same arcs. -/
theorem solvesAll_matchingEquations_iff (x : Fin n × Fin 10 → ℕ) :
    SolvesAll g.matchingEquations x ↔
      ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b) := by
  constructor
  · rintro h ⟨t, a⟩ b
    have := h (g.matchingRow (t, a) b)
      (by simp only [matchingEquations, List.mem_flatMap, List.mem_map]
          exact ⟨t, List.mem_finRange t, a, List.mem_finRange a, b, List.mem_finRange b, rfl⟩)
    rw [sum_matchingRow_mul, sub_eq_zero] at this
    exact_mod_cast this
  · intro h r hr
    simp only [matchingEquations, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨t, -, a, -, b, -, rfl⟩ := hr
    rw [sum_matchingRow_mul, h, sub_self]

/-- An indecomposable solution of the matching equations has at most
`solutionBound 1 (16 * n)` pieces. -/
theorem sum_le_of_indecomposable {x : Fin n × Fin 10 → ℕ}
    (hx : IsIndecomposableSolution g.matchingEquations x) :
    ∑ i, x i ≤ solutionBound 1 (16 * n) := by
  have h := sum_le_solutionBound 1 g.matchingEquations x (fun r hr i => by
    simp only [matchingEquations, List.mem_flatMap, List.mem_map] at hr
    obtain ⟨t, -, a, -, b, -, rfl⟩ := hr
    simpa using g.abs_matchingRow_le (t, a) b i) hx
  rwa [length_matchingEquations] at h

end TetrahedralGluing
