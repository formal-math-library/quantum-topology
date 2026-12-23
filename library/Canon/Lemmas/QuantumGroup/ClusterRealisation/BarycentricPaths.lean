/-
The two path systems of a punctured disc in barycentric coordinates of two glued triangles.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.PathLayout
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators

/-!
# Paths in two triangles glued along two sides

The vertices of the `(n + 1)`-triangulation of a triangle are the weights `(a, b, c)` with sum
`n + 1` and no entry `n + 1`, `a` the weight of the puncture.  The disc has two such triangles,
glued along the sides `b = 0` and `c = 0` by exchanging `b` and `c`.  This file shows, for any
vertex map with these identifications, that the two systems of paths have the layout needed for
path coordinates, and constructs the weight that is positive on the interior of the paths and
vanishes on the sums of paired full paths.
-/

namespace QuantumGroup.ClusterRealisation

open QuantumGroup.TypeAStraightening

/-- A vertex of one of the two triangles. -/
abbrev RawVertex : Type :=
  Bool × ℕ × ℕ × ℕ

/-- The weights lie in the triangulation and are not a corner. -/
def RawVertex.IsValid (n : ℕ) (x : RawVertex) : Prop :=
  x.2.1 + x.2.2.1 + x.2.2.2 = n + 1 ∧ x.2.1 ≤ n ∧ x.2.2.1 ≤ n ∧ x.2.2.2 ≤ n

/-- Two vertices are identified in the disc: they are equal, or lie on a glued side of the two
triangles and correspond under the exchange of the last two weights. -/
def RawVertex.IsGlued (x y : RawVertex) : Prop :=
  x = y ∨ (x.1 ≠ y.1 ∧ (x.2.2.1 = 0 ∨ x.2.2.2 = 0) ∧ y.2.1 = x.2.1 ∧ y.2.2.1 = x.2.2.2 ∧
    y.2.2.2 = x.2.2.1)

/-- The vertex number `p` of the path `l` of the system `side`, for `p ≤ 2 l + 2`: it runs
through the triangle `side` to the glued side and back through the other triangle. -/
def rawPath (n : ℕ) (side : Bool) (l p : ℕ) : RawVertex :=
  if p ≤ l + 1 then (side, p, n - l, l + 1 - p) else (!side, 2 * l + 2 - p, p - l - 1, n - l)

/-- The path vertices are vertices of the triangulation. -/
theorem rawPath_isValid {n : ℕ} (side : Bool) {l p : ℕ} (hl : l < n) (hp : p ≤ 2 * l + 2) :
    (rawPath n side l p).IsValid n := by
  unfold rawPath RawVertex.IsValid
  split <;> simp only <;> omega

variable {V : Type*} {n : ℕ} (g : RawVertex → V)

/-- Any vertex map with the identifications of the disc lays out the two systems as required. -/
theorem isHalfLayout_rawPath
    (hg : ∀ x y, x.IsValid n → y.IsValid n → g x = g y → x.IsGlued y) (side : Bool) :
    IsHalfLayout (fun l p => g (rawPath n side l p)) (fun l p => g (rawPath n (!side) l p)) n := by
  refine ⟨fun l p l' p' hl hp1 hp2 hl' hp' he => ?_, fun l p j p' hl hp1 hp2 hj hp' he => ?_⟩
  · have h := hg _ _ (rawPath_isValid side hl' hp') (rawPath_isValid side hl hp2) he
    unfold rawPath at h
    rcases h with h | h <;> split_ifs at h <;>
      simp_all [Prod.ext_iff] <;> omega
  · have h := hg _ _ (rawPath_isValid (!side) hj hp') (rawPath_isValid side hl hp2) he
    unfold rawPath at h
    rcases h with h | h <;> split_ifs at h <;>
      simp_all [Prod.ext_iff] <;> omega

variable [Fintype V] [DecidableEq V]

open Classical in
/-- The weight of a vertex: `-n` on the outer sides, `2` elsewhere. -/
noncomputable def vertexWeight (n : ℕ) (g : RawVertex → V) (x : V) : ℤ :=
  if ∃ y : RawVertex, y.IsValid n ∧ y.2.1 = 0 ∧ g y = x then -(n : ℤ) else 2

/-- The weight of a lattice vector. -/
noncomputable def latticeWeight (n : ℕ) (g : RawVertex → V) : (V → ℤ) →+ ℤ :=
  ∑ x, vertexWeight n g x • Pi.evalAddMonoidHom (fun _ : V => ℤ) x

omit [Fintype V] [DecidableEq V] in
/-- The weight of the image of a vertex depends only on whether it is on an outer side. -/
theorem vertexWeight_apply {g : RawVertex → V}
    (hg : ∀ x y, x.IsValid n → y.IsValid n → g x = g y → x.IsGlued y) {y : RawVertex}
    (hy : y.IsValid n) : vertexWeight n g (g y) = if y.2.1 = 0 then -(n : ℤ) else 2 := by
  unfold vertexWeight
  by_cases h : y.2.1 = 0
  · rw [if_pos h, if_pos ⟨y, hy, h, rfl⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨z, hz, hz0, he⟩
    rcases hg z y hz hy he with rfl | ⟨-, -, h', -⟩
    · exact h hz0
    · exact h (h'.trans hz0)

/-- The weight of the indicator of a vertex. -/
theorem latticeWeight_single (g : RawVertex → V) (x : V) :
    latticeWeight n g (Pi.single x 1) = vertexWeight n g x := by
  simp [latticeWeight, Pi.single_apply]

/-- The weight grows along the paths. -/
theorem latticeWeight_layoutExponent_lt {g : RawVertex → V}
    (hg : ∀ x y, x.IsValid n → y.IsValid n → g x = g y → x.IsGlued y) (side : Bool) {l : ℕ}
    (hl : l < n) {r r' : ℤ} (hr : r ∈ pathRange l) (hr' : r' ∈ pathRange l) (h : r < r') :
    latticeWeight n g (layoutExponent (fun l p => g (rawPath n side l p)) l r) <
      latticeWeight n g (layoutExponent (fun l p => g (rawPath n side l p)) l r') := by
  refine weight_layoutExponent_lt _ (fun l hl p hp1 hp2 => ?_) hl hr hr' h
  rw [latticeWeight_single, vertexWeight_apply hg (rawPath_isValid side hl (by omega)), if_neg]
  · norm_num
  · unfold rawPath
    split <;> simp only <;> omega

/-- The weight of a full path: two outer vertices and `2 l + 1` others. -/
theorem latticeWeight_layoutExponent_full {g : RawVertex → V}
    (hg : ∀ x y, x.IsValid n → y.IsValid n → g x = g y → x.IsGlued y) (side : Bool) {l : ℕ}
    (hl : l < n) :
    latticeWeight n g (layoutExponent (fun l p => g (rawPath n side l p)) l ((l + 1 : ℕ) : ℤ)) =
      2 * (2 * l + 1) - 2 * n := by
  have hw : ∀ p, p ≤ 2 * l + 2 → vertexWeight n g (g (rawPath n side l p)) =
      if p = 0 ∨ p = 2 * l + 2 then -(n : ℤ) else 2 := by
    intro p hp
    rw [vertexWeight_apply hg (rawPath_isValid side hl hp)]
    refine if_congr ?_ rfl rfl
    unfold rawPath
    split <;> simp only <;> omega
  rw [layoutExponent, map_sum, show (((l + 1 : ℕ) : ℤ) + l + 2).toNat = (2 * l + 2) + 1 by omega,
    Finset.sum_range_succ, Finset.sum_range_succ', latticeWeight_single, latticeWeight_single,
    hw _ le_rfl, hw 0 (by omega), if_pos (Or.inr rfl), if_pos (Or.inl rfl)]
  have hmid : ∀ p ∈ Finset.range (2 * l + 1),
      latticeWeight n g (Pi.single (g (rawPath n side l (p + 1))) 1) = 2 := by
    intro p hp
    rw [Finset.mem_range] at hp
    rw [latticeWeight_single, hw _ (by omega), if_neg (by omega)]
  rw [Finset.sum_congr rfl hmid, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

/-- The sums of paired full paths have weight zero. -/
theorem latticeWeight_endRelations {g : RawVertex → V}
    (hg : ∀ x y, x.IsValid n → y.IsValid n → g x = g y → x.IsGlued y) (side : Bool) {a : V → ℤ}
    (ha : a ∈ endRelations (layoutExponent fun l p => g (rawPath n side l p))
      (layoutExponent fun l p => g (rawPath n (!side) l p)) (Fin.revPerm : Equiv.Perm (Fin n))) :
    latticeWeight n g a = 0 := by
  refine (AddSubgroup.closure_le (latticeWeight n g).ker).2 ?_ ha
  rintro - ⟨l, rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, latticeWeight_layoutExponent_full hg _ l.isLt,
    latticeWeight_layoutExponent_full hg _ (Fin.revPerm l).isLt]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have := l.isLt
  omega

end QuantumGroup.ClusterRealisation
