/-
The braid relations of the simple reflections of the root lattice of a Cartan datum.
-/
import Canon.Lemmas.RootSystem.ReducedWord
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Braid relations of the simple reflections

For two indices `i ≠ j` of a Cartan datum with `a i j * a j i = 0, 1, 2, 3` the reflections
`s_i`, `s_j` of the root lattice satisfy the braid relation with `2, 3, 4, 6` factors on each
side: `CartanDatum.rootLatticeReflection_braid_two`, `_three`, `_four`, `_six`.

The proofs follow an element `μ + x α_i + y α_j` through the reflections:
`CartanDatum.rootLatticeReflection_add_single_left`,
`CartanDatum.rootLatticeReflection_add_single_right`.
-/

namespace QuantumGroup
namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- The reflection `s_i` on `μ + x α_i + y α_j`: the coefficient of `α_i` becomes
`-x - ⟨μ, α_i^∨⟩ - y a i j`. -/
theorem rootLatticeReflection_add_single_left (i j : I) (μ : I →₀ ℤ) (x y : ℤ) :
    C.rootLatticeReflection i (μ + Finsupp.single i x + Finsupp.single j y) =
      μ + Finsupp.single i (-x - C.simpleCoroot i μ - y * C.cartan i j) + Finsupp.single j y := by
  rw [rootLatticeReflection_apply, map_add, map_add, simpleCoroot_single, simpleCoroot_single,
    C.cartan_diag,
    show -x - C.simpleCoroot i μ - y * C.cartan i j =
      x - (C.simpleCoroot i μ + x * 2 + y * C.cartan i j) by ring, Finsupp.single_sub]
  abel

/-- The reflection `s_j` on `μ + x α_i + y α_j`: the coefficient of `α_j` becomes
`-y - ⟨μ, α_j^∨⟩ - x a j i`. -/
theorem rootLatticeReflection_add_single_right (i j : I) (μ : I →₀ ℤ) (x y : ℤ) :
    C.rootLatticeReflection j (μ + Finsupp.single i x + Finsupp.single j y) =
      μ + Finsupp.single i x + Finsupp.single j (-y - C.simpleCoroot j μ - x * C.cartan j i) := by
  rw [rootLatticeReflection_apply, map_add, map_add, simpleCoroot_single, simpleCoroot_single,
    C.cartan_diag,
    show -y - C.simpleCoroot j μ - x * C.cartan j i =
      y - (C.simpleCoroot j μ + x * C.cartan j i + y * 2) by ring, Finsupp.single_sub]
  abel

/-- If `a i j = 0` then `a j i = 0`. -/
theorem cartan_eq_zero_symm {i j : I} (h : C.cartan i j = 0) : C.cartan j i = 0 := by
  have h1 := C.symm i j
  rw [h, mul_zero] at h1
  have h2 : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
  rcases mul_eq_zero.mp h1.symm with h3 | h3
  · exact absurd h3 h2.ne'
  · exact h3

/-- The braid relation `s_i s_j = s_j s_i` when `a i j = 0`. -/
theorem rootLatticeReflection_braid_two {i j : I} (h : C.cartan i j = 0) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection j μ) =
      C.rootLatticeReflection j (C.rootLatticeReflection i μ) := by
  have h' := C.cartan_eq_zero_symm h
  have key : ∀ x y : ℤ,
      C.rootLatticeReflection i (C.rootLatticeReflection j
        (μ + Finsupp.single i x + Finsupp.single j y)) =
      C.rootLatticeReflection j (C.rootLatticeReflection i
        (μ + Finsupp.single i x + Finsupp.single j y)) := by
    intro x y
    simp only [rootLatticeReflection_add_single_left, rootLatticeReflection_add_single_right, h,
      h']
    ring_nf
  simpa using key 0 0

/-- Two off-diagonal entries `a i j`, `a j i` with a non-zero product `n` are negative, and
`a i j` is at least `-n`. -/
theorem cartan_bounds_of_mul_eq {i j : I} (hij : i ≠ j) {n : ℤ} (hn : n ≠ 0)
    (h : C.cartan i j * C.cartan j i = n) :
    -n ≤ C.cartan i j ∧ C.cartan i j ≤ -1 ∧ C.cartan j i ≤ -1 := by
  have h1 := C.cartan_nonpos i j hij
  have h2 := C.cartan_nonpos j i hij.symm
  have h3 : C.cartan i j ≠ 0 := fun h0 => hn (by rw [← h, h0, zero_mul])
  have h4 : C.cartan j i ≠ 0 := fun h0 => hn (by rw [← h, h0, mul_zero])
  have h5 : C.cartan j i ≤ -1 := by omega
  refine ⟨?_, by omega, h5⟩
  nlinarith [mul_le_mul_of_nonpos_left h5 h1]

/-- The braid relation `s_i s_j s_i = s_j s_i s_j` when `a i j * a j i = 1`. -/
theorem rootLatticeReflection_braid_three {i j : I} (hij : i ≠ j)
    (h : C.cartan i j * C.cartan j i = 1) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection j (C.rootLatticeReflection i μ)) =
      C.rootLatticeReflection j (C.rootLatticeReflection i (C.rootLatticeReflection j μ)) := by
  obtain ⟨h1, h2, h3⟩ := C.cartan_bounds_of_mul_eq hij one_ne_zero h
  have ha : C.cartan i j = -1 := by omega
  have hb : C.cartan j i = -1 := by rw [ha] at h; omega
  have key : ∀ x y : ℤ,
      C.rootLatticeReflection i (C.rootLatticeReflection j (C.rootLatticeReflection i
        (μ + Finsupp.single i x + Finsupp.single j y))) =
      C.rootLatticeReflection j (C.rootLatticeReflection i (C.rootLatticeReflection j
        (μ + Finsupp.single i x + Finsupp.single j y))) := by
    intro x y
    simp only [rootLatticeReflection_add_single_left, rootLatticeReflection_add_single_right, ha,
      hb]
    ring_nf
  simpa using key 0 0

/-- The braid relation `s_i s_j s_i s_j = s_j s_i s_j s_i` when `a i j * a j i = 2`. -/
theorem rootLatticeReflection_braid_four {i j : I} (hij : i ≠ j)
    (h : C.cartan i j * C.cartan j i = 2) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection j (C.rootLatticeReflection i
        (C.rootLatticeReflection j μ))) =
      C.rootLatticeReflection j (C.rootLatticeReflection i (C.rootLatticeReflection j
        (C.rootLatticeReflection i μ))) := by
  obtain ⟨h1, h2, h3⟩ := C.cartan_bounds_of_mul_eq hij two_ne_zero h
  have hab : (C.cartan i j = -1 ∧ C.cartan j i = -2) ∨ (C.cartan i j = -2 ∧ C.cartan j i = -1) := by
    have h4 : C.cartan i j = -1 ∨ C.cartan i j = -2 := by omega
    rcases h4 with h4 | h4
    · exact Or.inl ⟨h4, by rw [h4] at h; omega⟩
    · exact Or.inr ⟨h4, by rw [h4] at h; omega⟩
  have key : ∀ x y : ℤ,
      C.rootLatticeReflection i (C.rootLatticeReflection j (C.rootLatticeReflection i
        (C.rootLatticeReflection j (μ + Finsupp.single i x + Finsupp.single j y)))) =
      C.rootLatticeReflection j (C.rootLatticeReflection i (C.rootLatticeReflection j
        (C.rootLatticeReflection i (μ + Finsupp.single i x + Finsupp.single j y)))) := by
    intro x y
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    · simp only [rootLatticeReflection_add_single_left, rootLatticeReflection_add_single_right,
        ha, hb]
      ring_nf
  simpa using key 0 0

/-- The braid relation `s_i s_j s_i s_j s_i s_j = s_j s_i s_j s_i s_j s_i` when
`a i j * a j i = 3`. -/
theorem rootLatticeReflection_braid_six {i j : I} (hij : i ≠ j)
    (h : C.cartan i j * C.cartan j i = 3) (μ : I →₀ ℤ) :
    C.rootLatticeReflection i (C.rootLatticeReflection j (C.rootLatticeReflection i
        (C.rootLatticeReflection j (C.rootLatticeReflection i
          (C.rootLatticeReflection j μ))))) =
      C.rootLatticeReflection j (C.rootLatticeReflection i (C.rootLatticeReflection j
        (C.rootLatticeReflection i (C.rootLatticeReflection j
          (C.rootLatticeReflection i μ))))) := by
  obtain ⟨h1, h2, h3⟩ := C.cartan_bounds_of_mul_eq hij three_ne_zero h
  have hab : (C.cartan i j = -1 ∧ C.cartan j i = -3) ∨ (C.cartan i j = -3 ∧ C.cartan j i = -1) := by
    have h4 : C.cartan i j = -1 ∨ C.cartan i j = -2 ∨ C.cartan i j = -3 := by omega
    rcases h4 with h4 | h4 | h4
    · exact Or.inl ⟨h4, by rw [h4] at h; omega⟩
    · rw [h4] at h
      omega
    · exact Or.inr ⟨h4, by rw [h4] at h; omega⟩
  have key : ∀ x y : ℤ,
      C.rootLatticeReflection i (C.rootLatticeReflection j (C.rootLatticeReflection i
        (C.rootLatticeReflection j (C.rootLatticeReflection i (C.rootLatticeReflection j
          (μ + Finsupp.single i x + Finsupp.single j y)))))) =
      C.rootLatticeReflection j (C.rootLatticeReflection i (C.rootLatticeReflection j
        (C.rootLatticeReflection i (C.rootLatticeReflection j (C.rootLatticeReflection i
          (μ + Finsupp.single i x + Finsupp.single j y)))))) := by
    intro x y
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    · simp only [rootLatticeReflection_add_single_left, rootLatticeReflection_add_single_right,
        ha, hb]
      ring_nf
  simpa using key 0 0

end CartanDatum
end QuantumGroup
