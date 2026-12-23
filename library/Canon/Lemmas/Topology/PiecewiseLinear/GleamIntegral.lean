/-
Gleams are half-integers.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# Gleams are half-integers

At the two ends of a loop round a singular point the pair of points is the same, so the product of
the two normal coordinates has turned by a whole number of turns.

* `Geometry.SimplicialComplex.exists_int_two_mul_index`: indices are half-integers.
* `Geometry.SimplicialComplex.RegionLineField.exists_int_two_mul_gleam`: so are gleams.
-/

noncomputable section

namespace Geometry.SimplicialComplex

open Set Topology Filter

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

theorem exists_int_two_mul_index {k : ℕ} {W : SimplicialComplex ℝ E} {ω : W.Orientation 4}
    {X : Set E} {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {P : (Fin k → ℝ) → ℝ → Sym2 E}
    {S : Finset (Fin k → ℝ)} {x : Fin k → ℝ} {c : ℝ} (h : HasIndexAt ω X C B f P S x c) :
    ∃ n : ℤ, (n : ℝ) = 2 * c := by
  obtain ⟨g, N, r, ⟨hg, -, -, -, -, -, hinj, -, -⟩, -, hr, -, -, hev⟩ := h
  obtain ⟨s, y, a, b, θ, -, -, -, hθ, ht⟩ := (hev r ⟨hr.1, le_rfl⟩).exists
  obtain ⟨y0N, f0, a0, b0, P0, z0, e0⟩ := ht 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨y1N, f1, a1, b1, P1, -, e1⟩ := ht 1 ⟨zero_le_one, le_rfl⟩
  have hy : y 0 = y 1 := hinj y0N y1N (by rw [f0, f1]; simp)
  have hprod : normalCoord (a 0) * normalCoord (b 0) = normalCoord (a 1) * normalCoord (b 1) := by
    rw [hy, P1] at P0
    rcases Sym2.eq_iff.1 P0 with ⟨p, q⟩ | ⟨p, q⟩
    · rw [hg.1 a1 a0 p, hg.1 b1 b0 q]
    · rw [hg.1 a1 b0 p, hg.1 b1 a0 q, mul_comm]
  rw [← hprod] at e1
  have hexp : Complex.exp ((θ 0 : ℂ) * Complex.I) = Complex.exp ((θ 1 : ℂ) * Complex.I) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z0)) (e0.symm.trans e1)
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 hexp.symm
  refine ⟨n, ?_⟩
  have him := congrArg Complex.im hn
  simp at him
  have hpi : 2 * Real.pi * ((n : ℝ) - 2 * c) = 0 := by linarith
  simpa [Real.pi_ne_zero, sub_eq_zero] using hpi

theorem RegionLineField.exists_int_two_mul_gleam {W : SimplicialComplex ℝ E}
    {ω : W.Orientation 4} {X D : Set E} (L : RegionLineField ω X D) :
    ∃ n : ℤ, (n : ℝ) = 2 * L.gleam := by
  classical
  have h : ∀ y ∈ L.singular, ∃ n : ℤ, (n : ℝ) = 2 * L.index y := fun y hy =>
    exists_int_two_mul_index (L.hasIndexAt y hy)
  refine ⟨∑ y ∈ L.singular, if hy : y ∈ L.singular then (h y hy).choose else 0, ?_⟩
  rw [RegionLineField.gleam, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun y hy => by rw [dif_pos hy]; exact (h y hy).choose_spec

end Geometry.SimplicialComplex
