/-
The shadows of the two diagonals of the once-punctured torus.
-/
import Canon.Lemmas.Skein.Punctured.Character
import Canon.Lemmas.Skein.Punctured.CornerArc
import Canon.Lemmas.Skein.Punctured.Diamond

/-!
# The two diagonals of the once-punctured torus

The lines `x + y = 1/2` and `y - x = 1/2` of the plane cover two simple closed curves of the
once-punctured torus.  The boundary of the diamond with corners `(± 1/2, 0)`, `(0, ± 1/2)` is a
fundamental piece of the two lines modulo the integer lattice: the two curves together are the
image of the diamond.

## Main results

* `Skein.Punctured.shadowSet_eq_proj_image_dia`: the shadow of cores over the two diagonals is
  the image of the diamond.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Punctured

/-! ### The covering and the lattice -/

/-- Two points of the plane which differ by a lattice vector have the same image under `proj`,
on the lattice as well. -/
theorem proj_eq_proj_of_sub_mem_lattice {p q : ℝ × ℝ} (h : p - q ∈ lattice) :
    proj p = proj q := by
  have he : pexp p = pexp q := Cover.pexp_eq_pexp_iff.2 h
  unfold proj
  by_cases hp : pexp p ∈ Surface.puncturedTorus
  · rw [dif_pos hp, dif_pos (he ▸ hp)]
    exact Subtype.ext he
  · rw [dif_neg hp, dif_neg (he ▸ hp)]

/-! ### The two diagonals -/

/-- The shadow of cores over the two diagonals is the image of the diamond. -/
theorem shadowSet_eq_proj_image_dia {c : Fin 2 → ℝ → Surface.puncturedTorus × ℝ}
    (h₀ : ∀ s : ℝ, (c 0 s).1 = proj (s, 1 / 2 - s))
    (h₁ : ∀ s : ℝ, (c 1 s).1 = proj (s, 1 / 2 + s)) :
    shadowSet c = proj '' dia := by
  ext y
  constructor
  · rintro ⟨i, s, rfl⟩
    obtain ⟨n, r, hr1, hr2, rfl⟩ : ∃ (n : ℤ) (r : ℝ), -(1 / 2) ≤ r ∧ r < 1 / 2 ∧ s = n + r :=
      ⟨⌊s + 1 / 2⌋, s - ⌊s + 1 / 2⌋, by linarith [Int.floor_le (s + 1 / 2)],
        by linarith [Int.lt_floor_add_one (s + 1 / 2)], by ring⟩
    fin_cases i
    · show (c 0 (n + r)).1 ∈ proj '' dia
      rw [h₀]
      rcases le_or_gt 0 r with h | h
      · refine ⟨(r, 1 / 2 - r), ?_, proj_eq_proj_of_sub_mem_lattice ?_⟩
        · show |r| + |1 / 2 - r| = 1 / 2
          rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]
          ring
        · have e : ((r, 1 / 2 - r) : ℝ × ℝ) - (n + r, 1 / 2 - (n + r)) =
              (((-n : ℤ) : ℝ), ((n : ℤ) : ℝ)) := by
            ext <;> simp
          rw [e]
          exact intCast_mem_lattice (-n, n)
      · refine ⟨(r, -(1 / 2) - r), ?_, proj_eq_proj_of_sub_mem_lattice ?_⟩
        · show |r| + |-(1 / 2) - r| = 1 / 2
          rw [abs_of_neg h, abs_of_nonpos (by linarith)]
          ring
        · have e : ((r, -(1 / 2) - r) : ℝ × ℝ) - (n + r, 1 / 2 - (n + r)) =
              (((-n : ℤ) : ℝ), ((n - 1 : ℤ) : ℝ)) := by
            ext
            · simp
            · simp only [Prod.snd_sub]
              push_cast
              ring
          rw [e]
          exact intCast_mem_lattice (-n, n - 1)
    · show (c 1 (n + r)).1 ∈ proj '' dia
      rw [h₁]
      rcases le_or_gt r 0 with h | h
      · refine ⟨(r, 1 / 2 + r), ?_, proj_eq_proj_of_sub_mem_lattice ?_⟩
        · show |r| + |1 / 2 + r| = 1 / 2
          rw [abs_of_nonpos h, abs_of_nonneg (by linarith)]
          ring
        · have e : ((r, 1 / 2 + r) : ℝ × ℝ) - (n + r, 1 / 2 + (n + r)) =
              (((-n : ℤ) : ℝ), ((-n : ℤ) : ℝ)) := by
            ext <;> simp
          rw [e]
          exact intCast_mem_lattice (-n, -n)
      · refine ⟨(r, r - 1 / 2), ?_, proj_eq_proj_of_sub_mem_lattice ?_⟩
        · show |r| + |r - 1 / 2| = 1 / 2
          rw [abs_of_pos h, abs_of_neg (by linarith)]
          ring
        · have e : ((r, r - 1 / 2) : ℝ × ℝ) - (n + r, 1 / 2 + (n + r)) =
              (((-n : ℤ) : ℝ), ((-n - 1 : ℤ) : ℝ)) := by
            ext
            · simp
            · simp only [Prod.snd_sub]
              push_cast
              ring
          rw [e]
          exact intCast_mem_lattice (-n, -n - 1)
  · rintro ⟨z, hz, rfl⟩
    have hz' : |z.1| + |z.2| = 1 / 2 := hz
    rcases le_total 0 z.1 with h1 | h1 <;> rcases le_total 0 z.2 with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2] at hz'
      refine ⟨0, z.1, ?_⟩
      rw [h₀]
      congr 1
      ext
      · rfl
      · show 1 / 2 - z.1 = z.2
        linarith
    · rw [abs_of_nonneg h1, abs_of_nonpos h2] at hz'
      refine ⟨1, z.1, ?_⟩
      rw [h₁]
      refine proj_eq_proj_of_sub_mem_lattice ?_
      have e : ((z.1, 1 / 2 + z.1) : ℝ × ℝ) - z = (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) := by
        ext
        · simp
        · simp only [Prod.snd_sub, Int.cast_one]
          linarith
      rw [e]
      exact intCast_mem_lattice (0, 1)
    · rw [abs_of_nonpos h1, abs_of_nonneg h2] at hz'
      refine ⟨1, z.1, ?_⟩
      rw [h₁]
      congr 1
      ext
      · rfl
      · show 1 / 2 + z.1 = z.2
        linarith
    · rw [abs_of_nonpos h1, abs_of_nonpos h2] at hz'
      refine ⟨0, z.1, ?_⟩
      rw [h₀]
      refine proj_eq_proj_of_sub_mem_lattice ?_
      have e : ((z.1, 1 / 2 - z.1) : ℝ × ℝ) - z = (((0 : ℤ) : ℝ), ((1 : ℤ) : ℝ)) := by
        ext
        · simp
        · simp only [Prod.snd_sub, Int.cast_one]
          linarith
      rw [e]
      exact intCast_mem_lattice (0, 1)

end Skein.Punctured
