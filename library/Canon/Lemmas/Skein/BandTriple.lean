/-
A band chosen among three bands.
-/
import Canon.Skein.FramedLink
import Mathlib.Data.Fin.VecNotation

/-!
# A band chosen among three bands

If each of three bands is by itself a family of bands, so is the band with a given index among
them.  This lets a definition that picks one of three framed knots by an index give the proof
that its choice is a framed knot.

## Main results

* `Skein.IsBandFamily.fin_three`: the `i`-th of three bands is a family of bands.
-/

open scoped Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- If each of three bands is a family of bands, then so is the band of index `i` among them. -/
theorem IsBandFamily.fin_three {b₀ b₁ b₂ : ℝ × ℝ → M} (h₀ : IsBandFamily I fun _ : Fin 1 => b₀)
    (h₁ : IsBandFamily I fun _ : Fin 1 => b₁) (h₂ : IsBandFamily I fun _ : Fin 1 => b₂)
    (i : Fin 3) : IsBandFamily I fun _ : Fin 1 => ![b₀, b₁, b₂] i := by
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

end Skein
