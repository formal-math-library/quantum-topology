/-
Flat sections with weaker bounds.
-/
import Canon.Lemmas.SeibergWitten.VortexPosition.FlatTube

/-!
# Flat sections with weaker bounds

The bounds of a flat section can be replaced by larger ones.
-/

namespace SeibergWitten.VortexPosition

/-- Nearly holomorphic sections with larger constants. -/
theorem IsFlatSection.mono {K K' r η η' d : ℝ} {m : ℕ} {D : Set ℂ} {w : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} (h : IsFlatSection K r η d m D w A) (hr : 0 ≤ r) (hK : K ≤ K')
    (hη : η ≤ η') : IsFlatSection K' r η' d m D w A where
  __ := h
  norm_sub_le p hp x := (h.norm_sub_le p hp x).trans (by gcongr)
  abs_curvature_le p hp x y := (h.abs_curvature_le p hp x y).trans (by gcongr)
  curvature_le p hp x := (h.curvature_le p hp x).trans (by gcongr)
  abs_curvature_sub_le p hp x y := (h.abs_curvature_sub_le p hp x y).trans (by gcongr)
  norm_covariantDeriv_le p hp hd x := (h.norm_covariantDeriv_le p hp hd x).trans (by gcongr)

end SeibergWitten.VortexPosition
