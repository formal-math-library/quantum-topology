/-
Windows of a family of bands: fibre charts in which a band is a sloped strip.
-/
import Canon.Lemmas.Skein.Fibred.Basic
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Bump

/-!
# Windows of a family of bands

A *window* of a family of bands `b` in a three-manifold fibred over a surface is a fibre chart
`ψ` together with a parameter `s₀` of one core and a scale `a > 0` such that, in the chart, the
band is the sloped strip
`b i (s₀ + a t, a r) = ψ (t, τ r, t)` for `|t| < 2`, `|r| < 2`, with `τ = ±1`:
the shadow of the band is the coordinate strip and the height along the core is the first
coordinate.  A system of windows consists of windows over pairwise disjoint squares of the
surface, each of which meets the shadows of the cores in the arc of its window only.  Kinks are
put into the cores inside windows.

## Main definitions

* `Skein.FramedKink.Window`: the data of a window.
* `Skein.FramedKink.IsWindowSystem`: a family of windows of a family of bands.
* `Skein.FramedKink.kinkBand`: the points, in the chart of a window, of the band with a kink of
  sign `h` and size `u` in its core and the framing which is the horizontal normal at `u = 1`.
* `Skein.FramedKink.IsKinkFamily`: a smooth family of self-maps of the manifold which puts
  kinks of given signs into the windows of a system.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.FramedKink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {n : ℕ}

/-- The data of a window of a family of `n` bands in `M` over the surface `F`: the number of
the band, the parameter of its core at the middle of the window, the scale of the window, the
side `±1` of the band in the chart, a chart of the surface and a chart of `M` over it. -/
structure Window (n : ℕ) (M F : Type*) [TopologicalSpace F] where
  /-- The number of the band in whose core the window lies. -/
  comp : Fin n
  /-- The parameter of the core at the middle of the window. -/
  mid : ℝ
  /-- The scale: the window consists of the parameters `mid + scale * t` with `|t| < 2`. -/
  scale : ℝ
  /-- The side of the band in the chart, `1` or `-1`. -/
  side : ℝ
  /-- The chart of the surface. -/
  base : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))
  /-- The chart of the three-manifold over the chart of the surface. -/
  chart : EuclideanSpace ℝ (Fin 3) → M

/-- The windows `win w` form a system of windows of the family of bands `b`: every chart is a
fibre chart of `p`; the scales are positive and the sides are `±1`; every window lies inside
`(0, 2π)`; in the chart the band is the sloped strip,
`b i (s₀ + a t, a r) = ψ (t, τ r, t)` for `|t| < 2` and `|r| < 2`; the only points of the cores
over the open square `|x| < 2`, `|y| < 2` of the chart are those of the window; and the squares
of different windows are disjoint in the surface. -/
structure IsWindowSystem (o : Manifold.Orientation I M) (p : M → F) (b : Fin n → ℝ × ℝ → M)
    {W : Type*} (win : W → Window n M F) : Prop where
  /-- The charts are fibre charts. -/
  isFibreChart : ∀ w, Fibred.IsFibreChart o p (win w).base (win w).chart
  /-- The scales are positive. -/
  scale_pos : ∀ w, 0 < (win w).scale
  /-- The sides are `1` or `-1`. -/
  side_eq : ∀ w, (win w).side = 1 ∨ (win w).side = -1
  /-- The windows lie inside `(0, 2π)`. -/
  pos_lt : ∀ w, 0 < (win w).mid - 2 * (win w).scale ∧
    (win w).mid + 2 * (win w).scale < 2 * Real.pi
  /-- In the chart the band is the sloped strip. -/
  band_eq : ∀ w t r, |t| < 2 → |r| < 2 →
    b (win w).comp ((win w).mid + (win w).scale * t, (win w).scale * r) =
      (win w).chart !₂[t, (win w).side * r, t]
  /-- Over the square of the chart the cores consist of the arc of the window only. -/
  column : ∀ w j s q, |q 0| < 2 → |q 1| < 2 → p (b j (s, 0)) = p ((win w).chart q) →
    j = (win w).comp ∧ ∃ m : ℤ, |s - (win w).mid - m * (2 * Real.pi)| < 2 * (win w).scale
  /-- The squares of different windows are disjoint in the surface. -/
  disjoint : ∀ w w', w ≠ w' → ∀ q q', |q 0| < 2 → |q 1| < 2 → |q' 0| < 2 → |q' 1| < 2 →
    p ((win w).chart q) ≠ p ((win w').chart q')

/-- The point, in the chart of a window with side `τ`, of the band with a kink of sign `h` and
size `u` at the parameters `(t, r)`: the core `r = 0` is the sloped line with the plane kink
`(t - 2 u t β(t), u h β(t))` of size `u` inserted, the height is `t`, and the framing is the
horizontal normal `τ (-h β'(t), 1 - 2 β(t) - 2 t β'(t))` of the kink of size `1`. -/
def kinkBand (h u τ t r : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t - 2 * u * t * bump t - τ * r * h * deriv bump t,
    u * h * bump t + τ * r * (1 - 2 * bump t - 2 * t * deriv bump t), t]

/-- Outside the support `|t| ≤ 1` of the kink the band is the sloped strip. -/
theorem kinkBand_of_one_le_abs (h u τ : ℝ) {t : ℝ} (ht : 1 ≤ |t|) (r : ℝ) :
    kinkBand h u τ t r = !₂[t, τ * r, t] := by
  simp [kinkBand, bump_of_one_le_abs ht, deriv_bump_of_one_le_abs ht]

/-- The core of the band with a kink of size `1`. -/
theorem kinkBand_one_zero (h τ t : ℝ) : kinkBand h 1 τ t 0 = !₂[kinkX t, h * bump t, t] := by
  simp [kinkBand, kinkX]

/-- The core of the band with a kink of size `0` is the sloped line. -/
theorem kinkBand_zero_zero (h τ t : ℝ) : kinkBand h 0 τ t 0 = !₂[t, 0, t] := by
  simp [kinkBand]

variable (I) in
/-- The self-maps `Ξ u` of `M` put kinks of the signs `h w` and of the size `u` into the windows
`win w` of the bands `b`: the family is smooth in `u` and the point together; for `u ∈ [0, 1]`
the maps `Ξ u ∘ b i` are a germ of a family of bands along its cores; in the chart of every
window the band `Ξ u ∘ b i` is the kinked band `Skein.FramedKink.kinkBand` near the core; and
at the parameters of the cores outside the windows the bands are unchanged near the core. -/
structure IsKinkFamily [T2Space M] (b : Fin n → ℝ × ℝ → M) {W : Type*} (win : W → Window n M F)
    (h : W → ℤ) (Ξ : ℝ → M → M) : Prop where
  /-- The family is smooth in the parameter and the point together. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Ξ z.1 z.2)
  /-- The images of the bands are germs of bands. -/
  isTwistedBandGerm : ∀ u ∈ Set.Icc (0 : ℝ) 1, IsTwistedBandGerm I fun i q => Ξ u (b i q)
  /-- In the windows the images of the bands are the kinked bands. -/
  apply_window : ∀ u w t r, |t| < 2 → |r| ≤ 1 / 2 →
    Ξ u (b (win w).comp ((win w).mid + (win w).scale * t, (win w).scale * r)) =
      (win w).chart (kinkBand (h w) u (win w).side t r)
  /-- Outside the windows the bands are unchanged near the cores. -/
  eventually_eq : ∀ u j s, (∀ w, (win w).comp = j → ∀ m : ℤ,
      2 ≤ |(s - (win w).mid - m * (2 * Real.pi)) / (win w).scale|) →
    ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), Ξ u (b j q) = b j q

end Skein.FramedKink
