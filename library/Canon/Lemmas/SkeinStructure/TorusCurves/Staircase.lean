/-
The staircase of the smoothed crossing of two curves of the torus.
-/
import Canon.Homfly.FramedSkeinAlgebra
import Canon.Lemmas.Homfly.FramedSkein.TorusPlacement
import Canon.Lemmas.Homfly.FramedSkein.StackedSlopes
import Canon.Lemmas.Skein.GridMoves
import Canon.Lemmas.Skein.TorusFrameCover

/-!
# The staircase and the curve of slope `x + y`

In the coordinates of a frame `x`, `y` of determinant `1` the smoothing of the crossing of the
curves of slopes `x` and `y` is the staircase band. Straightening the staircase and turning it
upright gives the vertical band over the curve of slope `x + y`.

## Main results

* `SkeinStructure.isBandFamily_staircase`: the staircase is a band family.
* `SkeinStructure.mk_staircase`: it is the vertical band over the curve of slope `x + y`.
-/

noncomputable section

namespace SkeinStructure

open scoped Manifold ContDiff
open Set Skein Homfly

variable {p q r w : ℤ} {l : ℝ}

/-- The staircase, straightened and turned upright for a time `u`, is a band family. -/
theorem isBandFamily_straightened (h : p * w - q * r = 1) (hl : 0 < l) (hl' : l ≤ 1 / 4) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun (i : Fin 1) (x : ℝ × ℝ) =>
      frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (w : ℝ))
        (![stairBand 1 l (1 - u) ((1 - u) * (l / 2)) u 0] i x) := by
  obtain ⟨hu0, hu1⟩ := hu
  refine (isLatticeCover_frameCover_int h).isBandFamily
    (isBandFamilyMod_stairBand (Or.inl rfl) hl hl' ?_ ?_ ?_)
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_of_nonneg (mul_nonneg (by linarith) (by linarith))]
    nlinarith
  · rcases eq_or_ne u 0 with rfl | hu'
    · exact Or.inl (by linarith)
    · exact Or.inr hu'

/-- The staircase is a band family. -/
theorem isBandFamily_staircase (h : p * w - q * r = 1) (hl : 0 < l) (hl' : l ≤ 1 / 4) :
    IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) fun (i : Fin 1) (x : ℝ × ℝ) =>
      frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (w : ℝ)) (![stairBand 1 l 1 (l / 2) 0 0] i x) := by
  simpa using isBandFamily_straightened h hl hl' (left_mem_Icc.2 zero_le_one)

/-- **The staircase is the curve of slope `x + y`.** In the skein it is the vertical band over
the curve of that slope. -/
theorem mk_staircase {R : Type*} [CommRing R] (a z δ : R) (h : p * w - q * r = 1) (hl : 0 < l)
    (hl' : l ≤ 1 / 4) (hsum : IsCoprime (p + r) (q + w)) :
    FramedSkein.mk (thickenedOrientation Surface.torusOrientation) a z δ
        (fun (i : Fin 1) (x : ℝ × ℝ) => frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (w : ℝ))
          (![stairBand 1 l 1 (l / 2) 0 0] i x))
        (isBandFamily_staircase h hl hl') =
      FramedSkein.mk (thickenedOrientation Surface.torusOrientation) a z δ
        (slopeBand (p + r) (q + w)) (isBandFamily_slopeBand hsum) := by
  refine FramedSkein.mk_congr _ a z δ (Quotient.sound (Relation.EqvGen.rel _ _
    ⟨fun u (i : Fin 1) (x : ℝ × ℝ) => frameCover ((p : ℝ), (q : ℝ)) ((r : ℝ), (w : ℝ))
        (![stairBand 1 l (1 - u) ((1 - u) * (l / 2)) u 0] i x),
      Equiv.refl _, fun _ => 1, fun i => ?_,
      fun u hu => isBandFamily_straightened h hl hl' hu, fun _ => abs_one, by simp,
      fun i s t => ?_⟩))
  · fin_cases i
    refine (isLatticeCover_frameCover_int h).1.comp ?_
    exact (contDiff_stairBand_family hl (by linarith) 1 (contDiff_const.sub contDiff_fst)
      ((contDiff_const.sub contDiff_fst).mul contDiff_const) contDiff_fst contDiff_const
      contDiff_snd).contMDiff
  · fin_cases i
    have hv : (1 : ℝ) • ((p : ℝ), (q : ℝ)) + (1 : ℝ) • ((r : ℝ), (w : ℝ)) =
        (((p + r : ℤ) : ℝ), ((q + w : ℤ) : ℝ)) := by simp
    simpa [stairBand, slopeBand] using frameCover_line hv s t

end SkeinStructure
