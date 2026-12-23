/-
The slide of two strands ending on the boundary to the crossed strands.
-/
import Canon.Lemmas.Skein.Cut.CrossChart
import Canon.Lemmas.Skein.Cut.EndSlide

/-!
# Two strands ending on the boundary slide to the crossed strands

A stated tangle which, in a chart at the boundary, is the two strands `Skein.endStrandsNeg`,
whose ends are in negative order, is isotopic to one which is the two crossed strands
`Skein.crossStrands` there, whose ends are in positive order: the two ends slide along the
boundary past each other.

## Main statements

* `Skein.crossUpperY_eq_zero_iff`, `Skein.abs_crossUpperY_le_one`: the plan of the upper strand.
* `Skein.KRel.exists_isotopicB_crossStrands`: the slide, as an isotopy of stated tangles.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein

/-! ### The plan and the heights of the crossed strands -/

/-- The second coordinate of the chart vanishes on the axis `s = 0`. -/
theorem twistCoord_zero (d : ℝ) : twistCoord d 0 = 0 := by
  simp [twistCoord]

/-- The plan of the upper strand is smooth. -/
theorem contDiff_crossUpperY : ContDiff ℝ ∞ crossUpperY := by
  have h : ContDiff ℝ ∞ fun x : ℝ => (!₂[0, 16 * x - 22] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · exact contDiff_const
    · exact (contDiff_const.mul contDiff_id).sub contDiff_const
  have h2 : ContDiff ℝ ∞ ((fun q : EuclideanSpace ℝ (Fin 2) =>
      twistCoord (q 1 - q 0) (q 0 + q 1)) ∘ fun x : ℝ => !₂[0, 16 * x - 22]) :=
    contDiff_twistCoord.comp h
  have he : crossUpperY = (fun q : EuclideanSpace ℝ (Fin 2) =>
      twistCoord (q 1 - q 0) (q 0 + q 1)) ∘ fun x : ℝ => !₂[0, 16 * x - 22] := by
    funext x
    simp [crossUpperY]
  rw [he]
  exact h2

/-- The plan of the upper strand stays between the lines `x₁ = -1` and `x₁ = 1`. -/
theorem abs_crossUpperY_le_one (x : ℝ) : |crossUpperY x| ≤ 1 := by
  have h := abs_le.1 (abs_le_smoothAbs (16 * x - 22))
  rw [crossUpperY, abs_le]
  constructor
  · rw [← twistCoord_smoothAbs (16 * x - 22), ← twistCoord_neg]
    exact (strictMono_twistCoord _).monotone h.1
  · rw [← twistCoord_smoothAbs (16 * x - 22)]
    exact (strictMono_twistCoord _).monotone h.2

/-- The plan of the upper strand is on the negative side exactly where `x₀ ≤ 11/8`. -/
theorem crossUpperY_nonpos_iff {x : ℝ} : crossUpperY x ≤ 0 ↔ x ≤ 11 / 8 := by
  rw [crossUpperY, ← twistCoord_zero (16 * x - 22), (strictMono_twistCoord _).le_iff_le]
  constructor <;> intro h <;> linarith

/-- The plan of the upper strand crosses the line `x₁ = 0` exactly at `x₀ = 11/8`. -/
theorem crossUpperY_eq_zero_iff {x : ℝ} : crossUpperY x = 0 ↔ x = 11 / 8 := by
  rw [crossUpperY, ← twistCoord_zero (16 * x - 22), (strictMono_twistCoord _).injective.eq_iff]
  constructor <;> intro h <;> linarith

namespace KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ} {L : Type}

/-- **The slide to the crossed strands.**  A stated tangle which is `endStrandsNeg` in the
half-ball of a chart at the boundary is isotopic to one which is `crossStrands` there and the
same tangle outside, with the labels of the two ends carried along (the higher end keeps its
label), and with a parametrisation in which the two crossed strands are end windows, run
through at the speed `20` with the vertical transversals upwards. -/
theorem exists_isotopicB_crossStrands [T2Space S] (hψ : IsOrientedHalfDisc o ψ)
    (hf : IsHeightChange f) {T : StatedTangle I (I.boundary S) L}
    (hT : T.1.1 ∩ Prod.map ψ f '' standardHalfBall =
      Prod.map ψ f '' (endStrandsNeg ∩ standardHalfBall)) :
    ∃ TX : StatedTangle I (I.boundary S) L, T.IsotopicB TX ∧
      TX.1.1 ∩ Prod.map ψ f '' standardHalfBall =
        Prod.map ψ f '' (crossStrands ∩ standardHalfBall) ∧
      TX.1.1 \ Prod.map ψ f '' standardHalfBall = T.1.1 \ Prod.map ψ f '' standardHalfBall ∧
      (∀ (E : L → Set (S × ℝ)) (μ ν : L),
        (∀ l, Disjoint (E l) (Prod.map ψ f '' standardHalfBall)) →
        T.1.2 = addEnds E (Prod.map ψ f '' turnEndUpper 1) (Prod.map ψ f '' turnEndLower 1)
          μ ν →
        TX.1.2 = addEnds E (Prod.map ψ f '' upperEnd) (Prod.map ψ f '' lowerEnd) μ ν) ∧
      ∃ (n m : ℕ) (c : Fin n → ℝ × ℝ → S × ℝ) (a : Fin m → ℝ × ℝ → S × ℝ)
        (σ : Fin m → Bool → L) (h : IsTangleParam I (I.boundary S) c a) (j : Fin 2 → Fin m)
        (e : Fin 2 → Bool), TX = StatedTangle.ofParam h σ ∧
        (∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, a (j 0) (fromEnd (e 0) τ, s) =
          halfChart ψ f ((20 * τ, crossUpperY (20 * τ)), crossUpperZ (20 * τ) + s / 4)) ∧
        ∀ τ ∈ Icc (0 : ℝ) (1 / 8), ∀ s ∈ Icc (-1 : ℝ) 1, a (j 1) (fromEnd (e 1) τ, s) =
          halfChart ψ f ((20 * τ, crossLowerY (20 * τ)), crossLowerZ (20 * τ) + s / 4) := by
  have hk : ContDiff ℝ ∞ fun x : ℝ => hill (16 * x - 22) :=
    contDiff_hill.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hfar : ∀ x : ℝ, 2 ≤ x → hill (16 * x - 22) = 0 := fun x hx =>
    hill_of_one_le (by rw [abs_of_nonneg (by linarith)]; linarith)
  obtain ⟨TX, hiso, hin, hout, hst, n, m, c, a, σ, h, j, e, hTX, hwin⟩ :=
    exists_isotopicB_slideStrands hψ hf contDiff_crossUpperY hk
      (twistCoord_self_of_le_neg (by norm_num)) (fun x _ => abs_crossUpperY_le_one x)
      (fun x hx => twistCoord_self_of_le (by linarith))
      (fun x _ hx => (crossUpperY_nonpos_iff.1 hx).trans (by norm_num))
      (hill_of_one_le (by norm_num)) (fun x _ => by
        rw [abs_of_nonneg (hill_nonneg _)]
        exact hill_le_one _) hfar
      (fun x _ hx => by
        rw [crossUpperY_eq_zero_iff.1 hx]
        norm_num [hill_zero, Real.smoothTransition.zero_of_nonpos])
      hT
  refine ⟨TX, hiso, hin, hout, hst, n, m, c, a, σ, h, j, e, hTX,
    fun τ hτ s hs => (hwin τ hτ s hs).1, fun τ hτ s hs => (hwin τ hτ s hs).2⟩

end KRel

end Skein
