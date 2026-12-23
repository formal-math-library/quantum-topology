/-
Skein triples with their data named: the ball, the bands of the crossing and their speeds.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.Crossing

/-!
# Skein triples with named data

`Skein.IsSkeinTriple o L₊ L₀ L∞` asserts the existence of an oriented coordinate ball, of a
family of bands of `L₊` and of two of its bands which run through the ball as the two bands of
the standard crossing.  The structure `Skein.KCF.IsSkeinTripleAt` names these data, so that one
can say whether the two bands of the crossing are different bands of the family or the same
band, and in which senses the band runs through the two strands.

## Main definitions and results

* `Skein.KCF.IsSkeinTripleAt`: a skein triple at the ball `φ`, for the bands `b` of `L₊`, with
  the upper band of the crossing the piece `(t₁ + c₁ t, e₁ s)` of the band `i₁` and the lower
  band the piece `(t₂ + c₂ t, e₂ s)` of the band `i₂`.
* `Skein.KCF.isSkeinTriple_iff_exists`: a skein triple is a skein triple at some data.
* `Skein.KCF.IsSkeinTripleAt.isCrossing`, `Skein.KCF.IsSkeinTripleAt.coe_zero`,
  `Skein.KCF.IsSkeinTripleAt.coe_infty`: the crossing of `Skein.KCF.IsCrossing` and the sets swept
  out by the two smoothings.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A skein triple with its data named: the oriented coordinate ball `φ`, a family of bands `b`
of `L₊`, the band `i₁` which contains the upper band of the standard crossing as the lengthwise
piece `(t, s) ↦ b i₁ (t₁ + c₁ t, e₁ s)` and the band `i₂` which contains the lower band as the
piece `(t, s) ↦ b i₂ (t₂ + c₂ t, e₂ s)`.  The framed links `L₊`, `L₀`, `L∞` coincide outside the
image of the standard ball, and inside it they are the images of the standard crossing, of its
`0`-smoothing and of its `∞`-smoothing. -/
structure IsSkeinTripleAt (o : Manifold.Orientation I M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    {n : ℕ} (b : Fin n → ℝ × ℝ → M) (i₁ i₂ : Fin n) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ)
    (Lp L0 Li : FramedLink I M) : Prop where
  /-- The map `φ` parametrises an oriented coordinate ball. -/
  ball : IsOrientedBall o φ
  /-- The maps `b` form a family of bands. -/
  bands : IsBandFamily I b
  /-- The bands sweep out `L₊`. -/
  coe_eq : (Lp : Set M) = bandSet b
  /-- The upper piece is run through at a nonzero speed. -/
  speed_over : c₁ ≠ 0
  /-- The transverse sign of the upper piece. -/
  side_over : |e₁| = 1
  /-- The upper band of the standard crossing is a lengthwise piece of the band `i₁`. -/
  over : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b i₁ (t₁ + c₁ * t, e₁ * s) = φ (overStrip (t, s))
  /-- The lower piece is run through at a nonzero speed. -/
  speed_under : c₂ ≠ 0
  /-- The transverse sign of the lower piece. -/
  side_under : |e₂| = 1
  /-- The lower band of the standard crossing is a lengthwise piece of the band `i₂`. -/
  under : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b i₂ (t₂ + c₂ * t, e₂ * s) = φ (underStrip (t, s))
  /-- In the ball `L₊` is the standard crossing. -/
  inter_crossing : (Lp : Set M) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)
  /-- In the ball `L₀` is the standard `0`-smoothing. -/
  inter_zero : (L0 : Set M) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall)
  /-- In the ball `L∞` is the standard `∞`-smoothing. -/
  inter_infty : (Li : Set M) ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall)
  /-- Outside the ball `L₊` and `L₀` coincide. -/
  diff_zero : (Lp : Set M) \ φ '' standardBall = (L0 : Set M) \ φ '' standardBall
  /-- Outside the ball `L₊` and `L∞` coincide. -/
  diff_infty : (Lp : Set M) \ φ '' standardBall = (Li : Set M) \ φ '' standardBall

variable {o : Manifold.Orientation I M} {Lp L0 Li : FramedLink I M}

/-- A skein triple is a skein triple at some ball, family of bands and pieces of two bands. -/
theorem isSkeinTriple_iff_exists :
    IsSkeinTriple o Lp L0 Li ↔
      ∃ (φ : EuclideanSpace ℝ (Fin 3) → M) (n : ℕ) (b : Fin n → ℝ × ℝ → M) (i₁ i₂ : Fin n)
        (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ), IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li := by
  constructor
  · rintro ⟨φ, hφ, ⟨n, b, hb, hLp, ⟨i₁, t₁, c₁, e₁, hc₁, he₁, hover⟩,
      ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hunder⟩⟩, hP, h0, hi, hout0, houti⟩
    exact ⟨φ, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂,
      ⟨hφ, hb, hLp, hc₁, he₁, hover, hc₂, he₂, hunder, hP, h0, hi, hout0, houti⟩⟩
  · rintro ⟨φ, n, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, h⟩
    exact ⟨φ, h.ball, ⟨n, b, h.bands, h.coe_eq, ⟨i₁, t₁, c₁, e₁, h.speed_over, h.side_over, h.over⟩,
      ⟨i₂, t₂, c₂, e₂, h.speed_under, h.side_under, h.under⟩⟩, h.inter_crossing, h.inter_zero,
      h.inter_infty, h.diff_zero, h.diff_infty⟩

variable {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n}
  {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ}

/-- The crossing of a skein triple with named data. -/
theorem IsSkeinTripleAt.isCrossing (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    IsCrossing o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ :=
  ⟨h.ball, h.bands, h.speed_over, h.speed_under, h.side_over, h.side_under, h.over, h.under,
    by rw [← h.coe_eq]; exact h.inter_crossing⟩

/-- The `0`-smoothing of a skein triple with named data sweeps out the smoothing set of its
crossing. -/
theorem IsSkeinTripleAt.coe_zero (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    (L0 : Set M) = smoothingSet φ b zeroSmoothing := by
  rw [smoothingSet, ← h.coe_eq, h.diff_zero, ← h.inter_zero]
  exact (Set.sdiff_union_inter _ _).symm

/-- The `∞`-smoothing of a skein triple with named data sweeps out the smoothing set of its
crossing. -/
theorem IsSkeinTripleAt.coe_infty (h : IsSkeinTripleAt o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ Lp L0 Li) :
    (Li : Set M) = smoothingSet φ b inftySmoothing := by
  rw [smoothingSet, ← h.coe_eq, h.diff_infty, ← h.inter_infty]
  exact (Set.sdiff_union_inter _ _).symm

end Skein.KCF
