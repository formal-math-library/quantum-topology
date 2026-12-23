/-
Systems of closed curves and arcs in standard position over a square of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.StandardGerm
import Canon.Lemmas.Skein.RelFibred.Collared

/-!
# Systems of closed curves and arcs in standard position

The skein relation of the value of relative links of a fibred three-manifold is proved for links
which, over a square of a fibre chart, are the standard crossing and its two standard
smoothings.  This file states what that means for systems of germs of bands along closed curves
and arcs; for closed band germs the notions are those of
`Canon.Lemmas.Skein.Fibred.StandardGerm`.

## Main definitions

* `Skein.RelFibred.IsCrossingGermOn o p e ψ ρ g per`: over the open square of half side `ρ` of
  the fibre chart `ψ` the system `g` is the standard crossing.
* `Skein.RelFibred.IsSmoothingGermOn p e ψ ρ C g per g' per'`: over the square the system `g'`
  is flat with the arcs `C` as centre lines, and away from the closed square of half side `5/2`
  it has the germs of the system `g`.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The system of germs `g`, closed or arcs according to the flags `per`, is a **standard
crossing** over the open square of half side `ρ` of the fibre chart `ψ`: near every parameter
of a centre line whose point lies over the square the germ is, in the chart, the upper or the
lower band of the standard crossing run through lengthwise at constant speed, and every point
of the two strands of the standard crossing over the square is a point of a centre line. -/
structure IsCrossingGermOn (o : Manifold.Orientation I M) (p : M → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (ρ : ℝ) {N : ℕ} (g : Fin N → ℝ × ℝ → M) (per : Fin N → Bool) : Prop where
  /-- The chart is a fibre chart. -/
  chart : IsFibreChart o p e ψ
  /-- Over the square the germ is a band of the standard crossing. -/
  strip : ∀ x, ∀ s ∈ window per x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < ρ → |q 1| < ρ →
    g x (s, 0) = ψ q →
    ∃ (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (a w ε : ℝ), (σ = overStrip ∨ σ = underStrip) ∧
      w ≠ 0 ∧ |ε| = 1 ∧ ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), g x r = ψ (σ (a + w * r.1, ε * r.2))
  /-- The upper strand over the square consists of points of the centre lines. -/
  over_mem : ∀ t : ℝ, |t| < ρ → ∃ x, ∃ s ∈ window per x, g x (s, 0) = ψ (overStrip (t, 0))
  /-- The lower strand over the square consists of points of the centre lines. -/
  under_mem : ∀ t : ℝ, |t| < ρ → ∃ x, ∃ s ∈ window per x, g x (s, 0) = ψ (underStrip (t, 0))

/-- The system of germs `g'` is a **standard smoothing** of the system `g` with arcs `C` over
the open square of half side `ρ` of the fibre chart `ψ` over `e`: the points of the centre
lines of `g'` over the square are the points of the arcs `C` read in the chart, the system `g'`
is not vertical there, and over the complement of the closed square of half side `5/2` the two
systems have the same germs. -/
structure IsSmoothingGermOn (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (ρ : ℝ) (C : Set (EuclideanSpace ℝ (Fin 3))) {N N' : ℕ}
    (g : Fin N → ℝ × ℝ → M) (per : Fin N → Bool) (g' : Fin N' → ℝ × ℝ → M)
    (per' : Fin N' → Bool) : Prop where
  /-- The points of the centre lines over the square lie on the arcs. -/
  arc : ∀ x, ∀ s ∈ window per' x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < ρ → |q 1| < ρ →
    g' x (s, 0) = ψ q → q ∈ C
  /-- The points of the arcs over the square are points of the centre lines. -/
  arc_mem : ∀ q ∈ C, |q 0| < ρ → |q 1| < ρ → ∃ x, ∃ s ∈ window per' x, g' x (s, 0) = ψ q
  /-- Over the square the system is not vertical. -/
  twist : ∀ x, ∀ s ∈ window per' x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < ρ → |q 1| < ρ →
    g' x (s, 0) = ψ q → twistDet p e g' x s ≠ 0
  /-- Away from the closed square of half side `5/2` the two systems have the same germs. -/
  sameGermsOver : SameGermsOver p (e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2})ᶜ g' per' g per

end Skein.RelFibred
