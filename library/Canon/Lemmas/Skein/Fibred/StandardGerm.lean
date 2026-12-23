/-
Band germs in standard position over a square of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.Shadow
import Canon.Lemmas.Skein.TrivialKnot

/-!
# Band germs in standard position

The skein relation and the relation of the trivial component are proved for links whose bands
are, over a square of a fibre chart of a fibred manifold, the standard pictures of the skein
module.  This file states what that means for band germs.

## Main definitions

* `Skein.Fibred.IsCrossingGerm o p e ψ ρ g`: over the open square of half side `ρ` of the fibre
  chart `ψ` the band germ `g` is the standard crossing.
* `Skein.Fibred.IsSmoothingGerm p e ψ ρ C g g'`: over the square the band germ `g'` is a flat
  band germ with the arcs `C` as cores, and away from the square of half side `5/2` it is the
  band germ `g`.
* `Skein.Fibred.IsLoopGerm o p e ψ ρ g a`: over the square the map `a` is the standard flat
  annulus and the band germ `g` has no point.

## Main results

* `Skein.Fibred.isCompact_plane_closedBox`: closed squares of the plane are compact.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

/-- The closed square of half side `r` about the origin of the plane is compact. -/
theorem isCompact_plane_closedBox (r : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ r ∧ |x 1| ≤ r} := by
  have h : {x : EuclideanSpace ℝ (Fin 2) | |x 0| ≤ r ∧ |x 1| ≤ r} =
      (EuclideanSpace.equiv (Fin 2) ℝ) ⁻¹' (Set.pi univ fun _ => Icc (-r) r) := by
    ext x
    constructor
    · intro hx k _
      fin_cases k
      · exact abs_le.mp hx.1
      · exact abs_le.mp hx.2
    · intro hx
      exact ⟨abs_le.mpr (hx 0 (mem_univ _)), abs_le.mpr (hx 1 (mem_univ _))⟩
  rw [h]
  exact (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The band germ `g` is a **standard crossing** over the open square of half side `ρ` of the
fibre chart `ψ`: near every parameter of a core whose point lies over the square the germ is,
in the chart, the upper or the lower band of the standard crossing run through lengthwise at
constant speed, and every point of the two strands of the standard crossing over the square is
a point of a core. -/
structure IsCrossingGerm (o : Manifold.Orientation I M) (p : M → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (ρ : ℝ) {n : ℕ} (g : Fin n → ℝ × ℝ → M) : Prop where
  /-- The chart is a fibre chart. -/
  chart : IsFibreChart o p e ψ
  /-- Over the square the germ is a band of the standard crossing. -/
  strip : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), |q 0| < ρ → |q 1| < ρ → g i (s, 0) = ψ q →
    ∃ (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (a w ε : ℝ), (σ = overStrip ∨ σ = underStrip) ∧
      w ≠ 0 ∧ |ε| = 1 ∧ ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), g i r = ψ (σ (a + w * r.1, ε * r.2))
  /-- The upper strand over the square consists of points of the cores. -/
  over_mem : ∀ t : ℝ, |t| < ρ → ∃ i s, g i (s, 0) = ψ (overStrip (t, 0))
  /-- The lower strand over the square consists of points of the cores. -/
  under_mem : ∀ t : ℝ, |t| < ρ → ∃ i s, g i (s, 0) = ψ (underStrip (t, 0))

/-- The band germ `g'` is a **standard smoothing** of the band germ `g` with arcs `C` over the
open square of half side `ρ` of the fibre chart `ψ` over `e`: the points of the cores of `g'`
over the square are the points of the arcs `C` read in the chart, the germ `g'` is not vertical
there, and away from the closed square of half side `5/2` the germ `g'` is the germ `g` up to
affine changes of the lengthwise parameter and the sign of the transverse one, with every point
of a core of `g` a point of a core of `g'`. -/
structure IsSmoothingGerm (p : M → F) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (ρ : ℝ) (C : Set (EuclideanSpace ℝ (Fin 3))) {n n' : ℕ}
    (g : Fin n → ℝ × ℝ → M) (g' : Fin n' → ℝ × ℝ → M) : Prop where
  /-- The points of the cores over the square lie on the arcs. -/
  arc : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), |q 0| < ρ → |q 1| < ρ → g' i (s, 0) = ψ q → q ∈ C
  /-- The points of the arcs over the square are points of the cores. -/
  arc_mem : ∀ q ∈ C, |q 0| < ρ → |q 1| < ρ → ∃ i s, g' i (s, 0) = ψ q
  /-- Over the square the germ is not vertical. -/
  twist : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), |q 0| < ρ → |q 1| < ρ → g' i (s, 0) = ψ q →
    twistDet p e g' i s ≠ 0
  /-- Away from the square of half side `5/2` the germ is the old germ. -/
  outside : ∀ i s, p (g' i (s, 0)) ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} →
    ∃ (i₀ : Fin n) (a w ε : ℝ), w ≠ 0 ∧ |ε| = 1 ∧
      ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), g' i r = g i₀ (a + w * r.1, ε * r.2)
  /-- Away from the square of half side `5/2` the old cores are new cores. -/
  outside_mem : ∀ i s, p (g i (s, 0)) ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} →
    ∃ i' s', g' i' (s', 0) = g i (s, 0)

/-- The map `a` is a **standard loop** beside the band germ `g` over the open square of half
side `ρ` of the fibre chart `ψ`: near its core `a` is, in the chart, the standard flat annulus
`Skein.tiltedBand 0` around the circle of radius `3/2`, and no point of a core of `g` lies over
the square. -/
structure IsLoopGerm (o : Manifold.Orientation I M) (p : M → F)
    (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))) (ψ : EuclideanSpace ℝ (Fin 3) → M)
    (ρ : ℝ) {n : ℕ} (g : Fin n → ℝ × ℝ → M) (a : ℝ × ℝ → M) : Prop where
  /-- The chart is a fibre chart. -/
  chart : IsFibreChart o p e ψ
  /-- Near its core the loop is the standard flat annulus. -/
  loop : ∀ s, ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), a r = ψ (tiltedBand 0 r)
  /-- No point of a core of the germ lies over the square. -/
  free : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), |q 0| < ρ → |q 1| < ρ → g i (s, 0) ≠ ψ q

end Skein.Fibred
