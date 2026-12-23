/-
Collar coordinates of a knot exterior and peripheral pairs of the knot group.
-/
import Canon.Gauge.KirkKlassen.NormalForm
import Canon.Knot.PeripheralPair
import Canon.Lemmas.FundamentalGroup.BasePoint

/-!
# Peripheral collars and peripheral pairs

Peripheral coordinates on the boundary torus of the exterior of a knot in the 3-sphere and
peripheral pairs of the knot group both record a meridian and a longitude.  For a zero-framed tube
that preserves orientation the `x`-circle of the coordinates and the inverse of the `y`-circle form
a peripheral pair: the coordinates run backwards along the longitude.

## Main results

* `SharedLemmasB.PeripheralCollars.fromPath_eq_meridianClass`: the `x`-circle.
* `SharedLemmasB.PeripheralCollars.fromPath_eq_parallelClass_inv`: the `y`-circle.
* `SharedLemmasB.PeripheralCollars.isPeripheralPair`: the peripheral pair.
-/

open Set Knot
open scoped Manifold

noncomputable section

namespace SharedLemmasB.PeripheralCollars

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {K : Link (𝓡 3) Y 1} {T : Tube K} {ι : M → Y} {c : (ℝ × ℝ) × Icc (0 : ℝ) 1 → M}

/-- The `x`-circle of peripheral coordinates is the meridian of the tube. -/
theorem fromPath_eq_meridianClass (h : T.IsPeripheralCollar I ι c)
    (p : Path (T.basePoint 0) (T.basePoint 0)) (hp : ∀ s, (p s : Y) = ι (c ((s, 0), 0))) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = T.meridianClass 0 := by
  have : p = T.torusLoop 0 1 0 := by
    ext s
    rw [hp]
    refine (h.meridian s).trans ?_
    simp [Tube.torusLoop]
  rw [this, Tube.meridianClass]

/-- The `y`-circle of peripheral coordinates is the parallel of the tube, run backwards. -/
theorem fromPath_eq_parallelClass_inv (h : T.IsPeripheralCollar I ι c)
    (p : Path (T.basePoint 0) (T.basePoint 0)) (hp : ∀ s, (p s : Y) = ι (c ((0, s), 0))) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = (T.parallelClass 0)⁻¹ := by
  have : p = (T.torusLoop 0 0 1).symm := by
    ext s
    rw [hp]
    refine (h.longitude s).trans ?_
    refine (T.periodic 0 (-(2 * Real.pi * s)) 1).symm.trans ?_
    change _ = T 0 (((1 : ℤ) : ℝ) * (2 * Real.pi * (1 - s)),
      Complex.exp ((0 : ℤ) * (2 * Real.pi * (unitInterval.symm s : ℝ)) * Complex.I))
    congr 2
    · push_cast
      ring
    · simp
  rw [this, Tube.parallelClass]
  exact CategoryTheory.End.ext rfl

/-- **The circles of peripheral coordinates form a peripheral pair**, for a knot in the 3-sphere and
coordinates of a zero-framed tube that preserves orientation; the `y`-circle runs backwards. -/
theorem isPeripheralPair {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {T : Tube K} {ι : M → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : T.IsPeripheralCollar I ι c) (h0 : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (p q : Path (T.basePoint 0) (T.basePoint 0))
    (hp : ∀ s, (p s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ι (c ((s, 0), 0)))
    (hq : ∀ s, (q s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ι (c ((0, s), 0))) :
    IsPeripheralPair K (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q))⁻¹ := by
  refine ⟨T, h0, ho, Path.refl _, ?_, ?_⟩
  · rw [fromPath_eq_meridianClass h p hp, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]
  · rw [fromPath_eq_parallelClass_inv h q hq, inv_inv,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_refl]

end SharedLemmasB.PeripheralCollars
