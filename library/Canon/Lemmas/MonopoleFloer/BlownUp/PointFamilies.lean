/-
Families of points of the blow-up which smooth families of pairs record.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.CoulombDerivative
import Canon.Lemmas.MonopoleFloer.BlownUp.PairPoint
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.BlownUpFamilies

/-!
# Families of points from families of pairs

A pair `(a, (1 + r) φ)` with `φ` of norm one records the point `(a, r, φ)` of the blow-up.  A smooth
family of pairs with spinors that are not zero so gives a smooth family of points, and its velocity
is found from the velocity of the pairs.  For families in the boundary of the blow-up the radius is
multiplied by zero.

## Main definition

* `MonopoleFloer.scaledPoint`: the point of a pair, with its radius multiplied by a number.

## Main results

* `MonopoleFloer.isSmoothPointFamily_scaledPoint`: smooth families.
* `MonopoleFloer.tangentTimeDeriv_scaledPoint`: their velocity.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

variable (e) in
/-- The point which the pair `x` records, with its radius multiplied by `s`. -/
def scaledPoint (s : ℝ) (x : Field Y) : BlownUp Y :=
  ⟨x.1, s * (pairPoint e x).radius, (pairPoint e x).spinor⟩

variable (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- The points which a smooth family of pairs records are a smooth family. -/
theorem isSmoothPointFamily_scaledPoint {k : ℕ} {Z : (Fin k → ℝ) → Field Y} (hZ : IsSmoothFamily Z)
    (h0 : ∀ w, (Z w).2 ≠ 0) (s : ℝ) : IsSmoothPointFamily fun w => scaledPoint e s (Z w) := by
  obtain ⟨h1, h2⟩ := isSmoothPointFamily_blowUp he hZ h0
  exact ⟨h1, contDiff_const.mul (h2.sub contDiff_const)⟩

/-- The point which a pair with a spinor records. -/
theorem isConfiguration_scaledPoint {x : Field Y} (hx : IsSmoothField x) (h0 : x.2 ≠ 0) {s : ℝ}
    (hs : 0 ≤ s * (pairPoint e x).radius) : IsConfiguration e (scaledPoint e s x) :=
  have h := (isConfiguration_blowUp he hx h0).1
  ⟨h.1, hs, h.2.2⟩

/-- The velocity of the points which a smooth path of pairs records. -/
theorem tangentTimeDeriv_scaledPoint {z : ℝ → Field Y} (hz : IsSmoothFamily z)
    (h0 : ∀ t, (z t).2 ≠ 0) {c : BlownUp Y} (hc : IsConfiguration e c) (hzc : z 0 = c.toPair)
    {v : Tangent Y} (hv : IsTangent e c v)
    (hzv : timeDeriv 1 z 0 = pushTangent ⟨c.form, 1 + c.radius, c.spinor⟩ v) (s : ℝ) :
    tangentTimeDeriv (coordinates fun t => scaledPoint e s (z t)) 0 = (v.1, s * v.2.1, v.2.2) := by
  have hr : 0 < 1 + c.radius := by linarith [hc.2.1]
  have h1 : IsConfiguration e ⟨c.form, 1 + c.radius, c.spinor⟩ := ⟨hc.1, hr.le, hc.2.2⟩
  have h2 : blowUp e (z 0) = ⟨c.form, 1 + c.radius, c.spinor⟩ := by
    rw [hzc]
    exact blowUp_blowDown h1 hr.ne'
  have h3 := tangentTimeDeriv_blowUp he hz h0 0
  rw [h2, hzv, liftTangent_pushTangent he h1 hr.ne' hv.1.2.continuous hv.2] at h3
  rw [← h3]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  have h4 := (isSmoothTangentPath_blowUp he hz h0).2.differentiable (by simp) 0
  exact ((h4.hasDerivAt.sub_const 1).const_mul s).deriv

end MonopoleFloer
