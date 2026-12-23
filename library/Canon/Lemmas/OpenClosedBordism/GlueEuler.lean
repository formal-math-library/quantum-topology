/-
The Euler characteristic of a glued open-closed cobordism.
-/
import Canon.Bordism.OpenClosed.Curve
import Canon.Bordism.OpenClosed.Glue
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.OpenClosedTFT.Euler.Gluing

/-!
# The Euler characteristic of a glued cobordism

The Euler characteristics of two cobordisms add up to that of their gluing and that of their
common end.

## Main results

* `OpenClosedBordism.eulerCharacteristic_glue_circle`: gluing along a circle.
* `OpenClosedBordism.eulerCharacteristic_glue_circles`: gluing along two circles.
* `OpenClosedBordism.eulerCharacteristic_glue_interval`: gluing along an interval.
-/

open scoped Manifold ContDiff
open Set Manifold AlgebraicTopology

noncomputable section

namespace CompactOrientedCurve

/-- The circle has Euler characteristic `0`. -/
theorem eulerCharacteristic_circle :
    eulerCharacteristic CompactOrientedCurve.circle.carrier = 0 :=
  (eulerCharacteristic_eq_of_homeomorph
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.toHomeomorph).trans
    BordismB.eulerCharacteristic_circle

/-- The interval has Euler characteristic `1`. -/
theorem eulerCharacteristic_interval :
    eulerCharacteristic CompactOrientedCurve.interval.carrier = 1 :=
  BordismB.eulerCharacteristic_interval

end CompactOrientedCurve

namespace OpenClosedBordism

variable {X Y Z : CompactOrientedCurve}

/-- The Euler characteristics of two cobordisms add up to that of their gluing and that of the
common end. -/
theorem eulerCharacteristic_glue_add (U : OpenClosedBordism X Y) (V : OpenClosedBordism Y Z) :
    eulerCharacteristic (glue U V).carrier + eulerCharacteristic Y.carrier =
      eulerCharacteristic U.carrier + eulerCharacteristic V.carrier := by
  have h := isGluing_glue U V
  obtain ⟨n₁, f₁⟩ := exists_isHomologyFinite_of_compactSpace quarterPlane U.carrier
  obtain ⟨n₂, f₂⟩ := exists_isHomologyFinite_of_compactSpace quarterPlane V.carrier
  obtain ⟨n₃, f₃⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 1) Y.carrier
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hs⟩, -, -⟩ := h
  exact eulerCharacteristic_add_of_collars
    (hc₁.1.isLocalHomeomorph.isOpenEmbedding_of_injective hc₁.2.1)
    (hc₂.1.isLocalHomeomorph.isOpenEmbedding_of_injective hc₂.2.1)
    hs.1.1 hs.1.2 hs.2.1.1 hs.2.1.2 hs.2.2.1.1 hs.2.2.1.2 f₁ f₂ f₃

/-- Gluing along a circle adds Euler characteristics. -/
theorem eulerCharacteristic_glue_circle (U : OpenClosedBordism X CompactOrientedCurve.circle)
    (V : OpenClosedBordism CompactOrientedCurve.circle Z) :
    eulerCharacteristic (glue U V).carrier =
      eulerCharacteristic U.carrier + eulerCharacteristic V.carrier := by
  rw [← eulerCharacteristic_glue_add U V, CompactOrientedCurve.eulerCharacteristic_circle,
    add_zero]

/-- Gluing along an interval adds Euler characteristics and subtracts one. -/
theorem eulerCharacteristic_glue_interval (U : OpenClosedBordism X CompactOrientedCurve.interval)
    (V : OpenClosedBordism CompactOrientedCurve.interval Z) :
    eulerCharacteristic (glue U V).carrier =
      eulerCharacteristic U.carrier + eulerCharacteristic V.carrier - 1 := by
  rw [← eulerCharacteristic_glue_add U V, CompactOrientedCurve.eulerCharacteristic_interval,
    add_sub_cancel_right]

/-- Gluing along two circles adds Euler characteristics. -/
theorem eulerCharacteristic_glue_circles
    (U : OpenClosedBordism X (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle))
    (V : OpenClosedBordism (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle) Z) :
    eulerCharacteristic (glue U V).carrier =
      eulerCharacteristic U.carrier + eulerCharacteristic V.carrier := by
  obtain ⟨n, f⟩ :=
    exists_isHomologyFinite_of_compactSpace (𝓡∂ 1) CompactOrientedCurve.circle.carrier
  have h : eulerCharacteristic (CompactOrientedCurve.circle.sum CompactOrientedCurve.circle).carrier
      = 0 := (IsHomologyFinite.sum f f).2.trans (by
    rw [CompactOrientedCurve.eulerCharacteristic_circle, add_zero])
  rw [← eulerCharacteristic_glue_add U V, h, add_zero]

end OpenClosedBordism

end
