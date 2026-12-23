/-
The limits of a holomorphic curve with a wide strip at the ends of the time.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.EndModes
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings

/-!
# The ends of a curve with a wide strip

A holomorphic curve comes to rest at the ends of the time, together with the functions on its wide
strip. The limits are a curve that does not move.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.IsEnd`: the limits at one end.
-/

open Filter Manifold Set
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}

/-- The static curve `X'` is the limit of the curve `X` at the end `ς` of the time. Functions on the
strip have common limits of their normal fields, and the linearised equations have near coefficients
at late times. -/
structure WideCurve.IsEnd (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (ς : ℝ) (X X' : WideCurve Y g) :
    Prop where
  -- the limit
  isWide : X'.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q'
  isStatic : X'.IsStatic Z.c
  eq_empty : X'.Z = ∅
  connection_eq (t : ℝ) : X'.P t = X'.P 0
  spinor_eq (t : ℝ) : X'.B t = X'.B 0
  strength_eq (t : ℝ) : X'.μ t = X'.μ 0
  mem_iff (t : ℝ) (y : Y) : (t, y) ∈ X'.Ω ↔ (0, y) ∈ X'.Ω
  stripTerm_eq (t : ℝ) : X'.stripTerm Z t = X'.stripTerm Z 0
  -- the curve
  hasEnd_field : HasEnd e (fun y => imQ (X'.v 0 y)) fun t y => imQ (X.v (ς * t) y)
  hasEnd_section : HasEnd e (X'.σ 0) fun t => X.σ (ς * t)
  hasEnd_connection : HasEnd e (X'.P 0) fun t => X.P (ς * t)
  hasEnd_spinor : HasEnd e (X'.B 0) fun t => X.B (ς * t)
  hasEnd_strength : HasEnd e (fun y => (X'.μ 0 y : ℍ[ℝ])) fun t y => (X.μ (ς * t) y : ℍ[ℝ])
  eventually_mem (y : Y) (h : (0, y) ∈ X'.Ω) : ∀ᶠ t in atTop, (ς * t, y) ∈ X.Ω
  -- the functions on the strip
  exists_liftEnd : ∃ Q : LiftEnd Y g, IsClosed Q.Z ∧
    (∀ y ∈ Q.Z, ∃ j b, Q.s y ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) ∧
      pathDeriv e (fun _ => X'.σ 0) 0 y (Q.E y (EuclideanSpace.single j b)) ≠ 0) ∧
    ∀ X₁ ∈ ({X, X'} : Set (WideCurve Y g)),
      Q.IsEnd e Z.c ς (fun j => Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) X₁.σ X₁.π
        X₁.L X₁.L'
  exists_norm_coefficient_le {ε : ℝ} (hε : 0 < ε) : ∃ T, ∀ z : ℂ, T ≤ ς * z.im →
    (z.re ∈ Icc 0 1 → ‖X.S (z.re, z.im) - X'.S (z.re, z.im)‖ ≤ ε) ∧ ∀ j,
      (z.re ∈ Icc Z.α Z.β → |X.m j (z.re, z.im) - X'.m j (z.re, z.im)| ≤ ε ∧
        |X.c j (z.re, z.im) - X'.c j (z.re, z.im)| ≤ ε) ∧
      (z.re ∈ Icc (Z.p j false) (Z.p j true) \ Icc 0 1 →
        ∀ b, ‖(X.A z b - X'.A z b) j‖ ≤ ε * ‖b j‖)

end SeibergWitten.VortexSurface
