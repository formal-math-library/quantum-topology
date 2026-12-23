/-
Curves that do not move and have the same functions on a wide strip.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.LateZeros
import Canon.Lemmas.SeibergWitten.VortexSurface.StaticCurve
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCouplings

/-!
# Static curves with the same functions on a strip

Holomorphic curves that come to rest at the same solution have limits that are equal where functions
on the wide strip are seen. Elsewhere the sections and the unit fields may be different.

## Main definition

* `SeibergWitten.VortexSurface.WideCurve.HasSameEnd`: these limits.

## Main result

* `SeibergWitten.VortexSurface.WideCurve.HasSameEnd.layer_eq`: the linearised equations have the
  same coefficients of the derivative in the time.
-/

open Manifold Set
open scoped ContDiff Quaternion Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.VortexSurface.WideCurve

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}

/-- The curves `X` and `X₁` do not move, and functions on the wide strip `Z` are the same normal
fields of both: near their zeros on the strip the sections have the same zeros, and there the unit
fields and the fields of functions are equal. The linearised equations are the same operators on the
strip. -/
structure HasSameEnd (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (Z : StripSize g) (X X₁ : WideCurve Y g) : Prop where
  isWide : X.IsWide he u Z.K Z.κ Z.A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q'
  isWide' : ∃ A, X₁.IsWide he u Z.K Z.κ A Z.r Z.ℓ Z.α Z.β Z.h Z.p Z.q Z.q'
  isStatic : X.IsStatic Z.c
  isStatic' : X₁.IsStatic Z.c
  eq_empty : X.Z = ∅
  eq_empty' : X₁.Z = ∅
  exists_liftEnd : ∃ Q : LiftEnd Y g, IsClosed Q.Z ∧
    (∀ y ∈ Q.Z, X.v 0 y = X₁.v 0 y ∧ ∀ᶠ z in 𝓝 y, X.σ 0 z = 0 ↔ X₁.σ 0 z = 0) ∧
    (∀ y ∈ Q.Z, ∃ j b, Q.s y ∈ Ioo (Z.q' j false - Z.r) (Z.q' j true + Z.r) ∧
      ∀ X' ∈ ({X, X₁} : Set (WideCurve Y g)),
        pathDeriv e (fun _ => X'.σ 0) 0 y (Q.E y (EuclideanSpace.single j b)) ≠ 0) ∧
    ∀ X' ∈ ({X, X₁} : Set (WideCurve Y g)),
      Q.IsEnd e Z.c 1 (fun j => Icc (Z.q' j false - Z.r / 2) (Z.q' j true + Z.r / 2)) X'.σ X'.π X'.L
        X'.L'
  stripTerm_eq : X.stripTerm Z 0 = X₁.stripTerm Z 0
  apply_eq {z : ℂ} {j : Fin g} (hz : z.re ∈ Icc (Z.p j false) (Z.p j true) \ Icc 0 1)
    (b : EuclideanSpace ℂ (Fin g)) : X.A z b j = X₁.A z b j

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {Z : StripSize g} {X X₁ : WideCurve Y g}

/-- The coefficients of the derivative in the time. -/
theorem HasSameEnd.layer_eq (h : X.HasSameEnd he u Z X₁) : X.A = X₁.A := by
  obtain ⟨_, hX₁⟩ := h.isWide'
  funext z
  refine ContinuousLinearMap.ext fun b => PiLp.ext fun j => ?_
  by_cases h1 : z.re ∈ Icc (0 : ℝ) 1
  · rw [(h.isWide.isWideLift.eq_page h1 b).1, (hX₁.isWideLift.eq_page h1 b).1]
  by_cases h2 : z.re ∈ Icc (Z.p j false) (Z.p j true)
  · exact h.apply_eq ⟨h2, h1⟩ b
  · have h3 := ((h.isWide.isWideLift.norm_layer_le h1 j b).2.2 h2).1
    have h4 := ((hX₁.isWideLift.norm_layer_le h1 j b).2.2 h2).1
    rw [PiLp.sub_apply, sub_eq_zero] at h3 h4
    rw [h3, h4]

end SeibergWitten.VortexSurface.WideCurve
