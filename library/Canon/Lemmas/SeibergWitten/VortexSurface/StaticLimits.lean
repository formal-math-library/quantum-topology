/-
The static limits at a static curve are unique.
-/
import Canon.Lemmas.MonopoleFloer.Signs.LimitSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds

/-!
# Static limits are unique

The static limits of coupled operators at a static curve are unique, and only the constant `K` of
the strip is a bound for them. The limit at a monopole for a one-form is unique, too.

## Main results

* `SeibergWitten.VortexSurface.WideCurve.IsStaticEnd.mono`: larger bounds of the strip.
* `SeibergWitten.VortexSurface.WideCurve.IsStaticEnd.unique`: **static limits are unique.**
* `FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.unique`: the limit at a monopole.
-/

open FloerAnalysis Manifold FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot Set
open scoped ContDiff Quaternion
open private eq_of_compLpL_eq from Canon.Lemmas.SeibergWitten.VortexSurface.TurnedEnds

noncomputable section

set_option maxSynthPendingDepth 3

/-- The limit at a monopole for a one-form is unique. -/
theorem FurtherProofs.MonopoleKnot.SliceDatum.IsLimitAt.unique {D : SliceDatum}
    {v : D.Slice → Fin 3 → ℝ} {x : MonopoleFloer.Field D.Slice} {s t : D.Limit}
    (hs : D.IsLimitAt v x s) (ht : D.IsLimitAt v x t) : s = t := by
  obtain ⟨_, _, s, hs, rfl⟩ := hs
  obtain ⟨_, _, t, ht, rfl⟩ := ht
  exact congrArg Sum.inl (Subtype.ext (hs.trans ht.symm))

namespace SeibergWitten.VortexSurface.WideCurve.IsStaticEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ} {Z : StripSize g} {f : ℂ → ℝ} {η : Fin g → ℝ → ℝ}
  {ρ : ℝ} {X : WideCurve Y g} {A φ : Y → ℍ[ℝ]} {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {ι : (ℝ → Y → SpinorPair) → SquarePaths H}
  {R : PathOperator H} {s t : CoupledEnd (IntervalFunctions g Z.α Z.β) H}
  (hs : X.IsStaticEnd he u Z f η ρ A φ ι R s)
include hs

/-- Static limits at a curve, with larger bounds of the strip. -/
theorem mono {B : StripBounds} (hB : Z.K ≤ B.K) :
    X.IsStaticEnd he u { Z with toStripBounds := B } f η ρ A φ ι R s where
  isStatic := hs.isStatic
  stripTerm_eq := hs.stripTerm_eq
  isPairOperator := hs.isPairOperator
  isNearCoupling :=
    { norm_sub_le := hs.isNearCoupling.norm_sub_le
      abs_inner_sub_le := hs.isNearCoupling.abs_inner_sub_le
      norm_le := fun x => (hs.isNearCoupling.norm_le x).trans (by gcongr) }

/-- **Static limits at a curve are unique.** -/
theorem unique [CompactSpace Y] (ht : X.IsStaticEnd he u Z f η ρ A φ ι R t) (hα : Z.α ≤ 0)
    (hβ : 1 ≤ Z.β) (hη : ∀ j, Continuous (η j)) (hR : DenseRange R) : s = t := by
  have h1 := hs.isNearCoupling.unique ht.isNearCoupling hα hβ hη continuous_one
    (hs.isPairOperator.dense_testField hR)
  have h2 := (hs.stripTerm_eq 0).symm.trans (ht.stripTerm_eq 0)
  have h3 := hs.isPairOperator.unique ht.isPairOperator hR
  have h4 := eq_of_compLpL_eq h1.1
  have h5 := eq_of_compLpL_eq h1.2
  cases s
  cases t
  simp_all

end SeibergWitten.VortexSurface.WideCurve.IsStaticEnd
