/-
Periodic forms on the cylinder over a manifold.
-/
import Canon.Lemmas.Manifold3.KKT.Universality.Extension.LinePrimitive

/-!
# Periodic forms on the cylinder

For a form of period `L` in the last coordinate of `M × ℝ` whose integral over one period
vanishes, the primitive along the lines has period `L` as well.

## Main definitions and results

* `Manifold.timeShift`, `Manifold.IsTimePeriodic`: the translation and periodicity.
* `Manifold.IsTimePeriodic.pullback_timeShift_apply`: periodic forms are invariant.
* `Manifold.linePrimitive_periodic`: the periodicity of the primitive.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The translation of the last coordinate. -/
def timeShift (L : ℝ) (p : M × ℝ) : M × ℝ := (p.1, p.2 + L)

omit [IsManifold I ∞ M] in
/-- The translation is smooth. -/
theorem contMDiff_timeShift (L : ℝ) :
    ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ (timeShift (M := M) L) :=
  contMDiff_fst.prodMk ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun t : ℝ => t + L).contMDiff.comp
    contMDiff_snd)

omit [IsManifold I ∞ M] in
/-- The derivative of the translation is the identity. -/
theorem mfderiv_timeShift (L : ℝ) (p : M × ℝ) :
    (show E × ℝ →L[ℝ] E × ℝ from mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeShift L) p) =
      ContinuousLinearMap.id ℝ (E × ℝ) := by
  have h := ((hasMFDerivAt_fst (I := I) (I' := 𝓘(ℝ)) p).prodMk
    ((((hasFDerivAt_id (𝕜 := ℝ) p.2).add_const L).hasMFDerivAt (f := fun t : ℝ => t + L)).comp p
      (hasMFDerivAt_snd (I := I) (I' := 𝓘(ℝ)) p))).mfderiv
  rw [show (show E × ℝ →L[ℝ] E × ℝ from
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeShift L) p) = _ from h]
  ext v <;> rfl

omit [IsManifold I ∞ M] in
/-- The values of the pull-back by a translation. -/
theorem pullback_timeShift {k : ℕ} (L : ℝ)
    (θ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin k]→L[ℝ] ℝ) (p : M × ℝ)
    (v : Fin k → E × ℝ) :
    pullback (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeShift L) θ p v = θ (timeShift L p) v := by
  show θ (timeShift L p) (fun i => (show E × ℝ →L[ℝ] E × ℝ from
    mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeShift L) p) (v i)) = _
  rw [mfderiv_timeShift]
  rfl

/-- The form has period `L` in the last coordinate over `U`. -/
def IsTimePeriodic {k : ℕ} (U : Set M) (L : ℝ)
    (θ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ x ∈ U, ∀ t : ℝ,
    (show (E × ℝ) [⋀^Fin k]→L[ℝ] ℝ from θ (x, t + L)) =
      (show (E × ℝ) [⋀^Fin k]→L[ℝ] ℝ from θ (x, t))

omit [IsManifold I ∞ M] in
/-- The pull-back of a periodic form by the translation is the form. -/
theorem IsTimePeriodic.pullback_timeShift_apply {k : ℕ} {U : Set M} {L : ℝ}
    {θ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin k]→L[ℝ] ℝ}
    (h : IsTimePeriodic U L θ) {p : M × ℝ} (hp : p.1 ∈ U) :
    pullback (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeShift L) θ p = θ p :=
  ContinuousAlternatingMap.ext fun v => (pullback_timeShift L θ p v).trans
    (congrArg (fun A : (E × ℝ) [⋀^Fin k]→L[ℝ] ℝ => A v) (h p.1 hp p.2))

omit [IsManifold I ∞ M] in
/-- A form invariant under the translation is periodic. -/
theorem IsTimePeriodic.of_pullback {k : ℕ} {U : Set M} {L : ℝ}
    {θ : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ p : M × ℝ, p.1 ∈ U → pullback (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (timeShift L) θ p = θ p) :
    IsTimePeriodic U L θ := fun x hx t => by
  refine ContinuousAlternatingMap.ext fun v => ?_
  exact (pullback_timeShift L θ (x, t) v).symm.trans
    (congrArg (fun A : (E × ℝ) [⋀^Fin k]→L[ℝ] ℝ => A v) (h (x, t) hx))

variable [I.Boundaryless] [FiniteDimensional ℝ E] {U : Set M} {q : ℕ}
  {T : (p : M × ℝ) → TangentSpace (I.prod 𝓘(ℝ)) p [⋀^Fin (q + 1)]→L[ℝ] ℝ} {L : ℝ}

omit [FiniteDimensional ℝ E] in
/-- **The line primitive is periodic** if the form is and its integral over one period
vanishes. -/
theorem linePrimitive_periodic (h : IsSmoothFormOn (I.prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) T)
    (hper : IsTimePeriodic U L T) (hint : ∀ x ∈ U, Manifold.timeIntegral T 0 L x = 0) :
    IsTimePeriodic U L (Manifold.linePrimitive T 0) := by
  intro x hx t
  have hl : (show E [⋀^Fin q]→L[ℝ] ℝ from Manifold.timeIntegral T 0 (t + L) x) =
      (show E [⋀^Fin q]→L[ℝ] ℝ from Manifold.timeIntegral T 0 t x) := by
    set f : ℝ → E [⋀^Fin q]→L[ℝ] ℝ := fun s =>
      timeInsertion E q (show (E × ℝ) [⋀^Fin (q + 1)]→L[ℝ] ℝ from T (x, s))
    have hc : Continuous f := continuous_timeInsertion h hx
    have h0 : (∫ s in (0 : ℝ)..L, f s) = 0 := hint x hx
    show (∫ s in (0 : ℝ)..(t + L), f s) = ∫ s in (0 : ℝ)..t, f s
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := L)
      (hc.intervalIntegrable 0 L) (hc.intervalIntegrable L (t + L)), h0, zero_add]
    have h1 := intervalIntegral.integral_comp_add_right f L (a := 0) (b := t)
    rw [zero_add] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun s _ =>
      congrArg (timeInsertion E q) (hper x hx s)
  show (show E [⋀^Fin q]→L[ℝ] ℝ from
      Manifold.timeIntegral T 0 (t + L) x).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℝ) =
    (show E [⋀^Fin q]→L[ℝ] ℝ from
      Manifold.timeIntegral T 0 t x).compContinuousLinearMap (ContinuousLinearMap.fst ℝ E ℝ)
  rw [hl]

end Manifold
