/-
Spectral curves given by `m` and by a power of `m`.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.Sphere
import Canon.Lemmas.Supplements.EynardOrantin.EvenCurve
import Canon.Lemmas.StatementNotions.EynardOrantin.Exists
import Canon.Lemmas.StatementNotions.EynardOrantin.Unique
import Mathlib.Analysis.Meromorphic.NormalForm

/-!
# The function `m` and its powers

A spectral curve of `u = log m` is given by a function `m ^ d` and the number `d`.  If the curve is
one for two such powers, both give the same forms.  On the curve `m² = (ℓ + 4) (ℓ + 1)²` the
function `m` gives a spectral curve and `m²` does not.

## Main results

* `Supplements.ExponentialCurve.form_pow`: the forms do not depend on the power.
* `Supplements.EvenCurve.nonempty_spectralCurve`, `Supplements.EvenCurve.isEmpty_sq`: the
  example.
-/

noncomputable section

open Filter Set TopologicalRecursion EynardOrantin
open scoped Topology Manifold OnePoint

namespace Supplements

namespace ExponentialCurve

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {m : X → ℂ} {n : ℕ}

/-- The logarithmic derivative of a power of a meromorphic function with the value `0` at its
poles. -/
theorem dlog_pow {p : X} (hn : n ≠ 0)
    (h : MeromorphicNFAt (m ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) :
    dlog (fun q => m q ^ n) p = n * dlog m p := by
  by_cases h0 : (m ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) = 0
  · have h1 : ((fun q => m q ^ n) ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) = 0 :=
      (congrArg (· ^ n) h0).trans (zero_pow hn)
    rw [dlog, dlog, logDeriv_apply, logDeriv_apply, h0, h1, div_zero, div_zero, mul_zero]
  · exact logDeriv_fun_pow (h.meromorphicOrderAt_nonneg_iff_analyticAt.1
      (h.meromorphicOrderAt_eq_zero_iff.2 h0).ge).differentiableAt n

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {g d d' : ℕ} {ℓ : X → ℂ}
  {A B : Fin g → ℝ → X}

/-- If both `m` with the number `d` and `m ^ n` with the number `n d` give a spectral curve, then
these have the same forms. -/
theorem form_pow (S : SpectralCurve m ℓ A B d) (hd : d' = n * d)
    (S' : SpectralCurve (fun p => m p ^ n) ℓ A B d')
    (hm : ∀ p, MeromorphicNFAt (m ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) {h j : ℕ}
    (hj : 2 ≤ 2 * h + j) {p : Fin j → X} (hp : ∀ i, p i ∉ S.ramification)
    (hp' : 2 * h + j = 2 → Function.Injective p) : S'.form h j p = S.form h j p := by
  have hn : n ≠ 0 := fun h0 => exponent_ne_zero S' (by rw [hd, h0, zero_mul])
  refine form_congr one_ne_zero (funext fun q => ?_) (one_smul _ _).symm hj hp hp'
  show dlog (fun p => m p ^ n) q / d' = (1 : ℂ) * (dlog m q / d)
  rw [dlog_pow hn (hm q), hd, Nat.cast_mul, one_mul,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hn)]

end ExponentialCurve

namespace EvenCurve

open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {A B : Fin 0 → ℝ → OnePoint ℂ}

/-- The functions `m = s³ - 3 s` and `ℓ = s² - 4` make the sphere a spectral curve. -/
theorem nonempty_spectralCurve : Nonempty (SpectralCurve m ℓ A B 1) := by
  have h : (fun p => dlog m p / (1 : ℕ)) = dlog m := funext fun p => by simp
  refine (nonempty_spectralCurve_iff (FurtherTheory.Sphere.isMarking A B)
    (fun p => ⟨meromorphicAt_m p, meromorphicAt_ℓ p⟩) ⟨_, finite_compl, injOn⟩
    ⟨(0 : ℂ), ?_, by simp [ℓ]⟩).2 fun p hp => ?_
  · show AnalyticAt ℂ (fun s : ℂ => s ^ 2 - 4) _
    fun_prop
  · rw [h] at hp ⊢
    exact deriv_du_ne_zero ((pos_iff p).1 hp)

/-- With `m²` in place of `m` they do not: `s` and `-s` have the same `m²` and the same `ℓ`. -/
theorem isEmpty_sq {g d : ℕ} {A B : Fin g → ℝ → OnePoint ℂ} :
    IsEmpty (SpectralCurve (fun p => m p ^ 2) ℓ A B d) :=
  ⟨fun S => S.exists_finite_injOn.elim fun _ h => not_injOn_sq h.1 h.2⟩

end EvenCurve

end Supplements

end
