/-
The terms of the operators on the strip that a potential gives.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.SquareRealisation
import Canon.Lemmas.FloerAnalysis.SquareStrip.WideStrip
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageLifts

/-!
# Potentials and terms

The potential of a disc in a frame gives operators on the functions on the interval in two ways: as
it stands (`IsSliceTerm`), and as a bounded function on the strip (`pageStripTerm`).

## Main result

* `SeibergWitten.HeegaardPlug.isSliceTerm_pageStripTerm`: they are the same operators.
-/

open FloerAnalysis FloerAnalysis.Orientation HeegaardFloer MeasureTheory Set
open scoped BoundedContinuousFunction

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The terms of a potential** are those of this potential as a bounded function. -/
theorem isSliceTerm_pageStripTerm {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] {r : StripRep d X}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)}
    (hQ : ∀ q ∈ strip, Q q = widePotential r G 0 1 (q.1 + q.2 * Complex.I)) (t : ℝ) :
    IsSliceTerm (fun s => gaugePotential r G (s, t)) (pageStripTerm 0 1 Q t) := by
  intro f g hf
  have h1 (f : IntervalFunctions d 0 1) :
      changeInterval 0 1 0 1 f =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f := by
    filter_upwards [coeFn_changeInterval (α := 0) (β := 1) f, ae_restrict_mem measurableSet_Icc]
      with s h hs
    rw [h, indicator_of_mem hs]
  have h2 : pageStripTerm 0 1 Q t f =
      changeInterval 0 1 0 1 (sliceTerm 0 1 Q t f) - intervalMass 0 1 • f := by
    rw [pageStripTerm_apply, sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, Lp.ext (h1 f)]
    rfl
  rw [h2]
  filter_upwards [hf, h1 (sliceTerm 0 1 Q t f), coeFn_fibreMul (timeSlice Q t) f,
    Lp.coeFn_sub (changeInterval 0 1 0 1 (sliceTerm 0 1 Q t f)) (intervalMass 0 1 • f),
    Lp.coeFn_smul (intervalMass 0 1) f, ae_restrict_mem measurableSet_Icc]
    with s h3 h4 h5 h6 h7 hs
  have h8 : Q (s, t) (hermitian d (g s)) =
      hermitian d (-(Complex.I • gaugePotential r G (s, t) (g s))) := by
    rw [hQ (s, t) ⟨hs, mem_univ t⟩]
    simp [widePotential, hermitian]
    rfl
  rw [h6, Pi.sub_apply, h4, h7, Pi.smul_apply, h3, sliceTerm_apply, h5, timeSlice_apply, h3, h8,
    squarePotential_apply, ← map_smul (hermitian d), ← map_sub]
  refine congrArg _ (funext fun k => ?_)
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
  linear_combination -(intervalMass 0 1 : ℂ) * g s k * Complex.I_sq

end SeibergWitten.HeegaardPlug
