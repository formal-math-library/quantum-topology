/-
Clocks of discs for operators with potentials on the strip.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PotentialTerms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StripClockSigns

/-!
# Clocks for potentials on the strip

The sign of a disc is the sign of its operator with the clock of one of its points. The operator has
the potential of the disc as a bounded function on the strip.

## Main result

* `SeibergWitten.HeegaardPlug.exists_clockOperator`: **the sign of a disc with its clock.**
-/

open Filter FloerAnalysis FloerAnalysis.GenericCurves FloerAnalysis.Orientation HeegaardFloer
open MeasureTheory Metric FurtherProofs.InstantonKnot Topology
open FurtherProofs.MonopoleKnot (Weight)
open scoped BoundedContinuousFunction ENNReal RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [CompactSpace S] {g n : ℕ} {a b : Fin g → Circle → S} {p : ℝ≥0∞} [Fact (1 ≤ p)] {z : S}
  {x y : SymmetricProductSpace S g} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)}
  {K : Set S} {c : OpenPartialHomeomorph S ℂ}

/-- **The sign of a disc with the clock of one of its points**, for the operator with the potential
`Q` of the disc. The numbers of this operator and of its inverse are bounded by one constant, for
all coordinates `m + k ζ` near `ζ`. -/
theorem exists_clockOperator (D : RegularDisc p a b z x y u n)
    (C : StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) K)
    {G : ℝ × ℝ → (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} (hG : ContinuousOn G strip) {𝓛 : Type*}
    {β : 𝓛 → IntervalFunctions g 0 1 →L[ℝ] IntervalFunctions g 0 1}
    {τ : 𝓛 → 𝓛 → BorderFunction (SquarePaths (IntervalFunctions g 0 1))
      (SquarePaths (IntervalFunctions g 0 1))}
    (hτ : IsGreenLine (one_mul (1 : ℝ)) (timeGreen (intervalInverse 0 1)) β τ) {s t : 𝓛} {ε : ℤ}
    (h : HasClockSign (Transverse.chartRep D.chart (complexStructurePath _) (CR.rep D.curve)) G
      (τ s t) ε)
    {Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (hQ : ∀ q ∈ strip, Q q = widePotential (Transverse.chartRep D.chart (complexStructurePath _)
      (CR.rep D.curve)) G 0 1 (q.1 + q.2 * Complex.I))
    (hs : Tendsto (pageStripTerm 0 1 Q) atBot (𝓝 (β s)))
    (ht : Tendsto (pageStripTerm 0 1 Q) atTop (𝓝 (β t)))
    {k : Weight × PageFunction c} (hk : ∀ t, k.1.1 t = C.im (-t))
    (hk' : ∀ q, k.2.1 q = -(C.re (2 - q.2) * C.weight q.1)) {B₀ : PageFunction c → ℝ}
    (h0 : discMeans B₀ u 0 (Prod.map Weight.velocity id k) ≠ 0) :
    ∃ A : ℝ, ‖Q‖ ≤ A ∧ ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 1),
      ∃ θ : SquarePaths (IntervalFunctions g 0 1) →L[ℝ] Fin 1 → ℝ, ‖θ‖ ≤ A ∧
        (∀ {α β : ℝ} {f : ℂ → EuclideanSpace ℂ (Fin g)}
          {v : SquarePaths (IntervalFunctions g α β)}, α ≤ 0 → 1 ≤ β → AEStronglyMeasurable f →
          IsPlanePath f v → θ ((changeInterval α β 0 1).compLpL 2 volume v) 0 =
            ∫ ζ : ℂ, ⟪(C.re ζ.re * C.im ζ.im) • C.direction,
              pointVelocity D.chart C.chart C.center C.radius
                ((ζ.re, ζ.im), CR.rep D.curve (ζ.re, ζ.im))
                (G (ζ.re, ζ.im) (f (q.1 + q.2 * ζ)).ofLp)⟫) ∧
        let T := (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 Q) θ).coprod
          (0 : (Fin 0 → ℝ) →L[ℝ] _)
        T.IsInvertible ∧ (∀ x, ‖x‖ ≤ A * ‖T x‖) ∧ τ s t T =
          (if 0 < discMeans B₀ u 0 (Prod.map Weight.velocity id k) then -1 else 1) * ε := by
  obtain ⟨A, hA⟩ := exists_clockForm D C hG h (hτ.isSignedLine.orients s t)
    (isSliceTerm_pageStripTerm hQ) (subset_hull _ ⟨_, by simpa using hs, by simpa using ht, rfl⟩)
    hk hk' h0
  refine ⟨max ‖Q‖ A, le_max_left _ _, hA.mono fun q hq => ?_⟩
  obtain ⟨θ, hθ, h1, h2, h3, h4⟩ := hq
  have h5 : (clockOperator (timeGreen (intervalInverse 0 1)) (pageStripTerm 0 1 Q) θ).coprod
      (0 : (Fin 0 → ℝ) →L[ℝ] _) = clockOperator (timeGreen (intervalInverse 0 1))
        (pageStripTerm 0 1 Q) θ ∘L .fst ℝ _ (Fin 0 → ℝ) :=
    ContinuousLinearMap.ext fun x => add_zero _
  refine ⟨θ, hθ.trans (le_max_right _ _), h1, h5 ▸ h3, fun x => ?_, h5 ▸ h4⟩
  rw [h5]
  have h6 : ‖x‖ = ‖x.1‖ := by
    rw [Prod.norm_def, Subsingleton.elim x.2 0, norm_zero, max_eq_left (norm_nonneg _)]
  rw [h6]
  exact (h2 x.1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end SeibergWitten.HeegaardPlug
