/-
The variation of the series under a change of framing.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.DiagonalRate
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingVariation.RotationNumber
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingVariation.Transgression
import Canon.Lemmas.Manifold3.KKT.Reduction
import Canon.Lemmas.Manifold3.KKT.Variation

/-!
# The change of framing moves the logarithm by the anomaly

For two framings standard at infinity a propagator of the first extends to the family of the
change between them, which ends at a propagator of the second.  If a family moves the logarithm
by the diagonal rate of its data, and the rate of the data of a change is a multiple of the
coefficients of the anomaly with time integral `K ∫ tr (a ∧ a ∧ a)` over the rotation factor,
then the logarithm moves by `((p' - p) / 4) δ` with `δ` the anomaly times `96 π² K`.

## Main results

* `Manifold3.KKT.hasFramingVariation_of`
-/

open Set Filter Manifold MeasureTheory Jacobi Jacobi.Diagram
open scoped Manifold ContDiff Topology
open Jacobi.Convergence (tripleDet)

noncomputable section

namespace Manifold3.KKT

variable {M : BordismB.ClosedOrientedManifold 3} {K : ℝ}

/-- **The variation under a change of framing**, from the variation along a family and the rate
of the data of a change. -/
theorem hasFramingVariation_of
    (huniq : ∀ e r σ p₁ p₂, IsAsymptoticFramingNumber M.orientation e r σ p₁ →
      IsAsymptoticFramingNumber M.orientation e r σ p₂ → p₁ = p₂)
    (hlog : ∀ e r τ τ' η η' B Ω, IsFamily M.orientation e r τ B Ω →
      IsPropagator M.orientation e r τ η → IsPropagator M.orientation e r τ' η' →
      (∀ x y : M.carrier, x ≠ y → slice Ω 0 (x, y) = η (x, y)) →
      (∀ x y : M.carrier, x ≠ y → slice Ω 1 (x, y) = η' (x, y)) →
      ∀ c : ℝ → ∀ n, Diagram (Fin (2 * n)) Empty → ℝ,
        (∀ t n, ∀ D ∈ connectedGraphs (2 * n),
          IsIntegralOverConfigurations M.orientation (diagonalForm B D t) (c t n D)) →
        HasLogVariation M.orientation η η' (fun t n D => -(c t n D)))
    (hrate : ∀ rows : M.carrier → Fin 3 → R3,
      (∀ x, 0 < tripleDet (rows x 0) (rows x 1) (rows x 2)) →
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → R3) ∞ rows →
      ∃ (c : ℝ → ∀ n, Diagram (Fin (2 * n)) Empty → ℝ) (rate : ℝ → ℝ),
        (∀ t n, ∀ D ∈ connectedGraphs (2 * n),
          IsIntegralOverConfigurations M.orientation (diagonalForm (framingData rows) D t)
            (c t n D)) ∧
        (∀ t n, ∀ D ∈ connectedGraphs (2 * n), c t n D = rate t * graphCoefficient D) ∧
        ∫ t in (0 : ℝ)..1, rate t =
          K * Manifold.integral (𝓡 3) M.orientation (cubeTraceForm (turningFactor rows))) :
    HasFramingVariation ((96 * Real.pi ^ 2 * K) • anomalySeries) M := by
  intro e r τ τ' η p p' hη hs' hp hp'
  have hs := hη.1
  obtain ⟨Ω, hΩ, h0, hη'⟩ := exists_isFamily_framingData hs' hη
  obtain ⟨c, rate, hc, hcoef, hint⟩ :=
    hrate _ (tripleDet_changeRows hs hs') (contMDiff_changeRows hs hs')
  refine ⟨slice Ω 1, hη', fun Z Z' hZ hZ' d => ?_⟩
  have h := log_eq_of_hasLogVariation
    (hlog e r τ τ' η _ _ Ω hΩ hη hη' h0 (fun _ _ _ => rfl) c hc)
    (rate := fun t => -rate t) (fun t n D hD => by rw [hcoef t n D hD, neg_mul]) hZ hZ'
  rw [h, map_add, add_sub_cancel_right, map_smul, map_smul, smul_smul,
    intervalIntegral.integral_neg, hint]
  refine congrArg (· • GradedCompletion.component (Space.degreePart ℝ) d anomalySeries) ?_
  have hnum : p' - p = -(1 / (24 * Real.pi ^ 2)) * Manifold.integral (𝓡 3) M.orientation
      (cubeTraceForm (turningFactor (changeRows e τ τ'))) :=
    sub_eq_integral_turningFactor (huniq e r) hp hp'
  rw [hnum]
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

end Manifold3.KKT

end
