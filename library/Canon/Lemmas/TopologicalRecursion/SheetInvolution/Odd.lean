/-
The Bergman kernel and the forms of the topological recursion under involutions.
-/
import Canon.Lemmas.FurtherTheory.GenusOne.Bergman
import Canon.Lemmas.TopologicalRecursion.SheetInvolution.Pullback
import Canon.Lemmas.TopologicalRecursion.Symmetry.RootCoordinate

/-!
# Odd forms

An involution that acts as `-1` on the holomorphic forms preserves the Bergman kernel.  If it
exchanges the sheets of the curve, the forms of the topological recursion are odd under it.

## Main results

* `TopologicalRecursion.ActsAsNeg.bergman_eq`: the Bergman kernel.
* `TopologicalRecursion.pullForm_evenForm`: the forms of the recursion.
-/

noncomputable section

open Filter Set
open FurtherTheory.RiemannRelations
open scoped Topology Manifold ContDiff Real

namespace TopologicalRecursion

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {κ : X → X} {K : X → X → ℂ}

omit [CompactSpace X] [ConnectedSpace X] in
/-- The pull-back of a form with a double pole has a double pole. -/
theorem hasDoublePole_pullForm (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ) (h2 : Function.Involutive κ) {p : X}
    {w : X → ℂ} (hw : HasDoublePole w (κ p) 1) :
    HasDoublePole (fun q => pullForm κ w q * deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p)) p 1 := by
  have e : ∀ q z, chartCoeff (fun q => pullForm κ w q * deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p))
      q z = chartCoeff (pullForm κ w) q z * deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p) :=
    fun q z => mul_right_comm _ _ _
  have h0 : deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p) ≠ 0 :=
    right_ne_zero_of_mul_eq_one (deriv_inCharts_mul hκ h2 p)
  have h1 := analyticAt_inCharts hκ p
  refine ⟨fun q hq => ?_, ?_⟩
  · exact ((analyticAt_chartCoeff_pullForm hκ (hw.1 (κ q) (h2.injective.ne hq))).mul
      analyticAt_const).congr (Eventually.of_forall fun z => (e q z).symm)
  obtain ⟨F, hF, h3⟩ := hw.2
  rw [← inCharts_self] at hF h3
  obtain ⟨G, hG, h4⟩ := FurtherTheory.GenusOne.exists_analyticAt_doublePole h1 h0
  refine ⟨fun z => G z + F (inCharts κ p z) * deriv (inCharts κ p) z *
    deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p),
    hG.add (((hF.comp h1).mul h1.deriv).mul analyticAt_const), ?_⟩
  filter_upwards [h4, (h1.differentiableAt.hasDerivAt.tendsto_nhdsNE h0).eventually h3,
    mem_nhdsWithin_of_mem_nhds (eventually_chartCoeff_pullForm hκ w p)] with z h5 h6 h7
  rw [e, h7, h6]
  linear_combination h5

/-- **The Bergman kernel under an involution** that acts as `-1` on the holomorphic forms. -/
theorem ActsAsNeg.bergman_eq (h : ActsAsNeg η κ) (hη : IsPeriodData A B η τ)
    (hK : IsNormalised hη.isMarking K) (hκ : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω κ)
    (h2 : Function.Involutive κ) {p q : X} (hpq : p ≠ q) :
    pullForm κ (K (κ p)) q * deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p) = K p q := by
  obtain ⟨Q, hQ, h3⟩ := FurtherTheory.Marking.exists_isSymm_eq_add hη hK (K' := fun p q =>
      pullForm κ (K (κ p)) q * deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p))
    (fun p q => by simp only [pullForm, hK.symm (κ p)]; ring)
    fun p => hasDoublePole_pullForm hκ h2 (FurtherTheory.Marking.hasDoublePole hK (κ p))
  have h4 : ∀ i q, η i (κ q) * deriv (inCharts κ q) (extChartAt 𝓘(ℂ) q q) = -η i q := fun i q =>
    congrFun (h.pullForm_eq_neg hη hκ i) q
  have h5 := h3 p q hpq
  have h6 := h3 (κ p) (κ q) (h2.injective.ne hpq)
  have h7 : (∑ i, ∑ k, η i (κ p) * Q i k * η k (κ q)) *
      (deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p) * deriv (inCharts κ q) (extChartAt 𝓘(ℂ) q q)) =
        ∑ i, ∑ k, η i p * Q i k * η k q := by
    simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    linear_combination (Q i k * η k (κ q) * deriv (inCharts κ q) (extChartAt 𝓘(ℂ) q q)) * h4 i p -
      Q i k * η i p * h4 k q
  have h8 := deriv_inCharts_mul hκ h2 p
  have h9 := deriv_inCharts_mul hκ h2 q
  simp only [pullForm, h2 p, h2 q] at h5 h6 ⊢
  generalize deriv (inCharts κ p) (extChartAt 𝓘(ℂ) p p) = a at *
  generalize deriv (inCharts κ q) (extChartAt 𝓘(ℂ) q q) = b at *
  generalize deriv (inCharts κ (κ q)) (extChartAt 𝓘(ℂ) (κ q) (κ q)) = b' at *
  linear_combination 1 / 2 * h5 - 1 / 2 * (a * b) * h6 - (π * Complex.I) * h7 +
    1 / 2 * K p q * (b' * b) * h8 + 1 / 2 * K p q * h9

variable {x ℓ : X → ℂ} {d : ℕ} {S : EynardOrantin.SpectralCurve x ℓ A B d} {j : X → X}
  {a : S.ramification}

/-- In the square root coordinate the pull-back along the exchange of the sheets changes the sign of
the coordinate. -/
theorem eventually_rootCoeff_pullForm (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω j) (ha : j a = a)
    (h : ∀ᶠ ζ in 𝓝 0, j ((extChartAt 𝓘(ℂ) a.1).symm (Symmetry.rootParam S a ζ)) =
      (extChartAt 𝓘(ℂ) a.1).symm (Symmetry.rootParam S a (-ζ))) (φ : X → ℂ) :
    ∀ᶠ ζ in 𝓝 0, Symmetry.rootCoeff S a (pullForm j φ) ζ = -Symmetry.rootCoeff S a φ (-ζ) := by
  have hlim := Symmetry.tendsto_rootParam S a
  have hneg : Tendsto (fun ζ : ℂ => -ζ) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' continuous_neg _ _ neg_zero
  have h1 : ∀ᶠ ζ in 𝓝 0, inCharts j a (Symmetry.rootParam S a ζ) = Symmetry.rootParam S a (-ζ) := by
    filter_upwards [h, (hlim.comp hneg).eventually
      (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) a.1)] with ζ h1 h3
    rw [inCharts, Function.comp_apply, Function.comp_apply, h1, ha]
    exact (extChartAt 𝓘(ℂ) a.1).right_inv h3
  filter_upwards [h1.eventually_nhds, hlim.eventually (eventually_chartCoeff_pullForm hj φ a),
    hlim.eventually (analyticAt_inCharts hj a.1).eventually_analyticAt,
    (Symmetry.analyticAt_rootParam S a).eventually_analyticAt,
    hneg.eventually (Symmetry.analyticAt_rootParam S a).eventually_analyticAt] with ζ h1 h3 h4 h5 h6
  have h7 := (h4.differentiableAt.hasDerivAt.comp ζ h5.differentiableAt.hasDerivAt).unique
    ((h6.differentiableAt.hasDerivAt.comp ζ (hasDerivAt_neg ζ)).congr_of_eventuallyEq h1)
  rw [Symmetry.rootCoeff, h3, h1.self_of_nhds, ha, mul_assoc, h7, Symmetry.rootCoeff]
  ring

/-- **The forms of the recursion are odd** under the exchange of the sheets. -/
theorem pullForm_evenForm (hη : IsPeriodData A B η τ) (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω j)
    (h2 : Function.Involutive j) (hjη : ActsAsNeg η j) (i : S.ramification × ℕ) (ha : j i.1 = i.1)
    (h : ∀ᶠ ζ in 𝓝 0, j ((extChartAt 𝓘(ℂ) i.1.1).symm (Symmetry.rootParam S i.1 ζ)) =
      (extChartAt 𝓘(ℂ) i.1.1).symm (Symmetry.rootParam S i.1 (-ζ))) {p : X} (hp : p ≠ i.1) :
    pullForm j (Symmetry.evenForm S i) p = -Symmetry.evenForm S i p := by
  have h3 : j p ≠ i.1 := fun e => hp (by rw [← h2 p, e, ha])
  set D := deriv (inCharts j p) (extChartAt 𝓘(ℂ) p p)
  have h1 : Symmetry.rootCoeff S i.1 (S.bergman p) =ᶠ[𝓝 0]
      fun ζ => -D * Symmetry.rootCoeff S i.1 (S.bergman (j p)) (-ζ) := by
    have h4 : ∀ᶠ ζ in 𝓝 0, (extChartAt 𝓘(ℂ) i.1.1).symm (Symmetry.rootParam S i.1 ζ) ≠ p :=
      ((continuousAt_extChartAt_symm (I := 𝓘(ℂ)) i.1.1).tendsto.comp
        (Symmetry.tendsto_rootParam S i.1)).eventually (isOpen_ne.mem_nhds (by
          rw [extChartAt_to_inv]
          exact hp.symm))
    filter_upwards [h4, eventually_rootCoeff_pullForm hj ha h (S.bergman (j p))] with ζ h4 h5
    rw [neg_mul, mul_comm, ← neg_mul, ← h5, Symmetry.rootCoeff, Symmetry.rootCoeff, chartCoeff,
      chartCoeff, ← hjη.bergman_eq hη S.isNormalised hj h2 h4.symm]
    ring
  have h5 : AnalyticAt ℂ (Symmetry.rootCoeff S i.1 (S.bergman (j p))) 0 :=
    Symmetry.analyticAt_rootCoeff (S.isNormalised.analyticAt _ _ h3.symm)
  have h7 : ∀ q, Symmetry.evenForm S i q =
      taylorCoeff 0 (2 * i.2) (Symmetry.rootCoeff S i.1 (S.bergman q)) :=
    fun q => PowerSeries.coeff_mk _ _
  have h6 : Symmetry.evenForm S i p = -D * Symmetry.evenForm S i (j p) := by
    rw [h7, h7, taylorCoeff_congr h1, taylorCoeff_const_mul (AnalyticAt.fun_comp
      (f := fun ζ : ℂ => -ζ) (by rwa [neg_zero]) analyticAt_id.neg), taylorCoeff, taylorCoeff,
      iteratedDeriv_comp_neg]
    simp
  rw [pullForm, h6]
  ring

end TopologicalRecursion

end
