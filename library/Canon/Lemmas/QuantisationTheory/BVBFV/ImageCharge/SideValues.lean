/-
The limits at the seam of the forms on the two sides of it.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarSmooth
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CrossLeaf
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.SideData

/-!
# The values of the sides at the seam

A smooth form of a piece, and a representative carried to it across the seam, are in collar
coordinates one side of a form regular along the strata.  When the flux of the propagator through a
half sphere about a seam point is one, the representative carried across tends on tangential
vectors to the representative on the seam, so it continues the one it comes from.

## Main results

* `QuantisationTheory.BVBFV.hasSideLimit_collarForm_smooth`: a smooth form.
* `QuantisationTheory.BVBFV.hasSideLimit_crossLeafA`, `hasSideLimit_crossLeafB`: a representative
  carried across.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {δ : ℝ} {U : Set (SeamVector n)} {ι' : Type*}
  {b : Basis ι' ℝ (SeamVector n)}

/-- Being one side depends only on the values at positive height. -/
theorem _root_.QuantisationTheory.BVBFV.SeamRegularisation.HasSideLimit.congr
    {G G' : SeamVector n × (Unit → ℝ) → (SeamVector n × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ}
    {L : SeamVector n → SeamVector n [⋀^Fin q]→L[ℝ] ℝ} (hU : IsOpen U)
    (h : HasSideLimit b U δ G L) (hG : EqOn G' G (U ×ˢ univ.pi fun _ => Ioi 0)) :
    HasSideLimit b U δ G' L := by
  have hO : IsOpen (U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ)) :=
    hU.prod (isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi)
  have hev : ∀ v, ∀ z ∈ U ×ˢ univ.pi fun _ : Unit => Ioi (0 : ℝ),
      (fun z => G' z v) =ᶠ[𝓝 z] fun z => G z v := fun v z hz =>
    eventually_of_mem (hO.mem_nhds hz) fun y hy => by beta_reduce; rw [hG hy]
  refine ⟨h.smooth.congr hG, fun w r => (h.order w r).congr hU fun z hz => ?_,
    fun w r => (h.order_heightDeriv w r).congr hU fun z hz => ?_, fun w u hu => ?_⟩
  · beta_reduce; rw [hG hz]
  · simp only [heightDeriv, (hev _ z hz).fderiv_eq]
  · refine (h.tendsto w u hu).congr' (eventually_mem_nhdsWithin.mono fun a ha => ?_)
    beta_reduce
    rw [hG ⟨hu, fun _ _ => ha⟩]

/-- A form with positive orders everywhere, tending to `ℓ`, is one side. -/
theorem hasSideLimit_of_seam
    {G : SeamVector n × (Unit → ℝ) → (SeamVector n × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ}
    {ℓ : (Fin q → SeamVector n) → SeamVector n → ℝ}
    {L : SeamVector n → SeamVector n [⋀^Fin q]→L[ℝ] ℝ} (hδ : 0 < δ)
    (h : ContDiffOn ℝ ∞ G (univ ×ˢ univ.pi fun _ => Ioi 0) ∧
      (∀ {δ : ℝ} {m : ℕ}, 0 < δ → ∀ v, HasOrder univ m (fun _ => δ) fun z => G z v) ∧
      ∀ v : Fin q → SeamVector n,
        (∀ {δ : ℝ} {m : ℕ}, 0 < δ → HasOrder univ m (fun _ => δ)
          (heightDeriv fun z => G z fun i => (v i, 0))) ∧
        ∀ a, Tendsto (fun t => G (a, fun _ => t) fun i => (v i, 0)) (𝓝[>] 0) (𝓝 (ℓ v a)))
    (hℓ : ∀ a ∈ U, ∀ v, ℓ v a = L a v) : HasSideLimit b U δ G L where
  smooth := h.1.mono (prod_mono (subset_univ U) subset_rfl)
  order _ r := (h.2.1 (m := r) hδ _).mono (subset_univ U)
  order_heightDeriv w r := ((h.2.2 fun i => b (w i)).1 (m := r) hδ).mono (subset_univ U)
  tendsto w u hu := hℓ u hu (fun i => b (w i)) ▸ (h.2.2 fun i => b (w i)).2 u

variable {Q : PolarisedManifold n} {x₀ : Q.M} {Φ : PointVector n → PointVector n}
  {κ : PointVector n → ℝ}

/-- The form in collar coordinates depends only on the values at the points of the coordinates. -/
theorem collarForm_congr {χ χ' : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    {z : SeamVector n × (Unit → ℝ)}
    (h : κ (collarPointMap z) ≠ 0 →
      χ ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (collarPointMap z))) =
        χ' ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (collarPointMap z)))) :
    collarForm κ x₀ Φ χ z = collarForm κ x₀ Φ χ' z := by
  rw [collarForm, collarForm]
  by_cases hκ : κ (collarPointMap z) = 0
  · simp only [hκ, zero_smul]
  · exact congrArg (fun ξ : PointVector n [⋀^Fin q]→L[ℝ] ℝ => κ (collarPointMap z) •
      ξ.compContinuousLinearMap ((collarTangent x₀ Φ (collarPointMap z)).comp collarPointMap))
      (h hκ)

/-- The form in collar coordinates is linear in the form. -/
theorem collarForm_sum_smul {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (χ : ι → (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (z : SeamVector n × (Unit → ℝ)) :
    collarForm κ x₀ Φ (fun x => ∑ i ∈ s, a i • χ i x) z =
      ∑ i ∈ s, a i • collarForm κ x₀ Φ (χ i) z := by
  let u := collarPointMap z
  let A := (collarTangent x₀ Φ u).comp collarPointMap
  let T : (PointVector n [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ]
      (SeamVector n × (Unit → ℝ)) [⋀^Fin q]→L[ℝ] ℝ :=
    κ u • ContinuousAlternatingMap.compContinuousLinearMapCLM A
  refine (map_sum T (fun i => a i • (show PointVector n [⋀^Fin q]→L[ℝ] ℝ from
    χ i ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u)))) s).trans ?_
  exact Finset.sum_congr rfl fun i _ => T.map_smul _ _

/-- The form in collar coordinates of a multiple. -/
theorem collarForm_smul (a : ℝ) (χ : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (z : SeamVector n × (Unit → ℝ)) :
    collarForm κ x₀ Φ (fun x => a • χ x) z = a • collarForm κ x₀ Φ χ z := by
  simpa using collarForm_sum_smul (κ := κ) (x₀ := x₀) (Φ := Φ) ({()} : Finset Unit) (fun _ => a)
    (fun _ => χ) z

variable {S : Type} [TopologicalSpace S] [ChartedSpace (SeamVector n) S]
  [IsManifold (𝓡 n) ∞ S] {j : S → Q.M} {s₀ : S} {O : Set (PointVector n)}

/-- **A smooth form is one side**, with its pull-back to the seam as limit. -/
theorem hasSideLimit_collarForm_smooth
    {χ : (x : Q.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} (hδ : 0 < δ)
    (hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) χ) (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    (hO : IsOpen O) (hΦ : ContDiffOn ℝ ∞ Φ O)
    (hmem : ∀ u ∈ O, 0 ≤ u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target)
    (hseam : ∀ a, seamInclusion a ∈ O → a ∈ (extChartAt (𝓡 n) s₀).target ∧
      (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ (seamInclusion a)) =
        j ((extChartAt (𝓡 n) s₀).symm a))
    (hκ : ContDiff ℝ ∞ κ) (hκO : tsupport κ ⊆ O) (hκ1 : ∀ a ∈ U, κ (seamInclusion a) = 1) :
    HasSideLimit b U δ (collarForm κ x₀ Φ χ)
      (Manifold.formInChartB (𝓡 n) s₀ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) j χ)) :=
  hasSideLimit_of_seam hδ (collarForm_smooth_seam hχ hj hO hΦ hmem hseam hκ hκO)
    fun a ha v => by beta_reduce; rw [hκ1 a ha, one_mul]

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {W : Set (SeamVector n)} {T : Set (PointVector n)}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}

/-- **A representative of the first piece carried to the second continues it.** -/
theorem hasSideLimit_crossLeafA {s₀ : G.S} (hδ : 0 < δ) (hU : IsOpen U) (r : c₁.gaugeData.Res)
    (hL : IsPolarLeg s₀ id W T
      (collarLeg c₂.gaugeData.eta (seamPointSnd G) (seamPointSnd G s₀) Φ) A)
    (hT : ∀ u ∈ T, 0 < u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).target ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).symm (Φ u) ∉ range (seamPointSnd G))
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκT : tsupport κ ⊆ T)
    (hκ1 : ∀ a ∈ U, κ (seamInclusion a) = 1)
    (hflux : ∀ a ∈ U, seamParameterSign G.seamOrientation s₀ id a * ((-1) ^ n *
      ∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ *
        A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
          fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) = 1) :
    HasSideLimit b U δ
      (collarForm κ (seamPointSnd G s₀) Φ fun x => ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg r + 1))) •
        seamFibre G.seamOrientation (c₁.gaugeData.deg r) (crossLeafA G c₁ c₂ r x))
      (Manifold.formInChartB (𝓡 n) s₀
        (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r))) := by
  set χ₀ := Manifold.formInChartB (𝓡 n) s₀
    (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r))
  have hs : ((-1 : ℝ) ^ (n * c₁.gaugeData.deg r)) * (-1) ^ (n * c₁.gaugeData.deg r) = 1 := by
    rw [← mul_pow]; simp
  have h0 := hasSideLimit_of_seam (b := b) hδ
    (hL.crossLeafA_seam G c₁ c₂ r hT hκ hκc hκT)
    (L := fun a => ((-1 : ℝ) ^ (n * c₁.gaugeData.deg r) * (-1) ^ n) • χ₀ a) fun a ha v => by
      beta_reduce
      rw [hκ1 a ha, one_mul, ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hf := hflux a ha
      generalize (∫ b : EuclideanSpace ℝ (Fin n), _ : ℝ) = I₀ at hf ⊢
      have hn : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
      linear_combination ((-1 : ℝ) ^ (n * c₁.gaugeData.deg r) * (-1) ^ n * χ₀ a v) * hf -
        (seamParameterSign G.seamOrientation s₀ id a * (-1) ^ (n * c₁.gaugeData.deg r) * I₀ *
          χ₀ a v) * hn
  have h1 := h0.const_smul hU ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg r + 1)))
  have hL₀ : (fun a => ((-1 : ℝ) ^ (n * (c₁.gaugeData.deg r + 1))) •
      ((-1 : ℝ) ^ (n * c₁.gaugeData.deg r) * (-1) ^ n) • χ₀ a) = χ₀ := funext fun a => by
    rw [smul_smul, mul_add, mul_one, pow_add]
    have hn : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    rw [mul_mul_mul_comm, hs, hn, mul_one, one_smul]
  rw [hL₀] at h1
  exact h1.congr hU fun z _ => collarForm_smul _ _ z

/-- **A representative of the second piece carried to the first continues it.** -/
theorem hasSideLimit_crossLeafB {s₀ : G.S} (hδ : 0 < δ) (r : c₂.gaugeData.Res)
    (hL : IsPolarLeg s₀ id W T
      (collarLeg (transposeForm c₁.gaugeData.eta) (seamPointFst G) (seamPointFst G s₀) Φ) A)
    (hT : ∀ u ∈ T, 0 < u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).target ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).symm (Φ u) ∉ range (seamPointFst G))
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκT : tsupport κ ⊆ T)
    (hκ1 : ∀ a ∈ U, κ (seamInclusion a) = 1)
    (hflux : ∀ a ∈ U, seamParameterSign G.seamOrientation s₀ id a *
      (∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ *
        A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
          fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) = 1) :
    HasSideLimit b U δ
      (collarForm κ (seamPointFst G s₀) Φ fun y =>
        seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r y))
      (Manifold.formInChartB (𝓡 n) s₀
        (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r))) :=
  hasSideLimit_of_seam hδ (hL.crossLeafB_seam G c₁ c₂ r hT hκ hκc hκT) fun a ha v => by
    beta_reduce
    have hf := hflux a ha
    rw [hκ1 a ha, one_mul, ← mul_assoc, hf, one_mul]

end QuantisationTheory.BVBFV

end
