/-
The Pontryagin number of a framing under change of frame.
-/
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Frame
import Canon.Lemmas.Manifold3.KKT.Anomaly.FramingChange.Integral
import Canon.Manifold.FramingNumber

/-!
# Pontryagin numbers of changed framings

If `q` is a Pontryagin number of the framing `τ` of a closed three-manifold, then
`q - (24π²)⁻¹ ∫ tr (a ∧ a ∧ a)`, `a = g⁻¹ dg`, is one of `τ g`, for every smooth positive `g`; the
same holds of framings standard at infinity when `g` is one near infinity.

* `Manifold3.KKT.isFramingNumber_frameMul`: closed framings.
* `Manifold3.KKT.isAsymptoticFramingNumber_frameMul`: framings standard at infinity.
* `Manifold3.KKT.sub_eq_integral_endRatio`: the difference of the numbers of two framings.
* `Manifold3.KKT.integral_cubeTraceForm_mul`: the integral of a product of changes.
-/

open Set Filter Module Manifold MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3.KKT

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M}
  {τ τ' : (x : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) x} {g : M → EndThree}

/-- **The Pontryagin number of a changed framing.** -/
theorem isFramingNumber_frameMul (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g)
    (hdet : ∀ x, 0 < (g x).det) {q : ℝ} (hq : IsFramingNumber o τ q) :
    IsFramingNumber o (frameMul τ g)
      (q - 1 / (24 * Real.pi ^ 2) * Manifold.integral (𝓡 3) o (cubeTraceForm g)) := by
  let : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨hF, hfr, W, s, cov, hs, hsm, ⟨ε, hε, hpar⟩, rfl⟩ := hq
  have hgb := fun x => bijective_of_det_pos (hdet x)
  have hfr' := isLocalFrameOn_frameMul τ hfr hg hgb
  refine ⟨isFraming_frameMul hF hg.continuous hdet, hfr', W, s,
    changedConnection W (frameMul τ g) cov ε, hs, contMDiff_changedConnection W hfr' hε hsm,
    isParallelNearBoundary_changedConnection W hfr' hε, ?_⟩
  rw [show Manifold.integral ((𝓡∂ 1).prod (𝓡 3)) W.orientation
      (pontryaginForm (changedConnection W (frameMul τ g) cov ε)) = _ from
    integral_pontryaginForm_changedConnection hsm hfr hg hgb hε hpar]
  ring

variable {e : VecThree → M} {r : ℝ}

/-- **The Pontryagin number of a framing standard at infinity, changed away from infinity.** -/
theorem isAsymptoticFramingNumber_frameMul (hg : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ g)
    (hdet : ∀ x, 0 < (g x).det) (h1 : ∀ w, ‖w‖ < r → g (e w) = 1) {p : ℝ}
    (hp : IsAsymptoticFramingNumber o e r τ p) :
    IsAsymptoticFramingNumber o e r (frameMul τ g)
      (p - 1 / (24 * Real.pi ^ 2) * Manifold.integral (𝓡 3) o (cubeTraceForm g)) := by
  obtain ⟨hs, ρ, h, e₀, φ₀, τ₀, τ₀', σ, q, q₀, hρ, hρr, he₀, hφ₀, hi₀, hr₀, hinv, hτ₀, hfill,
    hfill₀, hq, hq₀, rfl⟩ := hp
  refine ⟨isStandardAtInfinity_frameMul hs hg hdet h1, ρ, h, e₀, φ₀, τ₀, τ₀', frameMul σ g,
    q - 1 / (24 * Real.pi ^ 2) * Manifold.integral (𝓡 3) o (cubeTraceForm g), q₀, hρ, hρr, he₀,
    hφ₀, hi₀, hr₀, hinv, hτ₀, ⟨fun x hx => ?_, fun w hw v => ?_⟩, hfill₀,
    isFramingNumber_frameMul hg hdet hq, hq₀, by ring⟩
  · refine LinearEquiv.ext fun v => ?_
    have hb := bijective_of_det_pos (hdet x)
    rw [frameMul_apply σ g hb, frameMul_apply τ g hb, hfill.1 x hx]
  · rw [frameMul_eq_self (h1 w ((mem_closedBall_zero_iff.1 hw).trans_lt hρr))]
    exact hfill.2 w hw v

omit [CompactSpace M] in
/-- The number does not see the value of the framing at the point at infinity. -/
theorem isAsymptoticFramingNumber_congr (hs' : IsStandardAtInfinity o e r τ')
    (heq : ∀ x, x ≠ e 0 → τ' x = τ x) {p : ℝ} (hp : IsAsymptoticFramingNumber o e r τ p) :
    IsAsymptoticFramingNumber o e r τ' p := by
  obtain ⟨-, ρ, h, e₀, φ₀, τ₀, τ₀', σ, q, q₀, hρ, hρr, he₀, hφ₀, hi₀, hr₀, hinv, hτ₀, hfill,
    hrest⟩ := hp
  refine ⟨hs', ρ, h, e₀, φ₀, τ₀, τ₀', σ, q, q₀, hρ, hρr, he₀, hφ₀, hi₀, hr₀, hinv, hτ₀,
    ⟨fun x hx => ?_, hfill.2⟩, hrest⟩
  rw [hfill.1 x hx, heq x fun h0 => hx ⟨0, Metric.mem_closedBall_self hρ.le, h0.symm⟩]

/-- **The difference of the Pontryagin numbers of two framings standard at infinity.** -/
theorem sub_eq_integral_endRatio
    (huniq : ∀ p₁ p₂, IsAsymptoticFramingNumber o e r τ' p₁ →
      IsAsymptoticFramingNumber o e r τ' p₂ → p₁ = p₂) {p p' : ℝ}
    (hp : IsAsymptoticFramingNumber o e r τ p) (hp' : IsAsymptoticFramingNumber o e r τ' p') :
    p' - p = -(1 / (24 * Real.pi ^ 2)) *
      Manifold.integral (𝓡 3) o (cubeTraceForm (endRatio e τ τ')) := by
  have hs := hp.1
  have hs' := hp'.1
  have h := isAsymptoticFramingNumber_congr (τ' := τ') hs'
    (fun x hx => (frameMul_endRatio hx).symm)
    (isAsymptoticFramingNumber_frameMul (contMDiff_endRatio hs hs') (det_endRatio_pos hs hs')
      (fun _ hw => endRatio_eq_one hs hs' hw) hp)
  rw [huniq p' _ hp' h]
  ring

variable {a b : M → EndThree}

/-- **The integral of a product of changes equal to one near infinity is the sum of theirs**,
once the framing so changed has one Pontryagin number. -/
theorem integral_cubeTraceForm_mul (ha : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ a)
    (hda : ∀ x, 0 < (a x).det) (ha1 : ∀ w, ‖w‖ < r → a (e w) = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ b) (hdb : ∀ x, 0 < (b x).det)
    (hb1 : ∀ w, ‖w‖ < r → b (e w) = 1) {p : ℝ} (hp : IsAsymptoticFramingNumber o e r τ p)
    (huniq : ∀ p₁ p₂, IsAsymptoticFramingNumber o e r (frameMul τ fun x => a x * b x) p₁ →
      IsAsymptoticFramingNumber o e r (frameMul τ fun x => a x * b x) p₂ → p₁ = p₂) :
    Manifold.integral (𝓡 3) o (cubeTraceForm fun x => a x * b x) =
      Manifold.integral (𝓡 3) o (cubeTraceForm a) +
        Manifold.integral (𝓡 3) o (cubeTraceForm b) := by
  have hab : ContMDiff (𝓡 3) 𝓘(ℝ, EndThree) ∞ fun x => a x * b x := ha.clm_comp hb
  have hdab : ∀ x, 0 < (a x * b x).det := fun x => by
    show 0 < LinearMap.det ((a x : VecThree →ₗ[ℝ] VecThree) * (b x : VecThree →ₗ[ℝ] VecThree))
    rw [map_mul]
    exact mul_pos (hda x) (hdb x)
  have h1 := isAsymptoticFramingNumber_frameMul hab hdab
    (fun w hw => by rw [ha1 w hw, hb1 w hw, one_mul]) hp
  have h2 := isAsymptoticFramingNumber_frameMul hb hdb hb1
    (isAsymptoticFramingNumber_frameMul ha hda ha1 hp)
  rw [frameMul_frameMul (fun x => bijective_of_det_pos (hda x))
    fun x => bijective_of_det_pos (hdb x)] at h2
  have h := huniq _ _ h1 h2
  have hc : (1 : ℝ) / (24 * Real.pi ^ 2) ≠ 0 := by positivity
  refine mul_left_cancel₀ hc ?_
  linarith

end Manifold3.KKT

end
