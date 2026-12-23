/-
Necks at the scale of the surgery from limits at horn points.
-/
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornNeck
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.HornSequence
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.NotPositive

/-!
# Necks at the scale of the surgery

Blow-ups at the scale `h⁻²` at horn points of bubbling-off solutions have kappa solutions as
limits; such a limit is a round cylinder, so the points are eventually centres of necks of every
quality.

* `Riemannian.Surgery.exists_necks_of_horn_limits`: necks from the limits.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)
open KappaSolutions

universe u

/-- At horn points the canonical neighbourhoods reach below the scale `h⁻²`. -/
theorem eventually_horn_cover {P : ℕ → SurgeryParams} {S : ℕ → Stage.{u}}
    {H : ∀ k, History (S k)} {x : ∀ k, (S k).space.carrier} {ε C r : ℝ} (hr : 0 < r)
    (hdata : ∀ k, (P k).ε = ε ∧ (P k).C = C ∧ (P k).r = r ∧ 0 < (P k).h)
    (hcn : ∀ k b, (H k).CanonicalBefore (P k) b)
    (hbetween : ∀ k, IsBetween ((S k).metric (S k).finish) (2 * (r ^ 2)⁻¹) ((P k).Θ / 2)
      ((P k).h ^ 2)⁻¹ (x k)) :
    ∀ᶠ k in atTop, 0 < 2 * (r ^ 2)⁻¹ ∧
      (∀ y, 2 * (r ^ 2)⁻¹ < scal ((S k).metric (S k).finish) y →
        IsNeckCentre ((S k).metric (S k).finish) ε y ∨
        IsCapPoint ((S k).metric (S k).finish) ε (max C 1) y ∨
        IsPositiveComponentPoint ((S k).metric (S k).finish) (max C 1) y) ∧
      IsBetween ((S k).metric (S k).finish) (2 * (r ^ 2)⁻¹) ((P k).Θ / 2) ((P k).h ^ 2)⁻¹
        (x k) := by
  refine Eventually.of_forall fun k => ⟨by positivity, fun y hy => ?_, hbetween k⟩
  obtain ⟨hε, hC, hrP, -⟩ := hdata k
  have hcan : HasCanonicalNeighbourhoods ((S k).metric (S k).finish) (P k).ε (P k).C (P k).r :=
    (hcn k ((S k).finish + 1)).last (right_mem_Icc.2 (S k).start_lt_finish.le) (lt_add_one _)
  rw [hε, hC, hrP] at hcan
  have hr2 : 0 < (r ^ 2)⁻¹ := inv_pos.2 (pow_pos hr 2)
  exact (hcan.mono le_rfl (le_max_left C 1) hr le_rfl y (by linarith)).1

/-- **Necks from limits at horn points.**  Assume that in every sequence of horn points a
subsequence of the solutions rescaled by `h⁻²` tends to the last slice of a kappa solution.  Then
for small `h` and a large ratio `D` of `Θ` and `h⁻²` the horn points are centres of necks of any
quality asked. -/
theorem exists_necks_of_horn_limits
    (hkappa : ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C > (0 : ℝ),
      ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀, ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀,
      ∀ (P : ℕ → SurgeryParams) (S : ℕ → Stage.{u}) (H : ∀ k, History (S k))
        (x : ∀ k, (S k).space.carrier),
        (∀ k, (H k).IsBubblingOff (P k)) →
        (∀ k, (P k).ε = ε ∧ (P k).C = C ∧ (P k).r = r ∧ (P k).δ = δ ∧ 0 < (P k).h) →
        (∀ k b, (H k).CanonicalBefore (P k) b) → (∀ k, (H k).IsNoncollapsed κ 1) →
        Tendsto (fun k => (P k).h) atTop (𝓝 0) →
        Tendsto (fun k => (P k).Θ * (P k).h ^ 2) atTop atTop →
        Tendsto (fun k => ((P k).h ^ 2)⁻¹ * (S k).finish) atTop atTop →
        (∀ k, scal ((S k).metric (S k).finish) (x k) = ((P k).h ^ 2)⁻¹) →
        (∀ k, IsBetween ((S k).metric (S k).finish) (2 * (r ^ 2)⁻¹) ((P k).Θ / 2)
          ((P k).h ^ 2)⁻¹ (x k)) →
        ∃ (φ : ℕ → ℕ) (X : Type) (_ : MetricSpace X) (_ : ConnectedSpace X) (_ : ProperSpace X)
          (_ : ChartedSpace (Space 3) X) (_ : IsManifold (𝓡 3) ∞ X) (_ : MeasurableSpace X)
          (_ : BorelSpace X)
          (gX : ℝ → ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
            (fun y : X => TangentSpace (𝓡 3) y))
          (p : X) (F : ∀ i, X → (S (φ i)).space.carrier) (κ' : ℝ),
          StrictMono φ ∧ IsKappaSolution κ' gX ∧
          (letI : RiemannianBundle (fun y : X => TangentSpace (𝓡 3) y) :=
              ⟨(gX 0).toRiemannianMetric⟩
            ∀ a b : X, Manifold.riemannianEDist (𝓡 3) a b = ENNReal.ofReal (dist a b)) ∧
          IsPointedLimit atTop
            (fun i => scaleMetric ((S (φ i)).metric (S (φ i)).finish) ((P (φ i)).h ^ 2)⁻¹)
            (fun i => x (φ i)) (gX 0) p F) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ κ > (0 : ℝ), ∀ C > (0 : ℝ),
      ∃ r₀ > (0 : ℝ), ∀ r ∈ Ioc 0 r₀,
      ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ δ₁ > (0 : ℝ), ∃ D > (0 : ℝ), ∃ h₀ > (0 : ℝ),
      ∀ P : SurgeryParams, P.ε = ε → P.C = C → P.r = r → P.δ = δ → 0 < P.h → P.h ≤ h₀ →
        D * (P.h ^ 2)⁻¹ ≤ P.Θ →
      ∀ {S : Stage.{u}} {H : History S}, H.IsBubblingOff P → (∀ b, H.CanonicalBefore P b) →
        H.IsNoncollapsed κ 1 →
        S.finish < P.T → (∃ x, scal (S.metric S.finish) x = P.Θ) →
        ∀ x z (Y : Set S.space.carrier), scal (S.metric S.finish) x = (P.h ^ 2)⁻¹ →
          scal (S.metric S.finish) z ≤ 2 * (P.r ^ 2)⁻¹ →
          x ∈ closure (connectedComponentIn
            {y | scal (S.metric S.finish) y < (P.h ^ 2)⁻¹} z) → IsPreconnected Y →
          (∀ z', scal (S.metric S.finish) z' ≤ 2 * (P.r ^ 2)⁻¹ → Disjoint (closure
            (connectedComponentIn {y | scal (S.metric S.finish) y < (P.h ^ 2)⁻¹} z')) Y) →
          (∃ y ∈ Y, P.Θ / 2 ≤ scal (S.metric S.finish) y) → x ∈ closure Y →
          ∃ Q φ, IsNeck (S.metric S.finish) δ₁ Q φ ∧ ∃ y : Space 3, ‖y‖ = 1 ∧ φ y = x := by
  obtain ⟨ε₁, hε₁, hneck⟩ := exists_eventually_isNeck_of_limit.{u, 0}
  obtain ⟨ε₂, hε₂, hkappa⟩ := hkappa
  refine exists_necks_of_horn_sequences ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε κ hκ C hC => ?_⟩
  obtain ⟨r₀, hr₀, hkappa⟩ := hkappa ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ κ hκ C hC
  refine ⟨r₀, hr₀, fun r hr => ?_⟩
  obtain ⟨δ₀, hδ₀, hkappa⟩ := hkappa r hr
  refine ⟨δ₀, hδ₀, fun δ hδ P S H x hH hdata hcn hnc h0 hrat htime hx hbetween δ₁ hδ₁ => ?_⟩
  obtain ⟨φ, X, _, _, _, _, _, _, _, gX, p, F, κ', hφ, hsol, hd, hF⟩ :=
    hkappa δ hδ P S H x hH hdata hcn hnc h0 hrat htime hx hbetween
  have hh : ∀ k, 0 < ((P k).h ^ 2)⁻¹ := fun k => inv_pos.2 (pow_pos (hdata k).2.2.2.2 2)
  have hcover := eventually_horn_cover hr.1
    (fun k => ⟨(hdata k).1, (hdata k).2.1, (hdata k).2.2.1, (hdata k).2.2.2.2⟩) hcn hbetween
  have ha : Tendsto (fun k => 2 * (r ^ 2)⁻¹ / ((P k).h ^ 2)⁻¹) atTop (𝓝 0) := by
    simpa using (h0.pow 2).const_mul (2 * (r ^ 2)⁻¹)
  have hb : Tendsto (fun k => (P k).Θ / 2 / ((P k).h ^ 2)⁻¹) atTop atTop := by
    refine (hrat.atTop_div_const two_pos).congr fun k => ?_
    rw [div_inv_eq_mul]
    ring
  obtain ⟨i, hi⟩ := (hneck (M := fun i => (S (φ i)).space.carrier) (C := max C 1)
    (hε.2.trans (min_le_left _ _)) (le_max_right _ _) (fun i => hh (φ i))
    (fun i => (S (φ i)).space.orientable) (hasCylinderRigidity κ') hsol hd hF
    (hφ.tendsto_atTop.eventually hcover) (ha.comp hφ.tendsto_atTop) (hb.comp hφ.tendsto_atTop)
    δ₁ hδ₁).exists
  exact ⟨φ i, hi⟩

end Riemannian.Surgery

end
