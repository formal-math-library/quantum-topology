/-
Coulomb gauges of trajectories.
-/
import Canon.Lemmas.MonopoleFloer.Limits.CoulombGauge
import Canon.Lemmas.MonopoleFloer.Push.GaugeLines
import Canon.Lemmas.MonopoleFloer.Reducible.GenericIrreducible

/-!
# Coulomb gauges exist

Every trajectory has a Coulomb gauge on the cylinder, and every critical class has representatives
whose one-forms are co-closed.

## Main results

* `MonopoleFloer.IsTrajectory.exists_isCoulombGauge`: gauges of trajectories.
* `MonopoleFloer.CriticalClass.IsRepresentedBy.exists_isCoulombGauge`: representatives in Coulomb
  gauge.
-/

open scoped Manifold ContDiff
open Filter Set Manifold MeasureTheory
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o}
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {q : Field Y → Field Y}

include hu hu0

/-- **Every trajectory has a Coulomb gauge.** -/
theorem IsTrajectory.exists_isCoulombGauge {a b : CriticalClass e.isFrame u q}
    {γ : ℝ → BlownUp Y} (hγ : IsTrajectory e.isFrame u q a b γ) :
    ∃ θ, IsCoulombGauge e.isFrame u γ θ := by
  obtain ⟨hγs, -, -, ⟨c₀, hc₀, h₀⟩, ⟨c₁, hc₁, h₁⟩⟩ := hγ
  obtain ⟨θ, θ₀, θ₁, hθ, hθ₀, hθ₁, hl₀, hl₁, hd₀, hd₁, hm, h2⟩ := exists_coulombGauge hu hu0
    (a := fun t => (γ t).form) hγs.1.1 hc₀.1.1.1.1 hc₁.1.1.1.1 h₀.1 h₁.1
  refine ⟨θ, hθ, fun t => ?_, h2, fun {l} hl => ?_⟩
  · refine (hasDerivAt_integral e.isFrame hθ t).unique ?_
    simpa only [hm] using hasDerivAt_const t (0 : ℝ)
  · rcases hl with rfl | rfl
    exacts [⟨θ₀, hθ₀, hl₀, hd₀⟩, ⟨θ₁, hθ₁, hl₁, hd₁⟩]

omit [ConnectedSpace Y] in
/-- **Every critical class has representatives in Coulomb gauge.** -/
theorem CriticalClass.IsRepresentedBy.exists_isCoulombGauge (hq : IsTame e.isFrame u q)
    {a : CriticalClass e.isFrame u q} {c : BlownUp Y} (hc : a.IsRepresentedBy e.isFrame u q c) :
    ∃ g ∈ gaugeGroup Y, a.IsRepresentedBy e.isFrame u q (c.gauge e.isFrame u g) ∧
      IsCoulombGauge e.isFrame u (fun _ => c.gauge e.isFrame u g) 0 := by
  obtain ⟨g, hg, h⟩ := exists_gaugeField_coclosed (he := e.isFrame) (u := u) hc.1.1.1
  have h0 (t : ℝ) (k : Fin 3) (y : Y) : frameDeriv e.toFun k ((0 : ℝ → Y → ℝ) t) y = 0 :=
    frameDeriv_fun_const e.toFun k (0 : ℝ) y
  have h1 {l : Filter ℝ} : TendsSmoothly e.toFun l (fun _ => (0 : Y → ℝ)) 0 :=
    fun w ε hε => .of_forall fun t y => by simpa using hε
  refine ⟨g, hg, hc.gauge hu hu0 hq hg, contMDiff_const, fun t => by simp, fun t y => ?_,
    fun _ => ⟨0, contMDiff_const, h1, ?_⟩⟩
  · have h2 : (fun y k => (c.gauge e.isFrame u g).form y k -
        2 * frameDeriv e.toFun k ((0 : ℝ → Y → ℝ) t) y) =
          (gaugeField e.isFrame u g (c.form, c.spinor)).1 :=
      funext fun y => funext fun k => by rw [h0, mul_zero, sub_zero]; rfl
    have h3 := congrFun h y
    rw [orbitAdjoint_zero] at h3
    rw [h2, orbitAdjoint_zero, h3]
    simp
  · simp only [Pi.zero_apply, deriv_const]
    exact h1

end MonopoleFloer
