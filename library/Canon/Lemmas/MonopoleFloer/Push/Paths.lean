/-
Convergence of paths on the blow-up, gauge transformations and translations.
-/
import Canon.Lemmas.MonopoleFloer.Push.Nearby
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits

/-!
# Limits of paths up to gauge and translation

A limit of paths on the blow-up may be changed by a gauge transformation, and all paths may be
translated together.

## Main results

* `MonopoleFloer.TendsToPath.of_mem_gaugeOrbit`,
  `MonopoleFloer.TendsToPath.exists_of_mem_unparametrisedOrbit`: other limits.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {γ δ : ℝ → BlownUp Y}

/-- The orbit of a member of an orbit. -/
theorem gaugeOrbit_eq (hu0 : ∀ x, u x ≠ 0) (h : δ ∈ gaugeOrbit (e := e) he u γ) :
    gaugeOrbit (e := e) he u δ = gaugeOrbit (e := e) he u γ := by
  have h1 := setOf_eq_setOf_iff (equivalence_gauge (he := he) hu0 ⊥) (a := γ) (b := δ)
  simp only [AddSubgroup.mem_bot, exists_eq_left, add_zero] at h1
  exact (h1.2 h).symm

/-- A path lies in its orbit. -/
theorem mem_gaugeOrbit_self (hu0 : ∀ x, u x ≠ 0) (γ : ℝ → BlownUp Y) :
    γ ∈ gaugeOrbit (e := e) he u γ := by
  simpa [gaugeOrbit] using (equivalence_gauge (he := he) hu0 ⊥).refl γ

/-- The unparametrised orbit of a member of an orbit. -/
theorem unparametrisedOrbit_eq (hu0 : ∀ x, u x ≠ 0) (h : δ ∈ unparametrisedOrbit (e := e) he u γ) :
    unparametrisedOrbit (e := e) he u δ = unparametrisedOrbit (e := e) he u γ := by
  have h1 := setOf_eq_setOf_iff (equivalence_gauge (he := he) hu0 ⊤) (a := γ) (b := δ)
  simp only [AddSubgroup.mem_top, true_and] at h1
  exact (h1.2 h).symm

/-- A path lies in its unparametrised orbit. -/
theorem mem_unparametrisedOrbit_self (hu0 : ∀ x, u x ≠ 0) (γ : ℝ → BlownUp Y) :
    γ ∈ unparametrisedOrbit (e := e) he u γ := by
  simpa [unparametrisedOrbit, gaugeOrbit] using (equivalence_gauge (he := he) hu0 ⊤).refl γ

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Translations of a path and its Coulomb gauge. -/
theorem IsCoulombGauge.shift {θ : ℝ → Y → ℝ} (h : IsCoulombGauge he u γ θ) (s : ℝ) :
    IsCoulombGauge he u (fun t => γ (t + s)) fun t => θ (t + s) where
  contMDiff := h.contMDiff.comp (((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd))
  integral_deriv t := by
    have h1 (y : Y) := deriv_comp_add_const (fun r => θ r y) s t
    simpa only [h1] using h.integral_deriv (t + s)
  iteratedDeriv_two t y :=
    (congrFun (iteratedDeriv_comp_add_const 2 (fun r => θ r y) s) t).trans
      (h.iteratedDeriv_two (t + s) y)
  exists_tendsSmoothly {l} hl := by
    obtain ⟨θ₀, h1, h2, h3⟩ := h.exists_tendsSmoothly hl
    have h4 : Tendsto (· + s) l l := by
      obtain rfl | rfl := hl
      exacts [tendsto_atBot_add_const_right _ s tendsto_id,
        tendsto_atTop_add_const_right _ s tendsto_id]
    refine ⟨θ₀, h1, fun w ε hε => h4.eventually (h2 w ε hε), fun w ε hε => ?_⟩
    have h5 (t : ℝ) (y : Y) := deriv_comp_add_const (fun r => θ r y) s t
    simpa only [h5] using h4.eventually (h3 w ε hε)

variable {γ' : ℕ → ℝ → BlownUp Y}

/-- Subsequences have the same limit. -/
theorem TendsToPath.comp (h : TendsToPath he u γ' γ) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TendsToPath he u (fun i => γ' (φ i)) γ := by
  obtain ⟨g, g', θ, θ', hg, hθ, hθ', h⟩ := h
  exact ⟨g, fun i => g' (φ i), θ, fun i => θ' (φ i), hg, hθ, hφ.tendsto_atTop.eventually hθ',
    fun m r hr => hφ.tendsto_atTop.eventually (h m r hr)⟩

/-- All paths may be translated together. -/
theorem TendsToPath.shift (h : TendsToPath he u γ' γ) (s : ℝ) :
    TendsToPath he u (fun n t => γ' n (t + s)) fun t => γ (t + s) := by
  obtain ⟨g, g', θ, θ', hg, hθ, hθ', h⟩ := h
  refine ⟨g, g', fun t => θ (t + s), fun n t => θ' n (t + s), hg, hθ.shift s,
    hθ'.mono fun n hn => ⟨hn.1, hn.2.shift s⟩, fun m r hr => (h m r hr).mono fun n hn t => ?_⟩
  have h1 (y : Y) := deriv_comp_add_const (fun r => θ' n r y - θ r y) s t
  simpa only [h1] using hn (t + s)

/-- **The limit may be changed by a gauge transformation.** -/
theorem TendsToPath.of_mem_gaugeOrbit (hu0 : ∀ x, u x ≠ 0) (h : TendsToPath he u γ' γ)
    (hγ : γ ∈ gaugeOrbit (e := e) he u δ) : TendsToPath he u γ' δ := by
  obtain ⟨g₀, hg₀, rfl⟩ := hγ
  obtain ⟨g, g', θ, θ', hg, hθ, hθ', h⟩ := h
  refine ⟨fun y => g₀ y * g y, g', θ, θ', mul_mem_gaugeGroup hg₀ hg, ?_, hθ', fun m r hr =>
    (h m r hr).mono fun n hn t => ?_⟩
  · simpa only [gauge_gauge_point hu0 hg hg₀] using hθ
  · obtain ⟨h1, α, h2⟩ := hn t
    refine ⟨h1, α, ?_⟩
    have h3 : (fun y => g y * Complex.exp ((θ t y + α) * Complex.I)) ∈ gaugeGroup Y := by
      refine mul_mem_gaugeGroup hg ?_
      simpa using exp_mem_gaugeGroup (f := fun y => θ t y + α)
        ((hθ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).add contMDiff_const) 1
    rw [gauge_gauge_point hu0 h3 hg₀] at h2
    simpa only [mul_assoc] using h2

/-- **The limit may be changed by a gauge transformation and a translation.** -/
theorem TendsToPath.exists_of_mem_unparametrisedOrbit (hu0 : ∀ x, u x ≠ 0)
    (h : TendsToPath he u γ' γ) (hγ : γ ∈ unparametrisedOrbit (e := e) he u δ) :
    ∃ s, TendsToPath he u (fun n t => γ' n (t + s)) δ := by
  obtain ⟨s, hs⟩ := hγ
  refine ⟨-s, ?_⟩
  have h1 := (h.of_mem_gaugeOrbit hu0 hs).shift (-s)
  simpa only [neg_add_cancel_right] using h1

end MonopoleFloer
