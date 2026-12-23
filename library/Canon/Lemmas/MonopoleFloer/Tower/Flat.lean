/-
The flat connections of monopole Floer theory with a single reducible zero.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.MonopoleFloer.Tower.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Orbits
import Canon.Lemmas.SeibergWitten.TorusGaugeGroup

/-!
# Flat connections

If the gradient has one zero up to gauge, every flat connection may take the place of the given one.

## Main results

* `MonopoleFloer.HasSimpleSpectrum.of_gaugeField`: gauge transformations keep simple spectra.
* `MonopoleFloer.HasOneZero.of_starCurvature_eq_zero`: other flat connections.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (direction spinorSMul contMDiff_direction)

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear NormedShortcuts.real NormedShortcuts.complex NormedShortcuts.realComplex

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A form that differs from `a` by an exact form is a gauge transform of it. -/
theorem exists_gaugeField_eq_sub (a : Y → Fin 3 → ℝ) {f : Y → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    ∃ g ∈ gaugeGroup Y,
      (gaugeField he u g (a, 0)).1 = fun y k => a y k - 2 * frameDeriv e k f y := by
  refine ⟨_, exp_mem_gaugeGroup hf 1, ?_⟩
  rw [gaugeField_exp hf]
  simp [orbitPath]

/-- Gauge transformations keep simple spectra. -/
theorem HasSimpleSpectrum.of_gaugeField (h : HasSimpleSpectrum he u q a)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    {b : Y → Fin 3 → ℝ} (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {g : Y → ℂ}
    (hg : g ∈ gaugeGroup Y) (hab : (gaugeField he u g (b, 0)).1 = a) :
    HasSimpleSpectrum he u q b := by
  intro μ φ η hφ hη hφ0 h1 h2
  have hn := contMDiff_direction he u hu hu0
  have hsq := fun y => SeibergWitten.direction_sq_add_sq_add_sq he u (hu0 y)
  have key : ∀ ψ, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ → reducibleDirac he u q b ψ = μ • ψ →
      reducibleDirac he u q a (fun y => spinorSMul (direction he u y) (g y) (ψ y)) =
        μ • fun y => spinorSMul (direction he u y) (g y) (ψ y) := fun ψ hψ hψ' => by
    have h3 := reducibleDirac_gaugeField hu hu0 hq hb hψ hg
    rw [hab, hψ'] at h3
    exact h3.trans (funext fun y => SeibergWitten.spinorSMul_smul _ _ _ _)
  have hinv := fun y ψ => SeibergWitten.spinorSMul_inv_cancel (hsq y) (hg.2 y) ψ
  obtain ⟨hμ, z, hz⟩ := h μ _ _ (contMDiff_spinorSMul hn hg.1 hφ) (contMDiff_spinorSMul hn hg.1 hη)
    (fun h0 => hφ0 (funext fun y => by
      rw [← hinv y (φ y), show spinorSMul (direction he u y) (g y) (φ y) = 0 from congrFun h0 y]
      simp [spinorSMul])) (key φ hφ h1) (key η hη h2)
  refine ⟨hμ, z, funext fun y => ?_⟩
  rw [← hinv y (η y), show spinorSMul (direction he u y) (g y) (η y) = _ from congrFun hz y,
    SeibergWitten.spinorSMul_comm, hinv]

/-- **Every flat connection is the zero of the gradient**, up to gauge. -/
theorem HasOneZero.of_starCurvature_eq_zero (h : HasOneZero he u q a) {b : Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hb0 : starCurvature he u b = 0) :
    HasOneZero he u q b := by
  obtain ⟨f, hf, rfl⟩ := h.exists_eq_sub b hb hb0
  have hneg : ∀ k y, frameDeriv e k (fun y => -f y) y = -frameDeriv e k f y := fun k y =>
    frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ ℝ) (hf.mdifferentiableAt (by simp))
  obtain ⟨g, hg, hga⟩ := exists_gaugeField_eq_sub (he := he) (u := u)
    (fun y k => a y k - 2 * frameDeriv e k f y) (f := fun y => -f y) hf.neg
  refine { h with
    contMDiff := hb
    starCurvature_eq_zero := hb0
    exists_eq_sub := fun c hc hc0 => ?_
    hasSimpleSpectrum := h.hasSimpleSpectrum.of_gaugeField h.contMDiff_field h.field_ne_zero
      h.isTame hb hg (hga.trans ?_) }
  · obtain ⟨f', hf', rfl⟩ := h.exists_eq_sub c hc hc0
    refine ⟨fun y => f' y + -f y, hf'.add hf.neg, funext fun y => funext fun k => ?_⟩
    rw [frameDeriv_fun_add e k (hf'.mdifferentiableAt (by simp))
      (hf.neg.mdifferentiableAt (by simp)), hneg]
    ring
  · funext y k
    rw [hneg]
    ring

end MonopoleFloer
