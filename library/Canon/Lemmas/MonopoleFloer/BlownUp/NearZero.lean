/-
If the critical points on the blow-up are non-degenerate, the functional below is Morse.
-/
import Canon.Lemmas.MonopoleFloer.Reducible.Nondegenerate

/-!
# Zeros of the gradient below non-degenerate critical points

Over a reducible zero of the gradient there is a critical point on the blow-up for every eigenvector
of the Dirac operator.  If these are non-degenerate, so is the zero among the connections, and the
operator has no kernel.  Hence the derivative of the gradient at a zero, reducible or not, vanishes
along the gauge orbit only.

## Main results

* `MonopoleFloer.isCriticalPoint_reducible`: the critical points over a reducible zero.
* `MonopoleFloer.isMorse_of_isNondegenerate`: the functional is Morse.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory FurtherProofs.MonopoleKnot
open SeibergWitten (spinorSMul contMDiff_direction)

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **Critical points over a reducible zero**: eigenvectors of the Dirac operator. -/
theorem isCriticalPoint_reducible {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (h0 : gradient he u q (a, 0) = 0) (h1 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e = 1) {μ : ℝ}
    (hμ : reducibleDirac he u q a φ = μ • φ) :
    IsCriticalPoint he u q ⟨a, 0, φ⟩ ∧ rate he u q ⟨a, 0, φ⟩ = μ := by
  have hr : rate he u q ⟨a, 0, φ⟩ = μ := by
    simp [rate, spinorGradient_reducible, hμ, real_inner_smul_right, integral_const_mul, h1]
  refine ⟨⟨⟨⟨ha, hφ⟩, le_rfl, h1⟩, Prod.ext ?_ (Prod.ext ?_ (funext fun y => ?_))⟩, hr⟩
  · have h2 : BlownUp.blowDown ⟨a, 0, φ⟩ = (a, 0) := Prod.ext rfl (zero_smul ℝ φ)
    exact (congrArg (fun x => (gradient he u q x).1) h2).trans (congrArg Prod.fst h0)
  · simp [blownGradient]
  · simp [blownGradient, spinorGradient_reducible, hμ, hr]

variable [CompactSpace Y] [T2Space Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)

include hu hu0 hq

/-- Gauge transforms of zeros of the gradient. -/
theorem gradient_gaugeField_eq_zero_iff {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {x : Field Y}
    (hx : IsSmoothField x) : gradient he u q (gaugeField he u g x) = 0 ↔ gradient he u q x = 0 := by
  have h0 (g : Y → ℂ) : turnField he u g 0 = 0 :=
    Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  rw [gradient_gaugeField hq hu0 (contMDiff_direction he u hu hu0) hg hx]
  refine ⟨fun h => ?_, fun h => by rw [h, h0]⟩
  have h1 := turnField_inv (he := he) hu0 (inv_mem_gaugeGroup hg) (gradient he u q x)
  simp only [inv_inv] at h1
  rw [← h1, h, h0]

/-- If all critical points are non-degenerate, **the functional is Morse**. -/
theorem isMorse_of_isNondegenerate [ConnectedSpace Y]
    (hc : ∀ c, IsCriticalPoint he u q c → IsNondegenerate he u q c) : IsMorse he u q univ := by
  have hn := contMDiff_direction he u hu hu0
  refine ⟨isRegion_univ, fun x _ hx0 => ⟨hx0, fun h hh h1 h2 => ?_⟩⟩
  obtain ⟨hx, h0⟩ := hx0
  suffices H : ∃ f : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ h = orbitDirection he u x f by
    obtain ⟨f, hf, hf'⟩ := H
    have h3 := fieldInner_orbitDirection (he := he) hn hx hh hf
    rw [← hf', h1] at h3
    exact eq_zero_of_fieldInner_self he hh (h3.trans (by simp))
  by_cases hx2 : x.2 = 0
  · obtain ⟨a, b⟩ := x
    obtain rfl : b = 0 := hx2
    obtain ⟨b, η⟩ := h
    rw [fieldDerivative_reducible hu hu0 hq hx.1 hh.1 hh.2] at h2
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
    obtain ⟨μ, φ, hφ, hφ1, hμ⟩ := exists_eigenspinor hu hu0 hq hx rfl
    rw [fieldDerivative_reducible_spinor hu hu0 hq hx.1 hφ] at hμ
    have key {φ : Y → ℍ[ℝ]} (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
        (hφ1 : ∫ y, ‖φ y‖ ^ 2 ∂frameVolume e = 1) {μ : ℝ}
        (hμ : reducibleDirac he u q a φ = μ • φ) : IsMorseZero he u q a ∧ μ ≠ 0 := by
      obtain ⟨h5, h6⟩ := isCriticalPoint_reducible hx.1 hφ h0 hφ1 hμ
      obtain ⟨h7, h8, -⟩ := (isNondegenerate_reducible_iff hu hu0 hq h5).1 (hc _ h5)
      exact ⟨h7, h6 ▸ h8⟩
    obtain ⟨f, hf, hf'⟩ := (key hφ hφ1 hμ).1 b hh.1 h3
    have hη : η = 0 := by
      by_contra hη
      have h5 := (isConfiguration_blowUp he (x := (a, η)) ⟨hx.1, hh.2⟩ hη).1
      refine (key h5.1.2 h5.2.2 (μ := 0) ((reducibleDirac_smul hu hu0 hq hx.1 hh.2 _).trans ?_)).2
        rfl
      rw [zero_smul]
      exact (congrArg _ h4).trans (smul_zero _)
    exact ⟨f, hf, Prod.ext hf' (hη.trans (funext fun y => by simp [orbitDirection, spinorSMul]))⟩
  · have hm : IsMonopole he u q x := ⟨⟨hx, h0⟩, hx2⟩
    have h3 := (isNondegenerate_iff hn hq.smooth hm.isCriticalPoint
      (isConfiguration_blowUp he hm.smooth hm.spinor_ne_zero).2.ne').1 (hc _ hm.isCriticalPoint)
    rw [blowDown_blowUp he hm.smooth hm.spinor_ne_zero] at h3
    exact h3 h hh ⟨0, contMDiff_const, by rw [h2, orbitDirection_zero]⟩

end MonopoleFloer
