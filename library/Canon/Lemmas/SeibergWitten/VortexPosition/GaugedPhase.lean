/-
Phases between paths of pairs, and gauge transforms of them.
-/
import Canon.Lemmas.SeibergWitten.GaugeEquivariance
import Canon.Lemmas.SeibergWitten.VortexPosition.PhaseNear

/-!
# Gauge transforms and phases

Two paths of forms and spinors may be near each other near a point, up to a phase. Then the first
one is also near the gauge transforms of the second one.

## Main result

* `SeibergWitten.VortexPosition.HasPhaseNear.gaugeField`
-/

open Complex Manifold Set
open FurtherProofs.InstantonKnot
open scoped ComplexConjugate ContDiff Quaternion

noncomputable section

namespace SeibergWitten.VortexPosition

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {z z' : ℝ → MonopoleFloer.Field Y} {γ : Y → ℂ}

/-- Phases between a path and the gauge transform of another one. -/
private theorem IsPhaseAt.gaugeField {δ ρ : ℝ} {g : ℝ × Y → ℂ} {p : ℝ × Y}
    (h : IsPhaseAt he u (fun t => (z t).2) (fun t => (z' t).2) δ ρ z z' g p)
    (hn : direction he u p.2 ⬝ᵥ direction he u p.2 = 1) (hγ : γ ∈ MonopoleFloer.gaugeGroup Y) :
    IsPhaseAt he u (fun t => (z t).2) (fun t => (MonopoleFloer.gaugeField he u γ (z' t)).2) δ ρ z
      (fun t => MonopoleFloer.gaugeField he u γ (z' t)) (fun q => γ q.2 * g q) p := by
  have hn2 :
      direction he u p.2 0 ^ 2 + direction he u p.2 1 ^ 2 + direction he u p.2 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  have hd := hγ.1.mdifferentiable (by simp) p.2
  have hd' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) (fun q : ℝ × Y => γ q.2) p :=
    hd.comp p mdifferentiableAt_snd
  refine ⟨contDiff_mul.comp_contMDiffAt
    ((hγ.1.comp contMDiff_snd).contMDiffAt.prodMk_space h.contMDiffAt), ?_, ?_, fun k => ?_⟩
  · rw [norm_mul, hγ.2, h.norm_eq_one, one_mul]
  · have h1 : spinorSMul (direction he u p.2) (γ p.2 * g p) ((z p.1).2 p.2) -
        (MonopoleFloer.gaugeField he u γ (z' p.1)).2 p.2 = spinorSMul (direction he u p.2) (γ p.2)
          (spinorSMul (direction he u p.2) (g p) ((z p.1).2 p.2) - (z' p.1).2 p.2) := by
      rw [mul_comm (γ p.2), ← spinorSMul_spinorSMul hn2]
      simp only [spinorSMul, sub_mul]
      rfl
    exact (congrArg norm h1).trans_le ((norm_spinorSMul hn2 (hγ.2 _) _).trans_le h.norm_sub_le)
  · have h1 : frameDeriv (cylinderFrame e) k (fun q => γ q.2 * g q) p -
        halfDifference z (fun t => MonopoleFloer.gaugeField he u γ (z' t)) k p * I *
          (γ p.2 * g p) = γ p.2 * (frameDeriv (cylinderFrame e) k g p -
            halfDifference z z' k p * I * g p) := by
      rw [frameDeriv_fun_mul _ k hd' (h.contMDiffAt.mdifferentiableAt (by simp))]
      refine Fin.cases ?_ (fun i => ?_) k
      · rw [frameDeriv_cylinderFrame_zero (u := fun q : ℝ × Y => γ q.2) hd']
        simp [halfDifference]
      · have h2 : halfDifference z (fun t => MonopoleFloer.gaugeField he u γ (z' t)) i.succ p =
            halfDifference z z' i.succ p + ((γ p.2)⁻¹ * frameDeriv e i γ p.2).im := by
          change ((z p.1).1 p.2 i - ((z' p.1).1 p.2 i - _)) / 2 = ((z p.1).1 p.2 i - _) / 2 + _
          ring
        rw [frameDeriv_cylinderFrame_succ (u := fun q : ℝ × Y => γ q.2) hd', h2,
          inv_eq_conj (hγ.2 _), ofReal_add]
        linear_combination g p * frameDeriv_eq_I_mul_im_mul (e := e) hγ.1 hγ.2 i p.2
    rw [h1, norm_mul, hγ.2, one_mul]
    exact h.norm_frameDeriv_sub_le k

/-- **Gauge transforms** of the second path. -/
theorem HasPhaseNear.gaugeField {K X δ s : ℝ} {p : ℝ × Y} (h : HasPhaseNear he u K X δ s z z' p)
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hγ : γ ∈ MonopoleFloer.gaugeGroup Y) :
    HasPhaseNear he u K X δ s z (fun t => MonopoleFloer.gaugeField he u γ (z' t)) p := by
  obtain ⟨g, hg⟩ := h.exists_phase
  exact ⟨⟨_, fun q hq => (hg q hq).gaugeField (hn q.2) hγ⟩, h.exists_le_norm, h.norm_le⟩

end SeibergWitten.VortexPosition
