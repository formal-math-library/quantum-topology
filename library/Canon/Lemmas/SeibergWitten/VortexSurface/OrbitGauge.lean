/-
Sections with the same zeros along closed orbits differ by a gauge transformation.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.GaugeGluing
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSection
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor

/-!
# Sections with the same zeros along closed orbits

## Main results

* `SeibergWitten.VortexSurface.IsOrbitSection.exists_gauge`: two sections with the same zeros differ by
  a gauge transformation, up to their norms.
-/

open Complex Manifold Set
open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [T2Space Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T : ι → LinearTube e}

/-- **Sections with the same zeros** along closed orbits differ by a gauge transformation, up to their
norms. -/
theorem IsOrbitSection.exists_gauge {u : (y : Y) → TangentSpace (𝓡 3) y} {m : ι → ℕ} {σ σ' : Y → ℍ[ℝ]}
    (hσ : IsOrbitSection he u v T m σ) (hσ' : IsOrbitSection he u v T m σ')
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hu0 : ∀ y, u y ≠ 0)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (huT : ∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u (T i p) = ![-1, 0, 0]) :
    ∃ g ∈ MonopoleFloer.gaugeGroup Y,
      ∀ y, ‖σ y‖ • σ' y = ‖σ' y‖ • spinorSMul (direction he u y) (g y) (σ y) := by
  choose d k hd0 hdk using hσ.eventually_eq
  choose d' k' hd0' hdk' using hσ'.eventually_eq
  choose δ hδ hδT using huT
  set η : ι → ℝ := fun i => min (min (d i) (d' i)) (min (δ i) (T i).radius) / 2 with hη
  have hη0 (i : ι) : 0 < η i :=
    half_pos (lt_min (lt_min (hd0 i) (hd0' i)) (lt_min (hδ i) (T i).radius_pos))
  have hη2 (i : ι) : 2 * η i = min (min (d i) (d' i)) (min (δ i) (T i).radius) := by
    rw [hη]
    ring
  set c : ι → ℝ × ℂ → ℂ := fun i p => exp (2 * Real.pi * I * (k' i - k i : ℤ) * p.1 / (T i).period)
    with hc
  have hcT (i : ι) (p : ℝ × ℂ) (hp : ‖p.2‖ < 2 * η i) :
      spinorSMul (direction he u (T i p)) (c i p) (σ (T i p)) = σ' (T i p) ∧
        ‖σ (T i p)‖ = ‖p.2 ^ m i‖ ∧ ‖σ' (T i p)‖ = ‖p.2 ^ m i‖ := by
    rw [hη2] at hp
    simp only [lt_min_iff] at hp
    rw [hdk i p hp.1.1, hdk' i p hp.1.2, hδT i p hp.2.1, spinorSMul_orbitSpinor, norm_orbitSpinor,
      norm_orbitSpinor, norm_mul, norm_mul, norm_phase, norm_phase, one_mul, ← mul_assoc, ← exp_add]
    refine ⟨?_, rfl, rfl⟩
    push_cast
    ring_nf
  have hy0 (y : Y) (hy : ∀ i, y ∉ (T i).image (η i)) : σ' y ≠ 0 ∧ σ y ≠ 0 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨i, t, -, rfl⟩ := hσ'.exists_eq y h
      exact hy i ⟨(t, 0), by simpa using hη0 i, rfl⟩
    · obtain ⟨i, t, -, rfl⟩ := hσ.exists_eq y h
      exact hy i ⟨(t, 0), by simpa using hη0 i, rfl⟩
  have ⟨γ, hγ, h1, h2⟩ := exists_mem_gaugeGroup hd (contMDiff_direction he u hus hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) hσ.contMDiff hσ.imQ_mul (S := {y | σ' y = 0})
    (φ := fun y => ‖σ' y‖⁻¹ • σ' y) (η := η) (c := c) (fun y hy => ?_) (fun y hy => ⟨?_, ?_⟩)
    (fun i => ⟨hη0 i, ?_⟩) hy0 (fun i => ?_) (fun i t z => ?_) (fun i p _ => norm_phase _ _ _)
    (fun i p hp hp' => ?_)
  · refine ⟨γ, hγ, fun y => ?_⟩
    by_cases hy : ∃ i, y ∈ (T i).image (η i)
    · obtain ⟨i, p, hp, rfl⟩ := hy
      have h3 : ‖p.2‖ < 2 * η i := lt_trans hp (by linarith [hη0 i])
      obtain ⟨h4, h5, h6⟩ := hcT i p h3
      rw [h1 i p h3, h4, h5, h6]
    · have h3 := hy0 y fun i hi => hy ⟨i, hi⟩
      rw [h2 y fun i hi => hy ⟨i, hi⟩, smul_comm, smul_inv_smul₀ (norm_ne_zero_iff.2 h3.1)]
  · exact ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
      |>.comp_contMDiffAt (hσ'.contMDiff y)
  · rw [mul_smul_comm, hσ'.imQ_mul, smul_mul_assoc]
  · exact norm_smul_inv_norm (𝕜 := ℝ) hy
  · rw [hη2]
    exact (min_le_right _ _).trans (min_le_right _ _)
  · exact ((contDiff_phase _ _).comp contDiff_fst).contDiffOn
  · exact phase_add _ _ (T i).period_pos.ne'
  · obtain ⟨h1, h2, h3⟩ := hcT i p hp'
    rw [h1, h2, ← h3, smul_inv_smul₀]
    rw [h3, norm_ne_zero_iff]
    exact pow_ne_zero _ (norm_pos_iff.1 ((hη0 i).trans_le hp))

end SeibergWitten.VortexSurface
