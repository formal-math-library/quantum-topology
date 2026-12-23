/-
Turning the field of a spin-c structure removes the phases of a section along its zeros.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.LocalConjugation
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSection
import Canon.Lemmas.SeibergWitten.VortexSurface.OrbitSpinor
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeTurn

/-!
# Sections without phases

Near closed orbits a section with zeros there is `z ^ m` up to a phase that turns along the orbit. A
conjugate field gives the same spin-c structure, and for a suitable one the phase is one.

## Main results

* `SeibergWitten.VortexSurface.IsOrbitSection.exists_turn`: sections without phases.
-/

open Complex Manifold Set
open scoped ContDiff Manifold Quaternion Matrix

noncomputable section

namespace SeibergWitten.VortexSurface

open Cylinder VortexLine

/-- A phase about the direction removes the phase of a section. -/
theorem orbitSpinor_mul_phaseQuat (z : ℂ) (θ : ℝ) :
    orbitSpinor (exp (θ * I) * z) * phaseQuat ![-1, 0, 0] θ = orbitSpinor z := by
  have h := spinorSMul_orbitSpinor (exp (-θ * I)) (exp (θ * I) * z)
  rw [← mul_assoc, ← exp_add, neg_mul, neg_add_cancel, exp_zero, one_mul] at h
  rw [← h, spinorSMul, phaseQuat, ← neg_mul, ← ofReal_neg, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
    Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : Y → Fin 3 → ℝ}
  {ι : Type*} [Finite ι] {T : ι → LinearTube e}

/-- **Sections without phases**: for a conjugate field the section is `z ^ m` near its zeros. -/
theorem IsOrbitSection.exists_turn
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    {u : (y : Y) → TangentSpace (𝓡 3) y} {m : ι → ℕ} {σ : Y → ℍ[ℝ]}
    (hσ : IsOrbitSection he u v T m σ) (hu0 : ∀ y, u y ≠ 0)
    (hus : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (huT : ∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u (T i p) = ![-1, 0, 0]) :
    ∃ (g : Y → ℍ[ℝ]) (u' : (y : Y) → TangentSpace (𝓡 3) y), ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧
      (∀ y, Quaternion.normSq (g y) = 1) ∧ (∀ y, u' y ≠ 0) ∧
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, u' y⟩ : TangentBundle (𝓡 3) Y)) ∧
      (∀ y, imQ (direction he u' y) = star (g y) * imQ (direction he u y) * g y) ∧
      ∀ i, ∃ d > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < d → direction he u' (T i p) = ![-1, 0, 0] ∧
        σ (T i p) * g (T i p) = orbitSpinor (p.2 ^ m i) := by
  choose d k hd0 hdk using hσ.eventually_eq
  choose δ hδ hδT using huT
  have hn : ![(-1 : ℝ), 0, 0] ⬝ᵥ ![-1, 0, 0] = 1 := by simp
  set θ : ι → ℝ × ℂ → ℝ := fun i p => 2 * Real.pi * k i * p.1 / (T i).period with hθ
  obtain ⟨G, ε, hε, hG, hG1, hGT, -⟩ := exists_unit_eq_tube he hd
    (fun i => ⟨(T i).radius_pos, le_rfl⟩) (g := fun i p => phaseQuat ![-1, 0, 0] (θ i p))
    (fun i => (contMDiff_iff_contDiff.1 (contMDiff_phaseQuat contMDiff_const
      (ContDiff.contMDiff (by fun_prop)))).contDiffOn)
    (fun i t z => by
      rw [phaseQuat, phaseQuat, show θ i (t + (T i).period, z) = θ i (t, z) + k i * (2 * Real.pi) by
        have := (T i).period_pos.ne'
        simp only [hθ]
        field_simp, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi])
    (fun i p _ => normSq_phaseQuat hn _)
  obtain ⟨u', h1, h2, h3⟩ := exists_conjugate_field (he := he) hu0 hus hG hG1
  refine ⟨G, u', hG, hG1, h1, h2, h3, fun i => ⟨min ε (min (d i) (δ i)),
    lt_min hε (lt_min (hd0 i) (hδ i)), fun p hp => ?_⟩⟩
  obtain ⟨h4, h5, h6⟩ := by simpa only [lt_min_iff] using hp
  constructor
  · have h7 := h3 (T i p)
    rw [hδT i p h6, hGT i p h4, star_phaseQuat_mul_imQ_mul hn] at h7
    simpa only [imVec_imQ] using congrArg imVec h7
  · rw [hdk i p h5, hGT i p h4, ← orbitSpinor_mul_phaseQuat (p.2 ^ m i) (θ i p)]
    congr 3
    simp only [hθ]
    push_cast
    ring_nf

end SeibergWitten.VortexSurface
