/-
Solutions of the Seiberg-Witten equations in a linear tube, in any gauge.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.HolomorphicVortex
import Canon.Lemmas.SeibergWitten.VortexEnd.Start
import Canon.Lemmas.SeibergWitten.VortexSurface.Estimates

/-!
# Solutions in a tube in any gauge

If `P exp g` solves the curvature equation of `VortexEnd.Start`, then its field solves the
Seiberg-Witten equations in the tube. The same holds after a change of gauge.

## Main result

* `SeibergWitten.VortexEnd.pathError_tube_eq_zero`
-/

open Complex Filter InnerProductSpace Laplacian Manifold MonopoleFloer Polynomial
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {κ ν k ρ s : ℝ} {p : ℝ × ℂ} (hT : T.IsAdapted he u v b₀)
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hp : ‖p.2‖ < T.radius)
include hT hn hp

/-- The Dirac equation in another gauge. -/
theorem pathDirac_eq_zero_of_gauge {A A₀ φ φ₀ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ}
    {B : ℝ × ℝ × ℂ → ℂ} (hB : DifferentiableAt ℝ B (s, p))
    (hθ : DifferentiableAt ℝ (fun q : ℝ × ℝ × ℂ => θ q.1 (T q.2)) (s, p))
    (hA : A s (T p) = A₀ s (T p) - 2 * pathGradient e θ s (T p))
    (hφ₀ : ∀ᶠ q in 𝓝 (s, p), φ₀ q.1 (T q.2) = orbitSpinor (B q))
    (hφ : ∀ᶠ q in 𝓝 (s, p), φ q.1 (T q.2) = orbitSpinor (exp (θ q.1 (T q.2) * I) * B q))
    (h0 : pathDirac he u A₀ φ₀ s (T p) = 0) : pathDirac he u A φ s (T p) = 0 := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ × ℂ => exp (θ q.1 (T q.2) * I) * B q)
      (exp (θ s (T p) * I) • (fderiv ℝ B (s, p) + (I * B (s, p)) • (ofRealCLM.comp
        (fderiv ℝ (fun q : ℝ × ℝ × ℂ => θ q.1 (T q.2)) (s, p))))) (s, p) := by
    refine ((((ofRealCLM.hasFDerivAt.comp (s, p) hθ.hasFDerivAt).mul_const I).cexp).mul
      hB.hasFDerivAt).congr_fderiv ?_
    ext <;> simp <;> ring
  rw [pathDirac_orbitSpinor hT hn hp hB hφ₀] at h0
  rw [pathDirac_orbitSpinor hT hn hp h1.differentiableAt hφ, h1.fderiv, hA]
  obtain ⟨g0, g1, g2, g3⟩ := pathGradient_tube he hp hθ
  have h2 (z w : ℂ) : (pairValue !₂[0, z] !₂[0, w]).snd = 0 ↔ z = 0 ∧ w = 0 := by
    constructor
    · intro h
      have h3 := congrArg (fun q : ℍ[ℝ] => q.re) h
      have h4 := congrArg (fun q : ℍ[ℝ] => q.imI) h
      have h5 := congrArg (fun q : ℍ[ℝ] => q.imJ) h
      have h6 := congrArg (fun q : ℍ[ℝ] => q.imK) h
      simp [pairValue_components] at h3 h4 h5 h6
      exact ⟨Complex.ext h5 h6, Complex.ext h3 h4⟩
    · rintro ⟨rfl, rfl⟩
      ext <;> simp [pairValue_components]
  obtain ⟨h3, h4⟩ := (h2 _ _).1 h0
  have h5 : ((2 * pathGradient e θ s (T p)).re = 2 * (pathGradient e θ s (T p)).re ∧
      (2 * pathGradient e θ s (T p)).imI = 2 * (pathGradient e θ s (T p)).imI) ∧
      (2 * pathGradient e θ s (T p)).imJ = 2 * (pathGradient e θ s (T p)).imJ ∧
      (2 * pathGradient e θ s (T p)).imK = 2 * (pathGradient e θ s (T p)).imK := by
    simp [two_mul]
  refine (h2 _ _).2 ⟨?_, ?_⟩
  · rw [← mul_zero (exp (θ s (T p) * I)), ← h3]
    simp [h5, g0, g1]
    ring
  · rw [← mul_zero (exp (θ s (T p) * I)), ← h4]
    simp [h5, g2, g3]
    ring

/-- **Solutions in a tube**, in any gauge. -/
theorem pathError_tube_eq_zero (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) (hκ : 0 ≤ κ)
    {A φ : ℝ → Y → ℍ[ℝ]} {θ : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × Y => θ q.1 q.2)
    (hA' : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun q : ℝ × Y => A q.1 q.2)
      (s, T p)) {P : ℂ → ℂ[X]} {g : ℂ → ℂ → ℝ}
    (hA : ∀ᶠ q in 𝓝 (s, p), A q.1 (T q.2) =
      tubeForm ν k ρ g q.1 q.2 - 2 * pathGradient e θ q.1 (T q.2))
    (hφ : ∀ᶠ q in 𝓝 (s, p), φ q.1 (T q.2) = spinorSMul (direction he u (T q.2))
      (exp (θ q.1 (T q.2) * I)) (tubeSpinor κ ν k ρ P g q.1 q.2))
    (hP : DifferentiableAt ℂ (fun c : ℂ × ℂ => (P c.1).eval c.2) (flatPoint ν ρ s p))
    (hg : ContDiffAt ℝ 2 (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p))
    (h : Δ (fun c => g c (flatPoint ν ρ s p).2) (flatPoint ν ρ s p).1 +
      ρ ^ 2 * Δ (g (flatPoint ν ρ s p).1) (flatPoint ν ρ s p).2 =
        κ * ρ ^ 2 * (‖endSection P g (flatPoint ν ρ s p).1 (flatPoint ν ρ s p).2‖ ^ 2 - 1)) :
    pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) A φ s (T p) = 0 := by
  have hr : ∀ᶠ q : ℝ × ℝ × ℂ in 𝓝 (s, p), ‖q.2.2‖ < T.radius :=
    (isOpen_lt continuous_snd.snd.norm continuous_const).mem_nhds hp
  set A₀ : ℝ → Y → ℍ[ℝ] := fun t y => A t y + 2 * pathGradient e θ t y with hA₀
  set φ₀ : ℝ → Y → ℍ[ℝ] := fun t y =>
    spinorSMul (direction he u y) (exp (-(θ t y * I))) (φ t y) with hφ₀
  set B : ℝ × ℝ × ℂ → ℂ := fun q => (ρ * √(2 * κ) : ℝ) * (exp (k * q.2.1 * I) *
    endSection P g (flatPoint ν ρ q.1 q.2).1 (flatPoint ν ρ q.1 q.2).2) with hB
  have h1 (q : ℝ × ℝ × ℂ) : tubeSpinor κ ν k ρ P g q.1 q.2 = orbitSpinor (B q) := by
    rw [tubeSpinor, smul_orbitSpinor]
  have h2 : ∀ᶠ q in 𝓝 (s, p), A₀ q.1 (T q.2) = tubeForm ν k ρ g q.1 q.2 :=
    hA.mono fun q hq => by
      show A q.1 (T q.2) + 2 * pathGradient e θ q.1 (T q.2) = _
      rw [hq, sub_add_cancel]
  have h3 : ∀ᶠ q in 𝓝 (s, p), φ q.1 (T q.2) = orbitSpinor (exp (θ q.1 (T q.2) * I) * B q) := by
    filter_upwards [hφ, hr] with q hq hq'
    rw [hq, hT.direction_eq _ hq', h1, spinorSMul_orbitSpinor]
  have h4 : ∀ᶠ q in 𝓝 (s, p), φ₀ q.1 (T q.2) = tubeSpinor κ ν k ρ P g q.1 q.2 := by
    filter_upwards [h3, hr] with q hq hq'
    show spinorSMul (direction he u (T q.2)) (exp (-(θ q.1 (T q.2) * I))) (φ q.1 (T q.2)) = _
    rw [hq, hT.direction_eq _ hq', h1, spinorSMul_orbitSpinor, ← mul_assoc, ← exp_add,
      neg_add_cancel, exp_zero, one_mul]
  obtain ⟨h5, h6⟩ := pathDirac_tube hT hn (fun t => (hν t).1) (fun t => (hν t).2) hκ hp h2 h4 hP hg
  have h7 : pathCurvature he u A₀ s (T p) = pathCurvature he u A s (T p) := by
    have h8 := pathCurvature_add_pathGradient (he := he) (u := u) (c := fun t y => 2 * θ t y) hA'
      (contMDiff_const.mul hθ)
    have h9 (t : ℝ) (y : Y) : pathGradient e (fun t y => 2 * θ t y) t y =
        2 * pathGradient e θ t y := by
      have hθ' := hθ.mdifferentiableAt (x := (t, y)) (by simp)
      have h10 := pathGradient_add (e := e) hθ' hθ'
      simp only [← two_mul] at h10
      exact h10
    simp only [h9] at h8
    exact h8
  have h8 (z : ℂ) : orbitSpinor z * imQ (direction he u (T p)) * star (orbitSpinor z) =
      ‖z‖ ^ 2 • imQ ![1, 0, 0] := by
    have h9 (w : ℂ) : (orbitSpinor w).re = 0 ∧ (orbitSpinor w).imI = 0 ∧
        (orbitSpinor w).imJ = w.re ∧ (orbitSpinor w).imK = -w.im := ⟨rfl, rfl, rfl, rfl⟩
    rw [hT.direction_eq p hp, Complex.sq_norm, normSq_apply]
    ext <;> simp [h9, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  have h9 : pathDirac he u A φ s (T p) = 0 := by
    refine pathDirac_eq_zero_of_gauge hT hn hp (A₀ := A₀) (φ₀ := φ₀) (B := B) ?_
      (differentiableAt_comp_tube hθ hp) (eq_sub_of_add_eq rfl) (h4.mono fun q hq => ?_) h3 h5
    · have hα : DifferentiableAt ℝ (fun c : ℂ × ℂ => endSection P g c.1 c.2) (flatPoint ν ρ s p) :=
        (hP.restrictScalars ℝ).mul
          (ofRealCLM.differentiableAt.comp _ (hg.differentiableAt (by simp)).exp)
      exact (fderiv_phase_mul k hα).1.const_mul _
    · rw [hq, h1]
  have h10 : φ₀ s (T p) * imQ (direction he u (T p)) * star (φ₀ s (T p)) =
      φ s (T p) * imQ (direction he u (T p)) * star (φ s (T p)) := by
    rw [h4.self_of_nhds, h3.self_of_nhds, h1 (s, p), h8, h8, norm_mul (exp _),
      norm_exp_ofReal_mul_I, one_mul]
  have h11 : 2 * (Δ (fun c => g c (flatPoint ν ρ s p).2) (flatPoint ν ρ s p).1 +
      ρ ^ 2 * (Δ (g (flatPoint ν ρ s p).1) (flatPoint ν ρ s p).2 + κ * (1 -
        ‖endSection P g (flatPoint ν ρ s p).1 (flatPoint ν ρ s p).2‖ ^ 2))) = 0 := by
    linear_combination 2 * h
  rw [h7, h10, h11, zero_smul] at h6
  have h12 : imQ ((2 * κ * ρ ^ 2) • v (T p) - b₀ (T p)) = (2 * κ * ρ ^ 2) • imQ (v (T p)) := by
    rw [hT.perturbation_eq p hp, sub_zero, imQ_smul]
  rw [pathError, h9, h12, h6, smul_zero]
  rfl

end SeibergWitten.VortexEnd
