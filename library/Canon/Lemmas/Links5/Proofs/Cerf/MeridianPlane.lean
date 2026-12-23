/-
The meridian plane of a wide tube.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.CoreCoord
import Canon.Lemmas.Links5.Proofs.Cerf.MeridianRegion
import Canon.Lemmas.Links5.Proofs.Cerf.WideTube

/-!
# The meridian plane of a wide tube

The annulus of the half-planes about a core, read as a punctured plane, is a plane of a chart of the
level.  For the wide tube of a slide chart its lower part lies in the chart of the slide.

## Main results

* `Links5.Cerf.contMDiffOn_meridianMap`, `injOn_meridianMap`, `injective_mfderiv_meridianMap`: far
  from the puncture the thickened plane is a chart of the level.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {S : Set M}
  {W : ℝ × ℂ → M} {a ε : ℝ}

section Chart

variable (hW : IsTubeSystem S fun _ : Fin 1 => W) (hε : ε = 1 ∨ ε = -1)
include hW hε

theorem contMDiffOn_meridianMap :
    ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ (meridianMap W a ε 1 1) arcRegion := fun q hq => by
  have h := contMDiffAt_meridianMap (a := a) (c := 1) hW hε hq
  rw [Complex.ofReal_one] at h
  exact h.contMDiffWithinAt

theorem injOn_meridianMap : InjOn (meridianMap W a ε 1 1) arcRegion := fun q hq q' hq' e =>
  eq_of_meridianMap_eq (a := a) (c := 1) hW hε one_pos hq.2 hq' (by rwa [Complex.ofReal_one])

theorem injective_mfderiv_meridianMap {q : ℂ × ℝ} (hq : q ∈ arcRegion) :
    Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap W a ε 1 1) q) := by
  have h := injective_mfderiv_meridianMap_of_pos (a := a) (c := 1) hW hε one_pos hq
  rwa [Complex.ofReal_one] at h

end Chart

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] in
/-- The plane of the wide tube. -/
theorem meridianMap_wideTube {T : ℝ × ℂ → M} {φ p : ℝ → ℝ} {η : ℝ} (z : ℂ) :
    meridianMap (wideTube T φ p η) a ε 1 1 (z, 0) = T (φ (a + ε * z.arg), (p ‖z‖ : ℂ)) := by
  have e : (1 : ℂ) * ((‖z‖ : ℂ) * Complex.exp ((1 * (0 : ℝ) : ℝ) * Complex.I)) = (‖z‖ : ℝ) := by
    simp
  have h : ∀ w : ℂ, w = (‖z‖ : ℝ) → wideTube T φ p η (a + ε * z.arg, w) =
      T (φ (a + ε * z.arg), (p ‖z‖ : ℂ)) := by
    rintro _ rfl
    exact congrArg (fun w : ℂ => T (φ (a + ε * z.arg), w)) (Complex.ext rfl (by simp))
  exact h _ e

/-- The angle of a point of the plane from the middle of the band. -/
theorem cos_meridian (hε : ε = 1 ∨ ε = -1) (z : ℂ) :
    Real.cos (ε * (π / 2) + ε * z.arg) = -(z.im / ‖z‖) := by
  have e : Real.cos (ε * (π / 2) + ε * z.arg) = Real.cos (π / 2 + z.arg) := by
    rcases hε with rfl | rfl
    · ring_nf
    · rw [← Real.cos_neg]
      ring_nf
  rw [e, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.sin_arg]
  ring

/-- The derivative of a map along a curve. -/
theorem mfderiv_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → M} {γ : ℝ → E}
    {t : ℝ} {v : E} (hf : MDifferentiableAt 𝓘(ℝ, E) (𝓡 4) f (γ t)) (hγ : HasDerivAt γ v t) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (f ∘ γ) t (1 : ℝ) = mfderiv 𝓘(ℝ, E) (𝓡 4) f (γ t) v := by
  have h : fderiv ℝ γ t 1 = v := fderiv_apply_one_eq_deriv.trans hγ.deriv
  rw [mfderiv_comp t hf hγ.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
  exact congrArg (mfderiv 𝓘(ℝ, E) (𝓡 4) f (γ t)) h

section Radial

variable {T : ℝ × ℂ → M} {φ p : ℝ → ℝ} {η : ℝ}

/-- The plane of the wide tube in the radial direction. -/
theorem mfderiv_meridianMap_self (hW : IsTubeSystem S fun _ : Fin 1 => wideTube T φ p η)
    (hε : ε = 1 ∨ ε = -1) (hT : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ T)
    (hp : ContDiff ℝ ∞ p) {z : ℂ} (hz : 9 / 5 < ‖z‖) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) (meridianMap (wideTube T φ p η) a ε 1 1) (z, 0) (z, (0 : ℝ)) =
      (‖z‖ * deriv p ‖z‖) • mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) T
        (φ (a + ε * z.arg), (p ‖z‖ : ℂ)) ((0 : ℝ), (1 : ℂ)) := by
  set Ξ := meridianMap (wideTube T φ p η) a ε 1 1
  have hT' : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ T := contMDiff_prod_iff.1 hT
  let γ : ℝ → ℂ × ℝ := fun ρ => (((1 + ρ : ℝ) : ℂ) * z, 0)
  let κ : ℝ → ℝ × ℂ := fun ρ => (φ (a + ε * z.arg), (p ((1 + ρ) * ‖z‖) : ℂ))
  have hγ0 : γ 0 = (z, 0) := by simp [γ]
  have hκ0 : κ 0 = (φ (a + ε * z.arg), (p ‖z‖ : ℂ)) := by simp [κ]
  have hγ : HasDerivAt γ (z, 0) 0 := by
    have h : HasDerivAt (fun ρ : ℝ => ((1 + ρ : ℝ) : ℂ) * z) (((1 : ℝ) : ℂ) * z) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_add 1).ofReal_comp).mul_const z
    rw [Complex.ofReal_one, one_mul] at h
    exact h.prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hκ : HasDerivAt κ (0, ((‖z‖ * deriv p ‖z‖ : ℝ) : ℂ)) 0 := by
    have h1 : HasDerivAt (fun ρ : ℝ => (1 + ρ) * ‖z‖) ‖z‖ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).mul_const ‖z‖
    have h2 : HasDerivAt p (deriv p ‖z‖) ((1 + 0) * ‖z‖) := by
      simpa using (hp.differentiable (by simp) ‖z‖).hasDerivAt
    have h3 : HasDerivAt (fun ρ : ℝ => p ((1 + ρ) * ‖z‖)) (deriv p ‖z‖ * ‖z‖) 0 := h2.comp 0 h1
    rw [mul_comm ‖z‖]
    exact (hasDerivAt_const (0 : ℝ) _).prodMk h3.ofReal_comp
  have he : Ξ ∘ γ =ᶠ[𝓝 0] T ∘ κ := by
    filter_upwards [lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with ρ hρ
    have hρ' : 0 < 1 + ρ := by linarith
    refine (meridianMap_wideTube _).trans ?_
    rw [Complex.arg_real_mul _ hρ', norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ'.le]
    rfl
  have h1 := mfderiv_curve (f := Ξ) (γ := γ) (t := 0) (v := (z, 0))
    (((contMDiffOn_meridianMap hW hε).contMDiffAt (isOpen_arcRegion.mem_nhds
      (by rw [hγ0]; exact ⟨hz, by simp⟩))).mdifferentiableAt (by simp)) hγ
  have h2 := mfderiv_curve (f := T) (γ := κ) (t := 0) (hT'.mdifferentiable (by simp) _) hκ
  rw [hγ0] at h1
  rw [hκ0] at h2
  have h3 : ((0, ((‖z‖ * deriv p ‖z‖ : ℝ) : ℂ)) : ℝ × ℂ) =
      (‖z‖ * deriv p ‖z‖) • ((0 : ℝ), (1 : ℂ)) := by simp
  rw [h3] at h2
  refine (h1.symm.trans ((DFunLike.congr_fun he.mfderiv_eq (1 : ℝ)).trans h2)).trans ?_
  rw [mfderiv_prod_eq]
  exact map_smul _ _ _

end Radial

end Links5.Cerf
