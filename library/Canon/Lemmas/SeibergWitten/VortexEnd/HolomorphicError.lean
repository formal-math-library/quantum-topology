/-
The error of the explicit field of a holomorphic section in a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.HolomorphicVortex
import Canon.Lemmas.SeibergWitten.VortexEnd.TubeForm
import Canon.Lemmas.SeibergWitten.VortexSurface.FieldBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.VortexDerivative
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# The error of the explicit field of a holomorphic section

In a flat tube the vacuum has no curvature. So the explicit field of a holomorphic normal section
solves the curvature equation up to a bounded error.

## Main results

* `SeibergWitten.VortexEnd.pathCurvature_vacuumForm_tube`: the curvature of the vacuum.
* `SeibergWitten.VortexEnd.exists_norm_curvature_le`: the curvature of the explicit field.
* `SeibergWitten.VortexEnd.exists_abs_laplacian_le`: the same as an equation for a function.
-/

open Complex Filter InnerProductSpace Laplacian Manifold MonopoleFloer Polynomial
open FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.VortexSurface Topology
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b₀ : Y → Fin 3 → ℝ} {T : LinearTube e}
  {κ ν k ρ s : ℝ} {p : ℝ × ℂ}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
  (hT : T.IsAdapted he u v b₀) (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0)

include hn hn1 hv hv1 hT hν

/-- The vacuum of a flat tube has no curvature. -/
theorem pathCurvature_vacuumForm_tube (hp : ‖p.2‖ < T.radius) {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2)
    (hσv : ∀ t y, imQ (v y) * σ t y = σ t y * imQ (direction he u y)) (h0 : σ s (T p) ≠ 0) :
    pathCurvature he u (vacuumForm he u (fun _ => v) σ) s (T p) = 0 := by
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × Y => v q.2 :=
    hv.comp contMDiff_snd
  set τ : ℝ → Y → ℍ[ℝ] := fun _ y => alphaPart (v y) (direction he u y) (orbitSpinor 1) with hτ
  have h1 (t : ℝ) {q : ℝ × ℂ} (hq : ‖q.2‖ < T.radius) : τ t (T q) = orbitSpinor 1 := by
    have h2 : imQ ![-1, 0, 0] * imQ ![-1, 0, 0] = -1 :=
      imQ_mul_self_of_dotProduct_self (by simp [dotProduct, Fin.sum_univ_three])
    rw [hτ]
    beta_reduce
    rw [hT.field_eq q hq, hT.direction_eq q hq, alphaPart, imQ_mul_orbitSpinor, mul_assoc, h2,
      mul_neg_one]
    module
  have h2 : orbitSpinor 1 ≠ 0 := by rw [← norm_ne_zero_iff, norm_orbitSpinor]; simp
  rw [pathCurvature_vacuumForm_eq (v := fun _ => v) hn hn1 hσ hσv hv' (fun _ => hv1) (τ := τ)
    (contMDiff_alphaPart (v := fun _ => v) hn hv' _)
    (fun _ y => imQ_mul_alphaPart (hv1 y) (hn1 y)) h0 (by rw [h1 s hp]; exact h2)]
  have h3 : (fun q : ℝ × ℝ × ℂ => vacuumForm he u (fun _ => v) τ q.1 (T q.2)) =ᶠ[𝓝 (s, p)]
      fun _ => imQ ![-ν, 0, 0] := by
    have hrad : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), ‖x.2.2‖ < T.radius :=
      (isOpen_lt continuous_snd.snd.norm continuous_const).mem_nhds hp
    filter_upwards [hrad.eventually_nhds] with q hq
    rw [vacuumForm_eq_tubeForm (k := 0) (ρ := 1) (P := fun _ => 1) (r := 1) hν hq.self_of_nhds hT hn
      hn1 one_pos (by simp) (by simp) one_pos (hq.mono fun x hx => by simp [h1 x.1 hx])]
    simp only [eval_one, norm_one, Real.log_one, neg_zero]
    rw [tubeForm_eq (differentiableAt_const _)]
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  have h4 := pathCurvature_tube hT hn (fun t => (hν t).1) (fun t => (hν t).2) hp
    ((differentiableAt_const _).congr_of_eventuallyEq h3)
  simp only [h3.fderiv_eq, h3.self_of_nhds] at h4
  rw [h4]
  ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]

omit [IsManifold (𝓡 3) ∞ Y] hn hn1 hv hv1 hT hν in
/-- The gradient of the length of a section, in terms of its normal vectors. -/
theorem pathGradient_norm_eq_normalVector {σ : ℝ → Y → ℍ[ℝ]}
    (hσ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => σ p.1 p.2) {t : ℝ} {y : Y}
    (h0 : σ t y ≠ 0) : pathGradient e (fun s z => ‖σ s z‖) t y =
      normalVector e σ t y (‖σ t y‖⁻¹ • σ t y) := by
  rw [pathGradient_norm ((isSmoothFunctionFamily_norm_sq hσ).mdifferentiableAt (by simp)) h0]
  simp only [pathGradient, pathDeriv_norm_sq (hσ.mdifferentiableAt (x := (t, y)) (by simp)),
    normalVector, Finset.smul_sum, smul_smul, real_inner_smul_right]
  refine Finset.sum_congr rfl fun k _ => congrArg (· • unit k) ?_
  field_simp

variable [CompactSpace Y] {Ω : Set (ℝ × Y)} {σ P B : ℝ → Y → ℍ[ℝ]} {f : ℂ → ℝ}

/-- **The error of the explicit field** of a holomorphic normal section in a flat tube is
bounded. -/
theorem exists_norm_curvature_le (hf : IsProfile κ f) (hκ : 0 < κ)
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) : ∃ C : ℝ, ∀ (ρ s : ℝ) (p : ℝ × ℂ), 0 < ρ →
      ‖p.2‖ < T.radius → (∃ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), σ x.1 (T x.2) ≠ 0) →
      (∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), (x.1, T x.2) ∈ Ω ∧ pathDirac he u P σ x.1 (T x.2) = 0 ∧
        B x.1 (T x.2) = 0) →
      ‖pathCurvature he u (vortexForm he u (fun _ => v) f ρ P σ) s (T p) -
          vortexSpinor κ f ρ σ B s (T p) * imQ (direction he u (T p)) *
            star (vortexSpinor κ f ρ σ B s (T p)) + (2 * κ * ρ ^ 2) • imQ (v (T p))‖ ≤ C := by
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × Y => v q.2 :=
    hv.comp contMDiff_snd
  obtain ⟨C₀, hC₀, h0⟩ := exists_norm_pathCurvature_le (he := he) hn
  obtain ⟨C₁, h1⟩ := hσ.exists_norm_le []
  choose C₂ h2 using fun k : Fin 4 => hσ.exists_norm_le [k]
  obtain ⟨C₃, h3⟩ := hσ.exists_normalVector_le
  obtain ⟨C, δ, hC⟩ := hf.exists_radialBounds hκ
  set K := |C₁| + ∑ k, |C₂ k|
  refine ⟨C * (C₀ * (1 + K)) + 2 * κ * (C * |C₃|), fun ρ s p hρ hp h0 hp' => ?_⟩
  -- the error is continuous, so it is enough to consider the points off the zeros
  obtain ⟨h4, h5⟩ := contMDiff_vortexForm_vortexSpinor (he := he) (v := fun _ => v) hf hρ hn hn1 hv'
    (fun _ => hv1) hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor hσ.imQ_mul
  set E : ℝ → Y → ℍ[ℝ] := fun t y => pathCurvature he u (vortexForm he u (fun _ => v) f ρ P σ) t y -
    vortexSpinor κ f ρ σ B t y * imQ (direction he u y) * star (vortexSpinor κ f ρ σ B t y) +
      (2 * κ * ρ ^ 2) • imQ (v y) with hE
  have h6 : IsSmoothFunctionFamily E := by
    have h7 : IsSmoothFunctionFamily fun t y => vortexSpinor κ f ρ σ B t y := h5
    have h8 : IsSmoothFunctionFamily fun (_ : ℝ) y => imQ (v y) :=
      LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hv)
    exact (IsSmoothFunctionFamily.sub (contMDiff_pathCurvature hn h4)
      (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) (isSmoothFunctionFamily_bilin (.mul ℝ ℍ[ℝ]) h7
        (LargeField.isSmoothFunctionFamily_const (imQCLM.contMDiff.comp hn)))
          (h7.clm_comp starQuaternionCLM))).add (h8.const_smul _)
  have hrad : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), ‖x.2.2‖ < T.radius :=
    (isOpen_lt continuous_snd.snd.norm continuous_const).mem_nhds hp
  refine isClosed_Iic.mem_of_frequently_of_tendsto ((h0.and_eventually (hrad.and hp')).mono
    fun x hx => ?_) (differentiableAt_comp_tube (f := E) (s := s) h6 hp).continuousAt.norm
  obtain ⟨hσ0, hp, hΩ, hD, hB⟩ := hx
  clear h0 hp' h4 h5 h6 hrad
  obtain ⟨s, p⟩ := x
  change ‖E s (T p)‖ ≤ _
  rw [hE]
  beta_reduce
  have hs : 0 < ‖σ s (T p)‖ := norm_pos_iff.2 hσ0
  have h4 : ‖pathCurvature he u P s (T p)‖ ≤ C₀ * (1 + K) := by
    refine h0 P s (T p) K (hσ.contMDiff_form.mdifferentiableAt (by simp)) ?_ fun k => ?_
    · exact (h1 s (T p)).2.1.trans ((le_abs_self _).trans
        (le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => abs_nonneg (C₂ k))))
    · exact (h2 k s (T p)).2.1.trans ((le_abs_self _).trans ((Finset.single_le_sum
        (f := fun k => |C₂ k|) (fun k _ => abs_nonneg (C₂ k)) (Finset.mem_univ k)).trans
          (le_add_of_nonneg_left (abs_nonneg _))))
  rw [pathCurvature_vortex (v := fun _ => v) hf hκ hρ hn hn1 hv' (fun _ => hv1) hσ.contMDiff
    hσ.contMDiff_form hσ.imQ_mul hσ.imQ_mul_spinor s (T p) hσ0,
    pathCurvature_vacuumForm_tube hn hn1 hv hv1 hT hν hp hσ.contMDiff hσ.imQ_mul hσ0, hD, hB,
    pathGradient_norm_eq_normalVector hσ.contMDiff hσ0]
  have h5 : ‖‖σ s (T p)‖⁻¹ • σ s (T p)‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hs.ne']
  have h6 := h3 s (T p) hΩ (‖σ s (T p)‖⁻¹ • σ s (T p))
    (by rw [mul_smul_comm, hσ.imQ_mul, smul_mul_assoc])
  rw [h5, one_pow, mul_one, abs_sub_comm] at h6
  set N := ‖normalVector e σ s (T p) (‖σ s (T p)‖⁻¹ • σ s (T p))‖ ^ 2
  set x := ρ * ‖σ s (T p)‖ with hx
  have hx0 : 0 ≤ x := by positivity
  have h7 := hC.one_sub_nonneg x hx0
  set D := 1 - (x * Real.exp (f x)) ^ 2
  have h8 : x ^ 2 * D ≤ C := by
    have h9 : x ^ 2 ≤ (1 + x) ^ 4 := by
      have h10 := pow_le_pow_left₀ hx0 (le_add_of_nonneg_left zero_le_one : x ≤ 1 + x) 2
      exact h10.trans (pow_le_pow_right₀ (le_add_of_nonneg_right hx0) (by norm_num))
    exact (mul_le_mul_of_nonneg_right h9 h7).trans ((hC.mul_one_sub_le x hx0).trans
      (mul_le_of_le_one_right hC.nonneg (hC.exp_neg_le_one hx0)))
  simp only [norm_zero, mul_zero, zero_mul, smul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_smul, add_zero, Quaternion.im_zero]
  refine norm_add_le_of_le ?_ ?_
  · rw [norm_smul]
    exact mul_le_mul (hC.abs_one_add_le_const hx0) h4 (norm_nonneg _) hC.nonneg
  · rw [smul_smul, norm_smul, norm_imQ (hv1 _), mul_one, norm_mul, Real.norm_eq_abs (1 - N),
      Real.norm_of_nonneg (by positivity)]
    have h9 := h6.trans (mul_le_mul_of_nonneg_right (le_abs_self C₃) (sq_nonneg _))
    calc 2 * κ * ρ ^ 2 * D * |1 - N| ≤ 2 * κ * ρ ^ 2 * D * (|C₃| * ‖σ s (T p)‖ ^ 2) := by gcongr
      _ = 2 * κ * (x ^ 2 * D * |C₃|) := by rw [hx]; ring
      _ ≤ 2 * κ * (C * |C₃|) := by gcongr

/-- **The curvature equation** for the function that gives the explicit field of a holomorphic
normal section, up to a bounded error. -/
theorem exists_abs_laplacian_le (hf : IsProfile κ f) (hκ : 0 < κ)
    (hσ : IsNormalSection he u (fun _ => v) Ω σ P B) {θ h : ℝ → Y → ℝ}
    (hθ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ p.1 p.2)
    (hh : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => h p.1 p.2)
    (hh0 : ∀ t y, 0 < h t y) : ∃ C : ℝ, ∀ (ρ k s : ℝ) (p : ℝ × ℂ) (m : ℕ) (R : ℂ → ℂ[X])
      (g : ℂ → ℂ → ℝ), 0 < ρ → (∀ b, (R b).Monic) → ‖p.2‖ < T.radius →
      (∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), (x.1, T x.2) ∈ Ω ∧
        let c := flatPoint ν ρ x.1 x.2
        DifferentiableAt ℂ (fun c : ℂ × ℂ => (R c.1).eval c.2) c ∧
        σ x.1 (T x.2) = spinorSMul (direction he u (T x.2)) (exp (θ x.1 (T x.2) * I))
          ((h x.1 (T x.2) / ρ ^ m) • orbitSpinor (exp (k * x.2.1 * I) * (R c.1).eval c.2)) ∧
        pathDirac he u P σ x.1 (T x.2) = 0 ∧ B x.1 (T x.2) = 0) →
      (g = fun b w =>
        let y := T (b.im, exp (ν * b.im * I) * w / ρ)
        (1 - m) * Real.log ρ + Real.log (h b.re y) + f (ρ * ‖σ b.re y‖ : ℝ)) →
      let c := flatPoint ν ρ s p
      ContDiffAt ℝ 2 (fun c : ℂ × ℂ => g c.1 c.2) c ∧
        |Δ (fun b => g b c.2) c.1 + ρ ^ 2 * Δ (g c.1) c.2 -
          κ * ρ ^ 2 * (‖endSection R g c.1 c.2‖ ^ 2 - 1)| ≤ C := by
  have hv' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun q : ℝ × Y => v q.2 :=
    hv.comp contMDiff_snd
  obtain ⟨C, hC⟩ := exists_norm_curvature_le hn hn1 hv hv1 hT hν hf hκ hσ
  refine ⟨C, fun ρ k s p m R g hρ hR hp hx hg => ?_⟩
  have hrad : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), ‖x.2.2‖ < T.radius :=
    (isOpen_lt continuous_snd.snd.norm continuous_const).mem_nhds hp
  -- the function is smooth
  have h1 : ContDiffAt ℝ 2 (fun c : ℂ × ℂ => g c.1 c.2) (flatPoint ν ρ s p) := by
    set F : ℝ → Y → ℝ := fun t y =>
      (1 - m) * Real.log ρ + Real.log (h t y) + f (ρ * ‖σ t y‖ : ℝ) with hF
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => F p.1 p.2 :=
      (contMDiff_const.add fun q => ContDiffAt.comp_contMDiffAt (f := fun q : ℝ × Y => h q.1 q.2)
        (Real.contDiffAt_log.2 (hh0 q.1 q.2).ne') (hh q)).add
          (contMDiff_profile hf hn hn1 hv' (fun _ => hv1) hσ.contMDiff hσ.imQ_mul)
    have h3 : ContDiff ℝ 2 fun c : ℂ × ℂ => (c.1.re, c.1.im, exp (ν * c.1.im * I) * c.2 / ρ) := by
      have h4 : ContDiff ℝ 2 fun c : ℂ × ℂ => (c.1.im : ℂ) :=
        ofRealCLM.contDiff.comp (imCLM.contDiff.comp contDiff_fst)
      exact (reCLM.contDiff.comp contDiff_fst).prodMk ((imCLM.contDiff.comp contDiff_fst).prodMk
        ((((contDiff_const.mul h4).mul contDiff_const).cexp.mul contDiff_snd).div_const _))
    have h4 : exp (ν * p.1 * I) * (ρ * exp (-(ν * p.1 * I)) * p.2) / ρ = p.2 := by
      have := ofReal_ne_zero.2 hρ.ne'
      rw [exp_neg]
      field_simp
    have h5 := contDiffAt_infty.1 (contDiffAt_comp_tube (f := F) (s := s) h2 hp) 2
    rw [hg]
    refine ContDiffAt.comp (flatPoint ν ρ s p) (g := fun q : ℝ × ℝ × ℂ => F q.1 (T q.2)) ?_
      h3.contDiffAt
    simp only [flatPoint, h4]
    exact h5
  refine ⟨h1, ?_⟩
  -- the field in the gauge of the tube
  set A : ℝ → Y → ℍ[ℝ] := fun t y => vortexForm he u (fun _ => v) f ρ P σ t y +
    pathGradient e (fun t y => θ t y + θ t y) t y with hA
  set φ : ℝ → Y → ℍ[ℝ] := fun t y => spinorSMul (direction he u y) (exp (-(θ t y * I)))
    (vortexSpinor κ f ρ σ B t y) with hφ
  have h2 : ∀ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), A x.1 (T x.2) = tubeForm ν k ρ g x.1 x.2 ∧
      φ x.1 (T x.2) = tubeSpinor κ ν k ρ R g x.1 x.2 := by
    filter_upwards [hrad, hx.eventually_nhds] with x hx hx'
    obtain ⟨h3, h4⟩ := vortexForm_eq_tubeForm hn hT hν hf hρ hσ.contMDiff_form hθ hh hh0 hR hx
      (hx'.mono fun x hx => hx.2) hg
    constructor
    · rw [hA]
      beta_reduce
      rw [h3, pathGradient_add (hθ.mdifferentiableAt (by simp)) (hθ.mdifferentiableAt (by simp)),
        two_mul (pathGradient _ _ _ _), sub_add_cancel]
    · rw [hφ]
      beta_reduce
      rw [h4, hT.direction_eq x.2 hx, tubeSpinor, smul_orbitSpinor, spinorSMul_orbitSpinor,
        spinorSMul_orbitSpinor, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  obtain ⟨-, h3⟩ := pathDirac_tube hT hn (fun t => (hν t).1) (fun t => (hν t).2) hκ.le hp
    (h2.mono fun x hx => hx.1) (h2.mono fun x hx => hx.2) hx.self_of_nhds.2.1 h1
  have h4 : pathCurvature he u A s (T p) =
      pathCurvature he u (vortexForm he u (fun _ => v) f ρ P σ) s (T p) :=
    pathCurvature_add_pathGradient ((contMDiff_vortexForm_vortexSpinor (he := he) (v := fun _ => v)
      hf hρ hn hn1 hv' (fun _ => hv1) hσ.contMDiff hσ.contMDiff_form hσ.contMDiff_spinor
        hσ.imQ_mul).1.mdifferentiableAt (by simp)) (hθ.add hθ)
  have h5 (z : ℂ) : orbitSpinor z * imQ ![-1, 0, 0] * star (orbitSpinor z) =
      ‖z‖ ^ 2 • imQ ![1, 0, 0] := by
    rw [← imQ_mul_orbitSpinor, mul_assoc, Quaternion.self_mul_star,
      Quaternion.normSq_eq_norm_mul_self, norm_orbitSpinor, ← sq, Quaternion.mul_coe_eq_smul]
  have h6 : φ s (T p) * imQ (direction he u (T p)) * star (φ s (T p)) =
      vortexSpinor κ f ρ σ B s (T p) * imQ (direction he u (T p)) *
        star (vortexSpinor κ f ρ σ B s (T p)) := by
    have h7 := (vortexForm_eq_tubeForm hn hT hν hf hρ hσ.contMDiff_form hθ hh hh0 hR hp
      (hx.mono fun x hx => hx.2) hg).2
    have h8 := h2.self_of_nhds.2
    rw [tubeSpinor, smul_orbitSpinor] at h8
    rw [h7, h8, hT.direction_eq p hp, tubeSpinor, smul_orbitSpinor, spinorSMul_orbitSpinor, h5, h5,
      norm_mul (exp _), norm_exp_ofReal_mul_I, one_mul]
  have h7 : ∃ᶠ x : ℝ × ℝ × ℂ in 𝓝 (s, p), σ x.1 (T x.2) ≠ 0 := by
    refine ((frequently_eval_flatPoint_ne_zero (ν := ν) hR hρ.ne').and_eventually
      (hrad.and hx)).mono fun x ⟨h7, h8, h9⟩ => ?_
    rw [h9.2.2.1, hT.direction_eq x.2 h8, smul_orbitSpinor, spinorSMul_orbitSpinor,
      ← norm_ne_zero_iff, norm_orbitSpinor, norm_ne_zero_iff]
    exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (ofReal_ne_zero.2
      (div_pos (hh0 _ _) (pow_pos hρ m)).ne') (mul_ne_zero (exp_ne_zero _) h7))
  have h8 := hC ρ s p hρ hp h7 (hx.mono fun x hx => ⟨hx.1, hx.2.2.2⟩)
  rw [← h6, ← h4, h3, norm_smul, norm_imQ (hv1 _), mul_one, norm_mul, Real.norm_two] at h8
  refine le_trans (le_of_eq (congrArg _ ?_)) ((le_mul_of_one_le_left (norm_nonneg _)
    one_le_two).trans h8)
  ring

end SeibergWitten.VortexEnd
