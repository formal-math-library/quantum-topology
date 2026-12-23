/-
The vacuum of a static field without zeros.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.HarmonicForm
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion

/-!
# The vacuum of a static field

Let `F` be a field without zeros on a three-manifold, and let `ψ` be a spinor with `ψ n ψ* = F`. For
the perturbation `2 κ ρ² F` the spinor `ρ √(2 κ) ψ` and the connection for which it is harmonic
nearly solve the Seiberg-Witten equations. With a small correction of the spinor the error is of the
order `1 / ρ`.

## Main result

* `SeibergWitten.VortexSurface.exists_norm_pathError_harmonicForm_le`
-/

open Filter Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- The correction of a spinor. -/
private theorem add_mul_imQ_mul_star {n d F : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {ψ : ℍ[ℝ]} (h0 : ψ ≠ 0)
    (hF : ψ * imQ n * star ψ = imQ F) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) {χ : ℍ[ℝ]}
    (hχ : χ = -(2 * √(2 * κ) * ‖ψ‖ ^ 2)⁻¹ • (imQ d * ψ * imQ n)) :
    ((ρ * √(2 * κ)) • ψ + ρ⁻¹ • χ) * imQ n * star ((ρ * √(2 * κ)) • ψ + ρ⁻¹ • χ) =
      (2 * κ * ρ ^ 2) • imQ F + imQ d + (ρ⁻¹) ^ 2 • (χ * imQ n * star χ) := by
  have h1 := imQ_mul_self_of_dotProduct_self hn
  have h2 : ψ * star ψ = ((‖ψ‖ ^ 2 : ℝ) : ℍ[ℝ]) := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, sq]
  have h3 : ‖ψ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h0)
  have h4 : √(2 * κ) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have h5 : √(2 * κ) ^ 2 = 2 * κ := Real.sq_sqrt (by positivity)
  have h6 : χ * imQ n * star ψ = (2 * √(2 * κ))⁻¹ • imQ d := by
    rw [hχ, smul_mul_assoc, smul_mul_assoc, mul_assoc _ (imQ n) (imQ n), h1, mul_neg_one, neg_mul,
      mul_assoc (imQ d), h2, Quaternion.mul_coe_eq_smul, smul_neg, neg_smul, neg_neg, smul_smul]
    congr 1
    field_simp
  have h7 : ψ * imQ n * star χ = (2 * √(2 * κ))⁻¹ • imQ d := by
    have h8 := congrArg star h6
    rw [star_mul, star_mul, star_star, star_imQ, Quaternion.star_smul, star_imQ, neg_mul, mul_neg,
      smul_neg, neg_inj, ← mul_assoc] at h8
    exact h8
  rw [star_add, Quaternion.star_smul, Quaternion.star_smul]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hF, h6, h7, smul_smul]
  have h8 : ρ * √(2 * κ) * (ρ * √(2 * κ)) = 2 * κ * ρ ^ 2 := by linear_combination ρ ^ 2 * h5
  have h9 : ρ * √(2 * κ) * (ρ⁻¹ * (2 * √(2 * κ))⁻¹) = 1 / 2 := by field_simp
  have h10 : ρ⁻¹ * (ρ * √(2 * κ) * (2 * √(2 * κ))⁻¹) = 1 / 2 := by field_simp
  linear_combination (norm := module) h8 • imQ F + (h9 + h10) • imQ d

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [CompactSpace Y] [T2Space Y]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {κ : ℝ} (hκ : 0 < κ) {U : Set Y}
  (hU : IsOpen U)
include hU

/-- Functions which are smooth near a point are smooth after a change far away. -/
private theorem exists_contMDiff_eventuallyEq_of_mem {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {f : Y → W} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, W) ∞ f U) {y : Y} (hy : y ∈ U) :
    ∃ g : Y → W, ContMDiff (𝓡 3) 𝓘(ℝ, W) ∞ g ∧ g =ᶠ[𝓝 y] f :=
  exists_contMDiff_eventuallyEq (I := 𝓡 3) (by
    filter_upwards [hU.mem_nhds hy] with z hz using hf.contMDiffAt (hU.mem_nhds hz))

variable {P φ : Y → ℍ[ℝ]} (hP : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ P U)
include hn hP

/-- The Dirac operator of a static connection. -/
private theorem contMDiffOn_pathDirac (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ U) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (pathDirac he u (fun _ => P) (fun _ => φ) 0) U := by
  intro y hy
  obtain ⟨P', hP', h1⟩ := exists_contMDiff_eventuallyEq_of_mem hU hP hy
  obtain ⟨φ', hφ', h2⟩ := exists_contMDiff_eventuallyEq_of_mem hU hφ hy
  have h3 : IsSmoothFunctionFamily (pathDirac he u (fun _ => P') fun _ => φ') :=
    contMDiff_pathDirac hn (LargeField.isSmoothFunctionFamily_const hP')
      (LargeField.isSmoothFunctionFamily_const hφ')
  refine ((h3.contMDiff 0 y).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h1.eventuallyEq_nhds, h2.eventuallyEq_nhds] with z h4 h5
  exact pathDirac_congr h4.eq_of_nhds.symm ((continuous_snd.tendsto (0, z)).eventually h5.symm)

/-- The curvature of a static connection. -/
private theorem contMDiffOn_pathCurvature :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (pathCurvature he u (fun _ => P) 0) U := by
  intro y hy
  obtain ⟨P', hP', h1⟩ := exists_contMDiff_eventuallyEq_of_mem hU hP hy
  have h3 : IsSmoothFunctionFamily (pathCurvature he u fun _ => P') :=
    contMDiff_pathCurvature hn (LargeField.isSmoothFunctionFamily_const hP')
  refine ((h3.contMDiff 0 y).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h1.eventuallyEq_nhds] with z h4
  exact pathCurvature_congr ((continuous_snd.tendsto (0, z)).eventually h4.symm)

omit hn hU [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] in
/-- Products of quaternions. -/
private theorem contMDiffOn_mul (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ U) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => P y * φ y) U :=
  ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contMDiff.comp_contMDiffOn hP).clm_apply hφ

omit hP in
include hn1 hκ in
/-- **The vacuum of a static field** without zeros nearly solves the equations. -/
theorem exists_norm_pathError_harmonicForm_le {K : Set Y} (hK : IsCompact K) (hKU : K ⊆ U)
    {F b₀ : Y → Fin 3 → ℝ} (hb₀ : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b₀ U) {ψ : Y → ℍ[ℝ]}
    (hψ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ U) (hψ0 : ∀ y ∈ U, ψ y ≠ 0)
    (h : ∀ y ∈ U, ψ y * imQ (direction he u y) * star (ψ y) = imQ (F y)) :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (harmonicForm he u (fun _ => ψ) 0) U ∧
    ∃ (C : ℝ) (χ : Y → ℍ[ℝ]), ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ U ∧ ∀ ρ, 1 ≤ ρ → ∀ t, ∀ y ∈ K,
      ‖harmonicForm he u (fun _ => ψ) t y‖ ≤ C ∧ ‖χ y‖ ≤ C ∧
      ‖pathError he u (fun _ y => (2 * κ * ρ ^ 2) • F y - b₀ y) (harmonicForm he u fun _ => ψ)
        (fun _ y => (ρ * √(2 * κ)) • ψ y + ρ⁻¹ • χ y) t y‖ ≤ C / ρ := by
  have hn' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => imQ (direction he u y)) U :=
    (imQCLM.contMDiff.comp hn).contMDiffOn
  have hr : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => (‖ψ y‖ ^ 2)⁻¹) U := fun y hy =>
    (ContDiffAt.inv (contDiff_norm_sq ℝ).contDiffAt (pow_ne_zero 2
      (norm_ne_zero_iff.2 (hψ0 y hy)))).contMDiffAt.comp_contMDiffWithinAt y (hψ y hy)
  -- the connection does not depend on the time
  obtain ⟨P, hP⟩ : ∃ P, P = harmonicForm he u (fun _ => ψ) 0 := ⟨_, rfl⟩
  have h1 : harmonicForm he u (fun _ => ψ) = fun _ => P := by
    funext t y
    simp only [hP, harmonicForm, pathDirac, deriv_const, Pi.zero_apply]
  have h2 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ P U := by
    have h3 := contMDiffOn_pathDirac (he := he) hn hU (P := 0) contMDiffOn_const hψ
    have h4 := starQuaternionCLM.contMDiff.comp_contMDiffOn (contMDiffOn_mul (contMDiffOn_mul h3
      hn') (starQuaternionCLM.contMDiff.comp_contMDiffOn hψ))
    exact (((contMDiffOn_const (c := (-2 : ℝ))).mul hr).smul h4).congr fun y _ => by
      rw [hP, harmonicForm, ← neg_mul]
      rfl
  -- the correction
  have h3 := contMDiffOn_pathCurvature hn hU h2
  obtain ⟨d, hd⟩ : ∃ d, d = fun y => imPart (pathCurvature he u (fun _ => P) 0 y) - b₀ y := ⟨_, rfl⟩
  have h4 : ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ d U :=
    hd ▸ (imVecCLM.contMDiff.comp_contMDiffOn h3).sub hb₀
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = fun y => -(2 * √(2 * κ) * ‖ψ y‖ ^ 2)⁻¹ •
    (imQ (d y) * ψ y * imQ (direction he u y)) := ⟨_, rfl⟩
  have h5 : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ χ U := by
    have h6 := contMDiffOn_mul (contMDiffOn_mul (imQCLM.contMDiff.comp_contMDiffOn h4) hψ) hn'
    have h7 (y : Y) : -(2 * √(2 * κ) * ‖ψ y‖ ^ 2)⁻¹ = -(2 * √(2 * κ))⁻¹ * (‖ψ y‖ ^ 2)⁻¹ := by
      rw [mul_inv, neg_mul]
    exact (((contMDiffOn_const (c := -(2 * √(2 * κ))⁻¹)).mul hr).smul h6).congr fun y _ => by
      simp only [hχ, h7]
      rfl
  have h6 := contMDiffOn_pathDirac (he := he) hn hU h2 h5
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (h2.continuousOn.mono hKU)
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (h5.continuousOn.mono hKU)
  obtain ⟨C₃, hC₃⟩ := hK.exists_bound_of_continuousOn (h6.continuousOn.mono hKU)
  refine ⟨hP ▸ h2, max C₁ (max C₂ (C₂ ^ 2 / 2 + C₃)), χ, h5, fun ρ hρ t y hy => ?_⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
  rw [h1]
  refine ⟨(hC₁ y hy).trans (le_max_left _ _),
    (hC₂ y hy).trans ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right ((le_max_right C₂ _).trans (le_max_right C₁ _))
    hρ0.le)
  have hy' := hKU hy
  -- the spinors are differentiable
  have h7 {φ : Y → ℍ[ℝ]} (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ U) :
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × Y => φ p.2) (t, y) :=
    ((hφ.contMDiffAt (hU.mem_nhds hy')).mdifferentiableAt (by simp)).comp (t, y)
      mdifferentiableAt_snd
  have h8 : pathDirac he u (fun _ => P)
      (fun _ y => (ρ * √(2 * κ)) • ψ y + ρ⁻¹ • χ y) t y =
        ρ⁻¹ • pathDirac he u (fun _ => P) (fun _ => χ) 0 y := by
    have h9 (c : ℝ) {φ : Y → ℍ[ℝ]} (hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ U) :
        pathDirac he u (fun _ => P) (fun _ z => c • φ z) t y =
          c • pathDirac he u (fun _ => P) (fun _ => φ) t y := by
      rw [pathDirac_smul (c := fun _ _ => c) mdifferentiableAt_const (h7 hφ)]
      simp [pathGradient, pathDeriv_const]
    rw [pathDirac_add (φ := fun _ z => (ρ * √(2 * κ)) • ψ z) ((h7 hψ).const_smul _)
      ((h7 h5).const_smul _), h9 _ hψ, h9 _ h5, ← h1, pathDirac_harmonicForm (hn1 y) (hψ0 y hy'),
      smul_zero, zero_add, h1]
    simp only [pathDirac, deriv_const]
  have h9 : pathCurvature he u (fun _ => P) t y -
      ((ρ * √(2 * κ)) • ψ y + ρ⁻¹ • χ y) * imQ (direction he u y) *
        star ((ρ * √(2 * κ)) • ψ y + ρ⁻¹ • χ y) + imQ ((2 * κ * ρ ^ 2) • F y - b₀ y) =
      -((ρ⁻¹) ^ 2 • (χ y * imQ (direction he u y) * star (χ y))) := by
    have h10 : pathCurvature he u (fun _ => P) t y = imQ (d y) + imQ (b₀ y) := by
      have h11 : pathCurvature he u (fun _ => P) t y = pathCurvature he u (fun _ => P) 0 y := by
        simp only [pathCurvature, deriv_const]
      have h12 : imQ (d y) = pathCurvature he u (fun _ => P) 0 y - imQ (b₀ y) := by
        rw [hd]
        exact (map_sub imQCLM _ _).trans (congrArg (· - _) rfl)
      rw [h11, h12, sub_add_cancel]
    have h11 : imQ ((2 * κ * ρ ^ 2) • F y - b₀ y) = (2 * κ * ρ ^ 2) • imQ (F y) - imQ (b₀ y) :=
      (map_sub imQCLM _ _).trans (congrArg (· - _) (map_smul imQCLM _ _))
    rw [add_mul_imQ_mul_star (hn1 y) (hψ0 y hy') (h y hy') hκ hρ0 (congrFun hχ y), h10, h11]
    abel
  rw [pathError, h8, h9]
  have h10 (a b : ℍ[ℝ]) : (WithLp.toLp 2 (a, b) : SpinorPair) =
      WithLp.toLp 2 (a, 0) + WithLp.toLp 2 (0, b) := by
    rw [← WithLp.toLp_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [h10, add_div]
  refine norm_add_le_of_le ((WithLp.norm_toLp_fst 2 _ _ _).trans_le ?_)
    ((WithLp.norm_toLp_snd 2 _ _ _).trans_le ?_)
  · have h11 : ‖χ y * imQ (direction he u y) * star (χ y)‖ ≤ C₂ ^ 2 := by
      rw [norm_mul, norm_mul, norm_star, norm_imQ (hn1 y), mul_one, ← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hC₂ y hy) 2
    rw [norm_smul, norm_neg, norm_smul, Real.norm_of_nonneg one_half_pos.le,
      Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_of_le_one (by positivity)
      (inv_le_one_of_one_le₀ hρ) two_ne_zero) h11 (norm_nonneg _) (by positivity))
        one_half_pos.le).trans_eq (by ring)
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hC₃ y hy) hρ0.le

end SeibergWitten.VortexSurface
