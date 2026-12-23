/-
The unit ball of four-space with its coordinate fields, and maps to the circle along paths.
-/
import Canon.Lemmas.Manifold.BasisFrame
import Canon.Lemmas.Manifold.FrameIdentification.OpenPiece
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The unit ball of four-space

The ball has the coordinate fields as a frame, and a smooth path from its centre to each point.
Along a path a map to the circle turns by the integral of its angular form.
-/

noncomputable section

namespace Supplements.UnitBall

open scoped Manifold ContDiff
open Set Manifold MeasureTheory

/-- A path on the unit circle is turned by the integral of its angular speed. -/
theorem circle_path_eq {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (h1 : ∀ s, ‖G s‖ = 1) :
    G 1 = G 0 * Complex.exp ((∫ s in (0 : ℝ)..1, ((G s)⁻¹ * deriv G s).im : ℝ) * Complex.I) := by
  have h0 (s : ℝ) : G s ≠ 0 := fun h => by simpa [h] using h1 s
  have hd (s : ℝ) : HasDerivAt G (deriv G s) s := (hG.differentiable (by simp) s).hasDerivAt
  have hJ : Continuous fun s => ((G s)⁻¹ * deriv G s).im :=
    Complex.continuous_im.comp ((hG.continuous.inv₀ h0).mul (hG.continuous_deriv (by simp)))
  have hre (s : ℝ) : ((G s)⁻¹ * deriv G s).re = 0 := by
    have h2 : HasDerivAt (fun s => ‖G s‖ ^ 2) (2 * inner ℝ (G s) (deriv G s)) s := (hd s).norm_sq
    have h3 : (fun s => ‖G s‖ ^ 2) = fun _ => 1 := funext fun s => by rw [h1, one_pow]
    rw [h3] at h2
    have h4 := h2.unique (hasDerivAt_const s 1)
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h1]
    simpa [Complex.inner, mul_comm] using h4
  have hc : ∀ s, HasDerivAt (fun s => G s * Complex.exp
      (-((∫ r in (0 : ℝ)..s, ((G r)⁻¹ * deriv G r).im : ℝ) * Complex.I))) 0 s := fun s => by
    have h2 := (((intervalIntegral.integral_hasDerivAt_right (hJ.intervalIntegrable 0 s)
      (hJ.stronglyMeasurableAtFilter _ _) hJ.continuousAt).ofReal_comp.mul_const
        Complex.I).neg).cexp
    refine ((hd s).mul h2).congr_deriv ?_
    have h3 : deriv G s = G s * ((((G s)⁻¹ * deriv G s).im : ℝ) * Complex.I) := by
      have h4 : ((((G s)⁻¹ * deriv G s).im : ℝ) * Complex.I : ℂ) = (G s)⁻¹ * deriv G s := by
        apply Complex.ext <;> simp [hre s]
      rw [h4, mul_inv_cancel_left₀ (h0 s)]
    generalize (((G s)⁻¹ * deriv G s).im : ℝ) = J at h3 ⊢
    rw [h3]
    ring
  have h2 := is_const_of_deriv_eq_zero (fun s => (hc s).differentiableAt)
    (fun s => (hc s).deriv) 1 0
  simp only [intervalIntegral.integral_same, Complex.ofReal_zero, zero_mul, neg_zero,
    Complex.exp_zero, mul_one] at h2
  rw [← h2, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

variable {E H X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [Fintype ι]
  {e : ι → (x : X) → TangentSpace I x}

/-- Along a path with velocity `∑ i, v i • e i` a map to the circle turns by the integral of its
angular form. -/
theorem circle_map_eq {γ : ℝ → X} {v : ℝ → ι → ℝ} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ)
    (h : ∀ s, mfderiv 𝓘(ℝ) I γ s (1 : ℝ) = ∑ i, v s i • e i (γ s)) {g : X → ℂ}
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1) :
    (Continuous fun s => ∑ i, v s i * ((g (γ s))⁻¹ * frameDeriv e i g (γ s)).im) ∧
      g (γ 1) = g (γ 0) * Complex.exp ((∫ s in (0 : ℝ)..1,
        ∑ i, v s i * ((g (γ s))⁻¹ * frameDeriv e i g (γ s)).im : ℝ) * Complex.I) := by
  have hG : ContDiff ℝ ∞ fun s => g (γ s) := (hg.comp hγ).contDiff
  have h0 (x : X) : g x ≠ 0 := fun h => by simpa [h] using hg1 x
  have hd (s : ℝ) : ((g (γ s))⁻¹ * deriv (fun s => g (γ s)) s).im =
      ∑ i, v s i * ((g (γ s))⁻¹ * frameDeriv e i g (γ s)).im := by
    have h1 : deriv (fun s => g (γ s)) s =
        mfderiv I 𝓘(ℝ, ℂ) g (γ s) (mfderiv 𝓘(ℝ) I γ s (1 : ℝ)) := by
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply s (hg.mdifferentiable (by simp) _)
        (hγ.mdifferentiable (by simp) s) _
    have h2 : deriv (fun s => g (γ s)) s = ∑ i, v s i • frameDeriv e i g (γ s) := by
      rw [h1, h]
      exact (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
    rw [h2, Finset.mul_sum, Complex.im_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, Complex.smul_im, smul_eq_mul]
  have h1 := circle_path_eq hG fun s => hg1 (γ s)
  have h2 : Continuous fun s => ((g (γ s))⁻¹ * deriv (fun s => g (γ s)) s).im :=
    Complex.continuous_im.comp ((hG.continuous.inv₀ fun s => h0 (γ s)).mul
      (hG.continuous_deriv (by simp)))
  simp only [hd] at h1 h2
  exact ⟨h2, h1⟩

/-- The open unit ball of four-space. -/
def unitBall : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 4)) :=
  ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The coordinate fields on the ball. -/
def ballFrame (i : Fin 4) (x : unitBall) : TangentSpace (𝓡 4) x :=
  EuclideanSpace.single i (1 : ℝ)

/-- They are a frame. -/
theorem isLocalFrameOn_ballFrame :
    IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ ballFrame univ := by
  have h := isLocalFrameOn_opens (S := unitBall)
    (isLocalFrameOn_basisFrame (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis)
    (fun _ => contMDiff_const (c := (1 : ℝ))) fun _ _ => one_ne_zero
  have e : ballFrame = fun i (x : unitBall) =>
      ((1 : ℝ) • basisFrame (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i
        (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4)) := by
    funext i x
    rw [one_smul]
    exact ((EuclideanSpace.basisFun (Fin 4) ℝ).coe_toBasis ▸
      EuclideanSpace.basisFun_apply (Fin 4) ℝ i).symm
  rwa [e]

/-- The centre of the ball. -/
def centre : unitBall :=
  ⟨0, Metric.mem_ball_self one_pos⟩

/-- A path in the ball from its centre to the point `x`. -/
def ray (x : unitBall) (s : ℝ) : unitBall :=
  ⟨Real.smoothTransition s • (x : EuclideanSpace ℝ (Fin 4)), by
    have h := x.2
    simp only [unitBall, TopologicalSpace.Opens.mem_mk, Metric.mem_ball, dist_zero_right] at h ⊢
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg s)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one s)).trans_lt h⟩

/-- The path starts at the centre and ends at `x`. -/
theorem ray_zero_one (x : unitBall) : ray x 0 = centre ∧ ray x 1 = x :=
  ⟨Subtype.ext (by simp [ray, centre]), Subtype.ext (by simp [ray])⟩

/-- The path is smooth. -/
theorem contMDiff_ray (x : unitBall) : ContMDiff 𝓘(ℝ) (𝓡 4) ∞ (ray x) :=
  contMDiff_opens_iff.2 (Real.smoothTransition.contDiff.smul contDiff_const).contMDiff

/-- The coordinates of its velocity. -/
def raySpeed (x : unitBall) (s : ℝ) (i : Fin 4) : ℝ :=
  deriv Real.smoothTransition s * (x : EuclideanSpace ℝ (Fin 4)) i

/-- They are smooth. -/
theorem contDiff_raySpeed (x : unitBall) : ContDiff ℝ ∞ (raySpeed x) :=
  contDiff_pi.2 fun _ => (Real.smoothTransition.contDiff.deriv' (n := ∞)).mul contDiff_const

/-- The velocity of the path. -/
theorem mfderiv_ray (x : unitBall) (s : ℝ) : mfderiv 𝓘(ℝ) (𝓡 4) (ray x) s (1 : ℝ) =
    ∑ i, raySpeed x s i • ballFrame i (ray x s) := by
  have h1 := mfderiv_comp_apply s (contMDiff_subtype_val.mdifferentiable one_ne_zero (ray x s))
    ((contMDiff_ray x).mdifferentiable (by simp) s) (1 : ℝ)
  rw [mfderiv_opens_subtype_val] at h1
  have h2 : HasDerivAt (fun s => Real.smoothTransition s • (x : EuclideanSpace ℝ (Fin 4)))
      (deriv Real.smoothTransition s • (x : EuclideanSpace ℝ (Fin 4))) s :=
    ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero s).hasDerivAt.smul_const _
  refine h1.symm.trans ?_
  rw [mfderiv_eq_fderiv]
  refine (fderiv_apply_one_eq_deriv.trans h2.deriv).trans ?_
  simp_rw [raySpeed, mul_smul]
  rw [← Finset.smul_sum]
  refine congrArg (deriv Real.smoothTransition s • ·) ?_
  have h3 := (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr (x : EuclideanSpace ℝ (Fin 4))
  simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h3
  exact h3.symm

/-- The complex structure of the spinors over the ball. -/
def ballField (_ : unitBall) : Fin 3 → ℝ :=
  ![1, 0, 0]

/-- Some map to the circle turns between the centre and a point by neither zero nor a half. -/
theorem exists_circle_map : ∃ (x : unitBall) (g : unitBall → ℂ), ContMDiff (𝓡 4) 𝓘(ℝ, ℂ) ∞ g ∧
    (∀ y, ‖g y‖ = 1) ∧ g centre = 1 ∧ g x ^ 2 ≠ 1 := by
  have hx : EuclideanSpace.single 0 (1 / 2) ∈ unitBall := by
    rw [unitBall, TopologicalSpace.Opens.mem_mk, mem_ball_zero_iff, PiLp.norm_single]
    norm_num
  have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => Complex.exp ((y 0 : ℝ) * Complex.I) :=
    ((Complex.ofRealCLM.comp (EuclideanSpace.proj (0 : Fin 4))).contDiff.mul contDiff_const).cexp
  refine ⟨⟨_, hx⟩, fun y => Complex.exp ((y : EuclideanSpace ℝ (Fin 4)) 0 * Complex.I),
    h1.contMDiff.comp contMDiff_subtype_val, fun y => Complex.norm_exp_ofReal_mul_I _,
    by simp [centre], fun h => ?_⟩
  have h2 : Real.sin 1 = 0 := by
    have h3 := congrArg Complex.im h
    rw [← Complex.exp_nat_mul] at h3
    simpa [Complex.exp_im, mul_comm, ← mul_assoc] using h3
  exact (Real.sin_pos_of_pos_of_le_one one_pos le_rfl).ne' h2

end Supplements.UnitBall
