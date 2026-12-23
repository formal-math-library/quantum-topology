/-
The complex structure of a holomorphic curve from the coefficients of its linearised equation.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartOperator
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting

/-!
# The complex structure of a curve and its linearised equation

The zeros of a normal section are a holomorphic curve, and the linearised equation has coefficients
in coordinates of the curve.  If they are multiplications with complex numbers near those of the
operator `∂/∂x + i ∂/∂y`, then they determine the complex structure of the tangent planes.

## Main result

* `SeibergWitten.VortexSurface.IsSurfaceChart.imQ_mul_eq_add`: the complex structure of a curve.
-/

open Complex Manifold SeibergWitten.LargeField SeibergWitten.VortexPosition Set
open scoped ContDiff Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- **The complex structure of a holomorphic curve** in terms of the coefficients of its linearised
equation, if their factors are complex numbers near `1`. -/
theorem IsSurfaceChart.imQ_mul_eq_add {K : ℝ} {U : Set ℂ} {F : ℂ → ℝ × Y} {E : ℂ → ℂ →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → ℂ →L[ℝ] ℂ} (hF : IsSurfaceChart he v K U F E A A' C)
    (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {z n n' : ℂ} (hz : z ∈ U)
    (hn : ‖n - 1‖ ≤ 1 / 8) (hA : ∀ b, A z b = n * (I * b)) (hA' : ∀ b, A' z b = -(n * (n' * b)))
    {h h' : ℍ[ℝ]}
    (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h)
    (hh' : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) h') :
    n.re = 1 ∧ (n * n').im = 0 ∧
      imQ (v (F z).1 (F z).2) * h = n.im • h + (n * n').re • h' := by
  obtain ⟨N, G, J, hG, hzN, hN⟩ := hF.exists_isComplexChart z hz
  obtain ⟨-, hGF, hE, hA1, hA2, -⟩ := hN z hzN
  have hGd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) G (z, 0) :=
    (hG.contMDiffOn.contMDiffAt (hG.isOpen.mem_nhds hzN)).mdifferentiableAt (by simp)
  have hev : ∀ᶠ x in 𝓝 z, (x, (0 : ℂ)) ∈ N :=
    (Continuous.prodMk_left (0 : ℂ)).continuousAt.eventually (hG.isOpen.mem_nhds hzN)
  -- the tangent vectors of the curve
  have h1 (a : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z a =
      tangentVector e (F z) (boxQuaternion he G (z, 0) (a, 0)) := by
    have h2 := (hGd.hasMFDerivAt.comp z (f := fun x : ℂ => (x, (0 : ℂ)))
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℂ) z)).hasMFDerivAt).congr_of_eventuallyEq
        (f₁ := F) (hev.mono fun x hx => (hN x hx).2.1.symm)
    rw [h2.mfderiv, ← hGF, tangentVector_boxQuaternion, boxDeriv_eq_mfderiv hGd]
    rfl
  set M := boxQuaternion he G (z, 0)
  have h2 (b : ℂ) : E z b = M (0, b) := by
    refine injective_tangentVector he (p := F z) ?_
    rw [← hE, ← hGF, tangentVector_boxQuaternion, boxDeriv_eq_mfderiv hGd]
  have h3 (a : ℂ × ℂ) : ‖a‖ ≤ K * ‖M a‖ ∧ ‖M a‖ ≤ K * ‖a‖ := by
    have h3 := hF.norm_le z hz a.1 a.2 _ (h1 a.1)
    rwa [h2, ← map_add, Prod.mk_add_mk, add_zero, zero_add] at h3
  have h4 := hG.isCurvePoint hS.contMDiff_field hS.field_ne_zero hS.contMDiff hS.dotProduct_self
    hS.isNormalSection hzN h3 (hev.mono fun x hx => by
      rw [(hN x hx).2.1]
      exact h0 x (hN x hx).1)
  -- the curve is holomorphic
  have h5 (a : ℂ) : (J (z, 0) (a, 0)).2 = 0 := by
    refine h4.injective_chartNormal ?_
    rw [← h4.apply_eq, hG.boxQuaternion_apply hzN, h4.apply_imQ_mul, h4.apply_tangent, mul_zero,
      neg_zero, map_zero]
  have h6 (x : ℂ × ℂ) : J (z, 0) (J (z, 0) x) = -x := by
    have h7 : M (J (z, 0) (J (z, 0) x) + x) = 0 := by
      rw [map_add, hG.boxQuaternion_apply hzN, hG.boxQuaternion_apply hzN, ← mul_assoc,
        imQ_mul_self_of_unit (hS.dotProduct_self _ _)]
      simp [M]
    have h8 := (h3 (J (z, 0) (J (z, 0) x) + x)).1
    rw [h7, norm_zero, mul_zero, norm_le_zero_iff] at h8
    exact eq_neg_of_add_eq_zero_left h8
  obtain ⟨α, hα⟩ : ∃ α, α = (J (z, 0) (1, 0)).1.re := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = (J (z, 0) (1, 0)).1.im := ⟨_, rfl⟩
  have h7 : J (z, 0) (1, 0) = α • (1, 0) + β • (I, 0) := by
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [h5, hα, hβ]
  have h8 : n * n' = β := by
    have h9 := hA' 1
    rw [hA2, mul_one] at h9
    simpa [curveTurn, ← hβ] using h9.symm
  have h9 (b : ℂ) : (J (z, 0) (0, b)).2 = (n * I + α) * b := by
    have h9 := hA b
    rw [hA1] at h9
    change (J (z, 0) (0, b)).2 - (J (z, 0) (1, 0)).1.re • b = _ at h9
    rw [← hα, real_smul] at h9
    linear_combination h9
  have h10 : (n * I + α) * (n * I + α) = -1 := by
    have h11 : J (z, 0) (0, 1) = ((J (z, 0) (0, 1)).1, 0) + (0, n * I + α) :=
      Prod.ext (by simp) (by simp [h9])
    have h12 := congrArg Prod.snd (h6 (0, 1))
    rw [h11, map_add, Prod.snd_add, h5, h9, zero_add] at h12
    exact h12
  have h11 : n = 1 + α * I := by
    have h12 : (n - (1 + α * I)) * (n - (-1 + α * I)) = 0 := by
      linear_combination -h10 + (n * n + α * α) * I_sq
    refine sub_eq_zero.1 ((mul_eq_zero.1 h12).resolve_right fun h13 => ?_)
    have h14 := (abs_re_le_norm (n - 1)).trans hn
    rw [sub_eq_zero.1 h13] at h14
    norm_num at h14
  refine ⟨by simp [h11], by simp [h8], ?_⟩
  rw [injective_tangentVector he (p := F z) (hh.symm.trans (h1 1)),
    injective_tangentVector he (p := F z) (hh'.symm.trans (h1 I)), ← hGF,
    ← hG.boxQuaternion_apply hzN, h7, map_add, map_smul, map_smul, h8, h11]
  simp [M]

end SeibergWitten.VortexSurface
