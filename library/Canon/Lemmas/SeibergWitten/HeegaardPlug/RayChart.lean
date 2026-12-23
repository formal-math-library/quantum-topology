/-
Coordinates on the surface of a holomorphic disc, along the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedAxis
import Canon.Lemmas.SeibergWitten.VortexSurface.Ambient
import Canon.Lemmas.SeibergWitten.VortexSurface.SurfaceChart
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Coordinates along the rays of the handles

The surfaces of holomorphic discs, and those of lines that move, run into the zeros of the field
along the rays of the handles, where the metric is flat. There the linearised equation is that of a
wall: the coefficient is the rate at which the lines leave the ray.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.axis_notMem`: points of the axes off the balls about the
  zeros.
* `SeibergWitten.HeegaardPlug.ExactField.IsScaled.exists_isSurfaceChart_ray`: the coordinates.
-/

open Complex Manifold Metric Set SeibergWitten.VortexSurface Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Structure

variable {σ μ : ℝ} {m : ℝ → ℝ} (hσ : σ * σ = 1)

/-- Tangent vectors near the ray as quaternions. -/
private def rayTangent (σ : ℝ) (hσ : σ * σ = 1) : (ℂ × ℂ) ≃L[ℝ] ℍ[ℝ] :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun a => ⟨a.1.im, a.1.re, a.2.re, σ * a.2.im⟩
      invFun := fun h => (⟨h.imI, h.re⟩, ⟨h.imJ, σ * h.imK⟩)
      map_add' := fun a b => by ext <;> simp [mul_add] <;> rfl
      map_smul' := fun r a => by ext <;> simp <;> first | rfl | exact mul_left_comm _ _ _
      left_inv := fun a => by
        refine Prod.ext rfl (Complex.ext rfl ?_)
        simp [← mul_assoc, hσ]
      right_inv := fun h => by ext <;> simp [← mul_assoc, hσ] }

/-- The direction of the field near the ray. -/
private def rayDirection (σ μ : ℝ) (m : ℝ → ℝ) (x : ℂ × ℂ) : Fin 3 → ℝ :=
  (√(1 + (m (x.1.re / μ) / μ) ^ 2 * ‖x.2‖ ^ 2))⁻¹ •
    ![σ, σ * (m (x.1.re / μ) / μ) * x.2.re, -(m (x.1.re / μ) / μ * x.2.im)]

private theorem contDiff_rayDirection (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (rayDirection σ μ m) := by
  have h1 : ContDiff ℝ ∞ fun x : ℂ × ℂ => m (x.1.re / μ) / μ :=
    (hm.comp ((reCLM.contDiff.comp contDiff_fst).div_const μ)).div_const μ
  have h2 (x : ℂ × ℂ) : 0 < 1 + (m (x.1.re / μ) / μ) ^ 2 * ‖x.2‖ ^ 2 := by positivity
  refine ContDiff.smul (ContDiff.inv (ContDiff.sqrt (contDiff_const.add
    ((h1.pow 2).mul (contDiff_snd.norm_sq ℝ))) fun x => (h2 x).ne') fun x =>
      (Real.sqrt_pos.2 (h2 x)).ne') (contDiff_pi.2 fun k => ?_)
  fin_cases k
  · exact contDiff_const
  · exact (contDiff_const.mul h1).mul (reCLM.contDiff.comp contDiff_snd)
  · exact (h1.mul (imCLM.contDiff.comp contDiff_snd)).neg

/-- The almost complex structure near the ray. -/
private def rayStructure (hσ : σ * σ = 1) (μ : ℝ) (m : ℝ → ℝ) (x : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
  ((rayTangent σ hσ).symm : ℍ[ℝ] →L[ℝ] ℂ × ℂ).comp (.comp (.mul ℝ ℍ[ℝ] (imQ (rayDirection σ μ m x)))
    (rayTangent σ hσ : ℂ × ℂ →L[ℝ] ℍ[ℝ]))

private theorem rayTangent_apply (a : ℂ × ℂ) : (rayTangent σ hσ a).re = a.1.im ∧
    (rayTangent σ hσ a).imI = a.1.re ∧ (rayTangent σ hσ a).imJ = a.2.re ∧
      (rayTangent σ hσ a).imK = σ * a.2.im := ⟨rfl, rfl, rfl, rfl⟩

private theorem rayTangent_symm_apply (h : ℍ[ℝ]) :
    (rayTangent σ hσ).symm h = (⟨h.imI, h.re⟩, ⟨h.imJ, σ * h.imK⟩) := rfl

private theorem rayStructure_apply (x a : ℂ × ℂ) : rayStructure hσ μ m x a =
    (rayTangent σ hσ).symm (imQ (rayDirection σ μ m x) * rayTangent σ hσ a) := rfl

private theorem rayDirection_zero (z : ℂ) : rayDirection σ μ m (z, 0) = ![σ, 0, 0] := by
  simp [rayDirection]

private theorem contDiff_rayStructure (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (rayStructure hσ μ m) :=
  contDiff_const.clm_comp (((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp
    (imQCLM.contDiff.comp (contDiff_rayDirection hm))).clm_comp contDiff_const)

/-- The coefficients of the linearised equation. -/
private theorem coefficients_rayStructure (hm : ContDiff ℝ ∞ m) (z b : ℂ) :
    curveLead (rayStructure hσ μ m) z b = I * b ∧ curveTurn (rayStructure hσ μ m) z b = σ * b ∧
      curveTerm (rayStructure hσ μ m) z b = -(m (z.re / μ) / μ) * (I * conj b) := by
  have h1 : rayStructure hσ μ m (z, 0) (1, 0) = (⟨0, -σ⟩, 0) := by
    rw [rayStructure_apply, rayDirection_zero, rayTangent_symm_apply]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, rayTangent_apply]
  have h2 : rayStructure hσ μ m (z, 0) (0, b) = (0, I * b) := by
    rw [rayStructure_apply, rayDirection_zero, rayTangent_symm_apply]
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;>
      simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, rayTangent_apply, ← mul_assoc, hσ]
  refine ⟨?_, ?_, ?_⟩
  · simp [curveLead, h1, h2]
  · simp [curveTurn, h1]
  let w : ℂ := -(m (z.re / μ) / μ) * (I * conj b)
  let s (t : ℝ) : ℝ := (√(1 + (m (z.re / μ) / μ) ^ 2 * ‖t • b‖ ^ 2))⁻¹
  have h3 (t : ℝ) : (rayStructure hσ μ m (z, t • b) (1, 0)).2 = s t • t • w := by
    have h3 : rayDirection σ μ m (z, t • b) = s t • ![σ, σ * (m (z.re / μ) / μ) * (t • b).re,
      -(m (z.re / μ) / μ * (t • b).im)] := rfl
    rw [rayStructure_apply, rayTangent_symm_apply, h3]
    generalize s t = r
    refine Complex.ext ?_ ?_ <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, rayTangent_apply, w]
    · exact .inl (mul_left_comm _ _ _)
    · linear_combination r * (m (z.re / μ) / μ) * t * b.re * hσ
  have h4 : DifferentiableAt ℝ s 0 := by
    have h4 : DifferentiableAt ℝ (fun t : ℝ => ‖t • b‖ ^ 2) 0 :=
      ((differentiableAt_id (𝕜 := ℝ)).smul_const b).norm_sq ℝ
    exact ((h4.const_mul _).const_add 1).sqrt (by simp) |>.inv (by simp)
  have h5 : HasDerivAt (fun t : ℝ => s t • t • w) w 0 :=
    (h4.hasDerivAt.smul ((hasDerivAt_id (0 : ℝ)).smul_const w)).congr_deriv (by simp [s])
  have h6 : HasDerivAt (fun t : ℝ => (z, t • b)) ((0 : ℂ), b) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) z).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const b)
  have h7 := ((contDiff_rayStructure (μ := μ) hσ hm).differentiable (by simp)
    (z, (0 : ℝ) • b)).hasFDerivAt.comp_hasDerivAt 0 h6
  have h8 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt 0
    (h7.clm_apply (hasDerivAt_const (0 : ℝ) ((1 : ℂ), (0 : ℂ))))
  refine Eq.trans ?_ (h8.unique (h5.congr_of_eventuallyEq (.of_forall h3)))
  simp [curveTerm]

end Structure

private theorem rayDirection_dotProduct_self {σ μ : ℝ} {m : ℝ → ℝ} (hσ : σ * σ = 1) (x : ℂ × ℂ) :
    rayDirection σ μ m x ⬝ᵥ rayDirection σ μ m x = 1 := by
  have h1 : 0 < 1 + (m (x.1.re / μ) / μ) ^ 2 * ‖x.2‖ ^ 2 := by positivity
  have h2 : (√(1 + (m (x.1.re / μ) / μ) ^ 2 * ‖x.2‖ ^ 2))⁻¹ ^ 2 *
      (1 + (m (x.1.re / μ) / μ) ^ 2 * ‖x.2‖ ^ 2) = 1 := by
    rw [inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']
  have h3 : ‖x.2‖ ^ 2 = x.2.re * x.2.re + x.2.im * x.2.im := by
    rw [← normSq_eq_norm_sq, normSq_apply]
  rw [rayDirection, smul_dotProduct, dotProduct_smul, smul_smul, Matrix.vec3_dotProduct]
  generalize (√(1 + (m (x.1.re / μ) / μ) ^ 2 * ‖x.2‖ ^ 2))⁻¹ = r at h2 ⊢
  rw [h3] at h2
  simp
  linear_combination h2 + (r ^ 2 + r ^ 2 * (m (x.1.re / μ) / μ) ^ 2 * x.2.re ^ 2) * hσ

/-- Unit vectors with positive multiples that are equal. -/
private theorem eq_of_smul_eq_smul {v u : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) (hu : u ⬝ᵥ u = 1) {k r : ℝ}
    (hk : 0 < k) (hr : 0 < r) (h : k • v = r • u) : v = u := by
  have h1 := congrArg (fun w => w ⬝ᵥ w) h
  simp only [smul_dotProduct, dotProduct_smul, hv, hu, smul_eq_mul, mul_one] at h1
  obtain rfl : k = r := (mul_self_inj hk.le hr.le).1 h1
  exact smul_right_injective _ hk.ne' h

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

section Coordinates

variable {N : ExactField o} {w d σ μ B : ℝ} {H : Handle w d}
  {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}

/-- The coordinates of the handle near its ray. -/
private def rayPoint (σ μ : ℝ) : ℂ × ℂ →L[ℝ] ℂ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => (⟨x.1.re / μ, x.2.re / μ⟩, σ * x.2.im / μ)
      map_add' := fun x y => Prod.ext (Complex.ext (by simp; ring) (by simp; ring)) (by simp; ring)
      map_smul' := fun r x =>
        Prod.ext (Complex.ext (by simp; ring) (by simp; ring)) (by simp; ring) }

private theorem rayPoint_apply (x : ℂ × ℂ) :
    rayPoint σ μ x = (⟨x.1.re / μ, x.2.re / μ⟩, σ * x.2.im / μ) := rfl

/-- Coordinates on the product near the ray. -/
private def rayMap (φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M) (σ μ : ℝ)
    (x : ℂ × ℂ) : ℝ × M :=
  (x.1.im, φ (spacePoint (rayPoint σ μ x)))

variable (h : N.IsScaled H.toExactField σ μ B φ) (hσ : σ * σ = 1) (hμ : 0 < μ) {x : ℂ × ℂ}
  (hx : rayPoint σ μ x ∈ rayDomain H.tubeLength H.tubeWidth)
  (hxB : spacePoint (rayPoint σ μ x) ∈ ball 0 B)
include h hμ hx hxB

private theorem mfderiv_rayMap : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (rayMap φ σ μ) x ∧
    ∀ a, mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (rayMap φ σ μ) x a =
      tangentVector N.frame (rayMap φ σ μ x) (rayTangent σ hσ a) := by
  have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ (spacePoint (rayPoint σ μ x)) :=
    h.isSmoothChart.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds (h.source_eq ▸ hxB))
  let A : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    isBoundedLinearMap_spacePoint.toContinuousLinearMap.comp (rayPoint σ μ)
  let A' : ℂ × ℂ →L[ℝ] ℝ := imCLM.comp (.fst ℝ ℂ ℂ)
  refine ⟨A'.contMDiff.contMDiffAt.prodMk (h1.comp x A.contMDiff.contMDiffAt), fun a => ?_⟩
  have h2 := (A'.hasMFDerivAt (x := x)).prodMk
    ((h1.mdifferentiableAt (by simp)).hasMFDerivAt.comp x (A.hasMFDerivAt (x := x)))
  refine (congrArg (fun L : ℂ × ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L a) h2.mfderiv).trans ?_
  have h3 : spacePoint (rayPoint σ μ a) =
      H.vector ![(rayPoint σ μ a).1.re, (rayPoint σ μ a).1.im, (rayPoint σ μ a).2]
        (spacePoint (rayPoint σ μ x)) := by
    have h3 := H.isFlatRay.mfderiv_apply _ hx (rayPoint σ μ a)
    rw [mfderiv_eq_fderiv, isBoundedLinearMap_spacePoint.fderiv] at h3
    simp only [one_mul] at h3
    exact h3
  refine Prod.ext rfl ?_
  have h4 : mfderiv (𝓡 3) (𝓡 3) φ (spacePoint (rayPoint σ μ x)) (spacePoint (rayPoint σ μ a)) =
      (rayTangent σ hσ a).imI • N.frame 0 (rayMap φ σ μ x).2 +
        (rayTangent σ hσ a).imJ • N.frame 1 (rayMap φ σ μ x).2 +
          (rayTangent σ hσ a).imK • N.frame 2 (rayMap φ σ μ x).2 := by
    have h4 (k : Fin 3) (r s : ℝ) (hr : r * μ = s) :
        mfderiv (𝓡 3) (𝓡 3) φ (spacePoint (rayPoint σ μ x))
          (r • H.frame k (spacePoint (rayPoint σ μ x))) = s • N.frame k (rayMap φ σ μ x).2 := by
      rw [map_smul, h.mfderiv_frame _ hxB, smul_smul, hr]
      rfl
    rw [h3, ExactField.vector, map_sum, Fin.sum_univ_three]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (h4 0 _ _ (div_mul_cancel₀ _ hμ.ne'))
      (h4 1 _ _ (div_mul_cancel₀ _ hμ.ne'))) (h4 2 _ _ (div_mul_cancel₀ _ hμ.ne'))
  exact h4

omit hμ in
private theorem field_rayMap (hσ : σ * σ = 1) (hk : H.speed =ᶠ[𝓝 (x.1.re / μ)] 1) :
    N.field (rayMap φ σ μ x).2 =
      √(1 + (H.rate (x.1.re / μ) / μ) ^ 2 * ‖x.2‖ ^ 2) • rayDirection σ μ H.rate x := by
  have h1 : 0 < 1 + (H.rate (x.1.re / μ) / μ) ^ 2 * ‖x.2‖ ^ 2 := by positivity
  have h2 : deriv H.speed (x.1.re / μ) = 0 := by
    rw [hk.deriv_eq]
    exact deriv_const _ _
  refine (h.field_apply _ hxB).trans ?_
  rw [H.isFlatRay.field_apply _ hx, rayPoint_apply, rayDirection,
    smul_inv_smul₀ (Real.sqrt_pos.2 h1).ne', one_smul]
  simp only [hk.eq_of_nhds, h2, Pi.one_apply, sub_zero]
  ext k
  fin_cases k
  · simp
  · simp
    ring
  · simp
    linear_combination H.rate (x.1.re / μ) * x.2.im / μ * hσ

end Coordinates

/-- **Coordinates along the ray of a handle**, in any frame that is that of the handle near the
ray. The linearised equation is that of a wall, and lengths are those of the plane up to the factor
`2`. -/
theorem ExactField.IsScaled.exists_isSurfaceChart_ray {N : ExactField o} {w d σ μ B : ℝ}
    {H : Handle w d} {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) M}
    (h : N.IsScaled H.toExactField σ μ B φ) (hσ : |σ| = 1) (hμ : 0 < μ)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → M → Fin 3 → ℝ}
    (hv : ∀ t y, v t y ⬝ᵥ v t y = 1) {x₀ x₁ : ℝ} (hx₀ : 0 ≤ x₀) (hx₁ : x₁ ≤ H.tubeLength)
    (hx₁B : x₁ ≤ B) (hH : ∀ r ∈ Ioo x₀ x₁, H.speed r = 1)
    (hev : ∀ r ∈ Ioo x₀ x₁, ∀ t : ℝ, ∀ᶠ p : ℝ × M in 𝓝 (t, φ (spacePoint (r, 0))),
      (∀ k, e k p.2 = N.frame k p.2) ∧ ∃ k : ℝ, 0 < k ∧ N.field p.2 = k • v p.1 p.2) :
    ∃ E : ℂ → ℂ →L[ℝ] ℍ[ℝ], IsSurfaceChart he v 2 {z | z.re ∈ Ioo (μ * x₀) (μ * x₁)}
      (fun z => (z.im, φ (spacePoint (z.re / μ, 0)))) E (fun _ => .mul ℝ ℂ I)
      (fun _ => σ • .id ℝ ℂ) fun z => -(H.rate (z.re / μ) / μ) •
        (ContinuousLinearMap.mul ℝ ℂ I).comp (conjCLE : ℂ →L[ℝ] ℂ) := by
  have hσ' : σ * σ = 1 := by rw [← abs_mul_abs_self, hσ, one_mul]
  have hx {z : ℂ} (hz : z.re ∈ Ioo (μ * x₀) (μ * x₁)) : z.re / μ ∈ Ioo x₀ x₁ :=
    ⟨(lt_div_iff₀' hμ).2 hz.1, (div_lt_iff₀' hμ).2 hz.2⟩
  have hU {z : ℂ} (hz : z.re ∈ Ioo (μ * x₀) (μ * x₁)) :
      rayPoint σ μ (z, 0) = (((z.re / μ : ℝ) : ℂ), 0) ∧
      rayPoint σ μ (z, 0) ∈ {p : ℂ × ℝ | p.1.re ∈ Ioo 0 H.tubeLength ∧
        |p.1.im| < H.tubeWidth ∧ |p.2| < H.tubeWidth} ∧
      spacePoint (rayPoint σ μ (z, 0)) ∈ ball 0 B := by
    have h1 : rayPoint σ μ (z, 0) = (((z.re / μ : ℝ) : ℂ), 0) := by
      rw [rayPoint_apply]
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    have h2 : 0 < z.re / μ := hx₀.trans_lt (hx hz).1
    rw [h1]
    refine ⟨rfl, ⟨⟨h2, (hx hz).2.trans_le hx₁⟩, ?_, ?_⟩, ?_⟩
    · simpa using H.tubeWidth_pos
    · simpa using H.tubeWidth_pos
    · have h3 := norm_spacePoint_sq (((z.re / μ : ℝ) : ℂ), 0)
      rw [norm_real, Real.norm_eq_abs, sq_abs, zero_pow two_ne_zero, add_zero] at h3
      exact mem_ball_zero_iff.2 (((sq_eq_sq₀ (norm_nonneg _) h2.le).1 h3).trans_lt
        ((hx hz).2.trans_le hx₁B))
  obtain ⟨G, hG⟩ : ∃ G, (fun z : ℂ => (z.im, φ (spacePoint (z.re / μ, 0)))) = G := ⟨_, rfl⟩
  have hF (z : ℂ) : rayMap φ σ μ (z, 0) = G z := by
    rw [← hG]
    refine Prod.ext rfl (congrArg φ (congrArg spacePoint ?_))
    rw [rayPoint_apply]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
  have hR {z : ℂ} (hz : z.re ∈ Ioo (μ * x₀) (μ * x₁)) :
      rayMap φ σ μ (z, 0) = (z.im, φ (spacePoint ((z.re / μ : ℝ), 0))) :=
    Prod.ext rfl (congrArg (fun p => φ (spacePoint p)) (hU hz).1)
  have hm (x : ℂ × ℂ) (hx : rayPoint σ μ x ∈ rayDomain H.tubeLength H.tubeWidth)
      (hxB : spacePoint (rayPoint σ μ x) ∈ ball 0 B) := mfderiv_rayMap h hσ' hμ hx hxB
  have he' {p : ℝ × M} (hp : ∀ k, e k p.2 = N.frame k p.2) (q : ℍ[ℝ]) :
      tangentVector N.frame p q = tangentVector e p q := by
    simp only [tangentVector, hp]
    rfl
  rw [hG]
  refine ⟨fun _ => (rayTangent σ hσ' : ℂ × ℂ →L[ℝ] ℍ[ℝ]).comp (.inr ℝ ℂ ℂ),
    isOpen_Ioo.preimage (by fun_prop), ?_, fun z hz => ?_, fun z hz a b s ha => ?_⟩
  · intro z hz z' hz' h1
    simp only [← hF] at h1
    have h2 := φ.injOn (h.source_eq ▸ (hU hz).2.2) (h.source_eq ▸ (hU hz').2.2)
      (congrArg Prod.snd h1)
    have h3 : z.re / μ = z'.re / μ := by
      simpa [spacePoint, rayPoint_apply] using
        congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h2
    exact Complex.ext ((div_left_inj' hμ.ne').1 h3) (congrArg Prod.fst h1)
  · have h1 : ∀ᶠ x : ℂ × ℂ in 𝓝 (z, 0), x.1.re ∈ Ioo (μ * x₀) (μ * x₁) ∧
        rayPoint σ μ x ∈ rayDomain H.tubeLength H.tubeWidth ∧
        spacePoint (rayPoint σ μ x) ∈ ball 0 B ∧
        (∀ k, e k (rayMap φ σ μ x).2 = N.frame k (rayMap φ σ μ x).2) ∧
        v (rayMap φ σ μ x).1 (rayMap φ σ μ x).2 = rayDirection σ μ H.rate x := by
      have h3 := (hm _ (.inr (hU hz).2.1) (hU hz).2.2).1.continuousAt
      have h4 := h3.eventually (hR hz ▸ hev _ (hx hz) z.im)
      have h5 : Continuous (rayPoint σ μ) := ContinuousLinearMap.continuous _
      have h6 : IsOpen {p : ℂ × ℝ | p.1.re ∈ Ioo 0 H.tubeLength ∧
          |p.1.im| < H.tubeWidth ∧ |p.2| < H.tubeWidth} :=
        (isOpen_Ioo.preimage (f := fun p : ℂ × ℝ => p.1.re) (by fun_prop)).inter
          ((isOpen_lt (f := fun p : ℂ × ℝ => |p.1.im|) (by fun_prop) continuous_const).inter
            (isOpen_lt (f := fun p : ℂ × ℝ => |p.2|) (by fun_prop) continuous_const))
      filter_upwards [h4,
        (isOpen_Ioo.preimage (by fun_prop : Continuous fun x : ℂ × ℂ => x.1.re)).mem_nhds hz,
        (h6.preimage h5).mem_nhds (hU hz).2.1, (isOpen_ball.preimage
          (isBoundedLinearMap_spacePoint.continuous.comp h5)).mem_nhds (hU hz).2.2]
        with x ⟨e1, k, hk, e2⟩ e3 e4 e5
      refine ⟨e3, .inr e4, e5, e1, ?_⟩
      have e6 : H.speed =ᶠ[𝓝 (x.1.re / μ)] 1 :=
        (isOpen_Ioo.eventually_mem (hx e3)).mono fun t ht => hH t ht
      exact eq_of_smul_eq_smul (hv _ _) (rayDirection_dotProduct_self hσ' x) hk (by positivity)
        (e2.symm.trans (field_rayMap h (.inr e4) e5 hσ' e6))
    obtain ⟨W, hW, hWo, hzW⟩ := _root_.mem_nhds_iff.1 h1
    refine ⟨W, _, rayStructure hσ' μ H.rate,
      ⟨hWo, fun x hx => (hm x (hW hx).2.1 (hW hx).2.2.1).1.contMDiffWithinAt,
        (contDiff_rayStructure hσ' H.isRayProfile.contDiff_rate).contDiffOn, fun x hx a => ?_⟩,
          hzW, fun x hx => ⟨(hW hx).1, hF x, fun b => ?_, ?_, ?_, ?_⟩⟩
    · obtain ⟨-, h2, h3, h4, h5⟩ := hW hx
      refine (congrArg _ (((hm x h2 h3).2 a).trans (he' h4 _))).trans
        ((leftMul_tangentVector _).trans ((congrArg _ ?_).trans
          (((hm x h2 h3).2 _).trans (he' h4 _)).symm))
      rw [h5]
      exact ((rayTangent _ hσ').apply_symm_apply _).symm
    · rw [← hF]
      exact ((hm (x, 0) (hW hx).2.1 (hW hx).2.2.1).2 (0, b)).trans (he' (hW hx).2.2.2.1 _)
    all_goals
      refine ContinuousLinearMap.ext fun b => ?_
      have h2 := coefficients_rayStructure hσ' (μ := μ) H.isRayProfile.contDiff_rate x b
      simp [h2]
  · have h1 := hm (z, 0) (.inr (hU hz).2.1) (hU hz).2.2
    have h2 := ((h1.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp z
      ((ContinuousLinearMap.inl ℝ ℂ ℂ).hasMFDerivAt (x := z))).congr_of_eventuallyEq
        (.of_forall fun z => (hF z).symm)
    have h3 : s = rayTangent σ hσ' (a, 0) := by
      refine injective_tangentVector he (ha.symm.trans
        ((congrArg (fun L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3) => L a) h2.mfderiv).trans
          ((h1.2 (a, 0)).trans ?_)))
      rw [← hF]
      refine he' ?_ _
      rw [hR hz]
      exact (hev _ (hx hz) z.im).self_of_nhds.1
    have h4 : s + rayTangent σ hσ' (0, b) = rayTangent σ hσ' (a, b) := by
      rw [h3, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    have h5 : ‖rayTangent σ hσ' (a, b)‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', ← normSq_eq_norm_sq,
        ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
      simp only [rayTangent_apply]
      linear_combination b.im ^ 2 * hσ'
    change ‖(a, b)‖ ≤ 2 * ‖s + rayTangent σ hσ' (0, b)‖ ∧
      ‖s + rayTangent σ hσ' (0, b)‖ ≤ 2 * ‖(a, b)‖
    have h6 := norm_nonneg (rayTangent σ hσ' (a, b))
    have h7 := norm_fst_le (a, b)
    have h8 := norm_snd_le (a, b)
    rw [h4]
    refine ⟨(Prod.norm_def (a, b)).trans_le (max_le ?_ ?_), ?_⟩ <;>
      nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a, b)]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The points of the axis of a handle at a larger distance are not in the balls about the zeros. -/
theorem AlignedField.axis_notMem {A : Set M} {μ B : ℝ} (N : AlignedField F A H P ν ε δ μ B)
    (j : Fin g ⊕ Fin g) {r r' : ℝ} (hr : r' < r) (hrB : r < B) (i : Fin g ⊕ Fin g) :
    N.handle j (spacePoint (r, 0)) ∉ N.handle i '' closedBall 0 r' := by
  rintro ⟨p, hp, hpj⟩
  have h1 : 0 ≤ r' := dist_nonneg.trans hp
  have h2 : spacePoint ((r : ℂ), 0) ∈ (N.handle j).source :=
    N.axis_mem_source j (by rwa [abs_of_pos (h1.trans_lt hr)])
  have h3 : p ∈ (N.handle i).source := by
    rw [(N.isScaled i).source_eq]
    exact closedBall_subset_ball (hr.trans hrB) hp
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source h3))
      (.inl (hpj ▸ (N.handle j).map_source h2))
  rw [(N.handle i).injOn h3 h2 hpj, mem_closedBall_zero_iff] at hp
  have h4 := norm_spacePoint_sq ((r : ℂ), 0)
  simp at h4
  nlinarith [norm_nonneg (spacePoint ((r : ℂ), 0))]

variable [RiemannSurface S] [Nonempty S] [T2Space M]

/-- **Coordinates along the ray of a handle**, for the surface of a holomorphic disc. -/
theorem IsDiscPlan.exists_isSurfaceChart_ray (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X)
    {t : ℝ} (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (j : Fin g ⊕ Fin g) :
    ∃ E : ℂ → ℂ →L[ℝ] ℍ[ℝ], IsSurfaceChart D.field.isFrame D.v 2
      {z | z.re / D.μ ∈ Ioo a₀ (b₁ + l)}
      (fun z => (z.im, D.field.handle j (spacePoint (z.re / D.μ, 0)))) E
      (fun _ => .mul ℝ ℂ I) (fun _ => zeroSign j • .id ℝ ℂ)
      (fun z => -(D.handle.rate (z.re / D.μ) / D.μ) •
        (ContinuousLinearMap.mul ℝ ℂ I).comp (conjCLE : ℂ →L[ℝ] ℂ)) := by
  have hB : b₁ + l < D.handle.radius 0 ∧ D.handle.radius 0 < D.size := by
    rw [D.isRaised.radius_eq]
    have h1 := H.strictMono_radius (a := 0) (b := d + 1) (by linarith [h.two_lt])
    constructor <;> linarith [h.add_le_tubeLength, H.tubeLength_le_core, H.le_radius 0 le_rfl,
      D.radius_le]
  have h1 : {z : ℂ | z.re / D.μ ∈ Ioo a₀ (b₁ + l)} =
      {z : ℂ | z.re ∈ Ioo (D.μ * a₀) (D.μ * (b₁ + l))} :=
    Set.ext fun z => and_congr (lt_div_iff₀' D.pos) (div_lt_iff₀' D.pos)
  rw [h1]
  refine (D.field.isScaled j).exists_isSurfaceChart_ray ?_ D.pos
    D.isDiscSection.isCurveSetting.dotProduct_self (by linarith [h.one_le]) ?_
    (hB.1.trans hB.2).le (fun r hr => ?_) fun r hr t => ?_
  · obtain h2 | h2 := zeroSign_eq j <;> simp [h2]
  · rw [D.isRaised.tubeLength_eq]
    linarith [h.add_le_tubeLength]
  · rw [D.isRaised.speed_eq]
    exact h.speed_eq r hr.1.le
  · have h2 : 0 ≤ r := by linarith [hr.1, h.one_le]
    have h3 := D.isDiscSection.eventually_field_eq (t, D.field.handle j (spacePoint (r, 0)))
      (.inr ⟨j, r, ⟨h2, (hr.2.trans hB.1).le⟩, rfl⟩)
      (D.field.axis_notMem j hr.1 (hr.2.trans (hB.1.trans hB.2)))
    have h4 := D.isDiscSection.isGuided.eventually_field_eq_axis D.pos hB.2 j (r := r)
      ⟨h2, (hr.2.trans hB.1).le⟩
    filter_upwards [h3, continuousAt_snd.eventually h4] with p ⟨k, hk, e1⟩ e2
    exact ⟨fun _ => rfl, k, hk, (e2 _).symm.trans e1⟩

end SeibergWitten.HeegaardPlug
