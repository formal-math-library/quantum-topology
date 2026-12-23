import Canon.Lemmas.Manifold.FlatCylinderMaps
import Canon.Lemmas.Manifold.FlatTorusRoughMetric

/-!
# A continuous Riemannian metric on the cylinder over the circle that is not smooth

On the cylinder `ℝ / ℤ × [0, 1]` there is a Riemannian metric of class `C⁰` which is the flat
product metric near the two ends, so that the ends have product collars, and for which the
square of the length of the smooth horizontal unit vector field is not a smooth function.

The metric is `ρ dq² + dt²`, where `ρ (q, t) = 1 + χ t * ‖q‖` for the tent function
`χ t = max 0 (1 - 4 |t - 1/2|)`: the factor `ρ` is one at the heights `t ≤ 1/4` and `3/4 ≤ t`,
and at the height `1/2` it is the conformal factor `Manifold.FlatTorus.roughFactor` of the
rough metric of the circle, which has a corner.
-/

open Set Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold.FlatTorus

open Bundle

/-- The factor of the rough metric of the cylinder over the circle at the point `(q, t)`:
`1 + χ t * ‖q‖`, where `χ t = max 0 (1 - 4 |t - 1/2|)` vanishes near the two ends and is one at
the middle height. -/
def roughCylinderFactor (x : FlatTorus 1 × Icc (0 : ℝ) 1) : ℝ :=
  1 + max 0 (1 - 4 * |(x.2 : ℝ) - 1 / 2|) * ‖(x.1 0 : AddCircle (1 : ℝ))‖

/-- The factor of the rough metric of the cylinder is at least one. -/
theorem one_le_roughCylinderFactor (x : FlatTorus 1 × Icc (0 : ℝ) 1) :
    1 ≤ roughCylinderFactor x :=
  le_add_of_nonneg_right (mul_nonneg (le_max_left _ _) (norm_nonneg _))

/-- The factor of the rough metric of the cylinder is continuous. -/
theorem continuous_roughCylinderFactor : Continuous roughCylinderFactor :=
  continuous_const.add ((continuous_const.max (continuous_const.sub (continuous_const.mul
    (continuous_abs.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_const))))).mul
      (continuous_norm.comp ((continuous_apply (0 : Fin 1)).comp continuous_fst)))

/-- The factor of the rough metric of the cylinder is one at the heights `t ≤ 1/4` and
`3/4 ≤ t`. -/
theorem roughCylinderFactor_eq_one {x : FlatTorus 1 × Icc (0 : ℝ) 1}
    (hx : 1 / 4 ≤ |(x.2 : ℝ) - 1 / 2|) : roughCylinderFactor x = 1 := by
  rw [roughCylinderFactor, max_eq_left (by linarith), zero_mul, add_zero]

/-- At the middle height the factor of the rough metric of the cylinder is the conformal factor
of the rough metric of the circle. -/
theorem roughCylinderFactor_half (q : FlatTorus 1) :
    roughCylinderFactor (q, ⟨1 / 2, by norm_num, by norm_num⟩) = roughFactor q := by
  simp [roughCylinderFactor, roughFactor]

/-- The bilinear form `ρ ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` on `ℝ × ℝ`. -/
def roughCylinderForm (ρ : ℝ) :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  ρ • (innerForm 1).bilinearComp (ContinuousLinearMap.fst ℝ _ _)
      (ContinuousLinearMap.fst ℝ _ _) +
    (innerForm 1).bilinearComp (ContinuousLinearMap.snd ℝ _ _) (ContinuousLinearMap.snd ℝ _ _)

/-- The value of the form `ρ ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫`. -/
theorem roughCylinderForm_apply (ρ : ℝ)
    (v w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    roughCylinderForm ρ v w = ρ * inner ℝ v.1 w.1 + inner ℝ v.2 w.2 := by
  simp [roughCylinderForm, innerForm_apply]

/-- The form `ρ ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` depends continuously on `ρ`. -/
theorem continuous_roughCylinderForm : Continuous roughCylinderForm := by
  refine continuous_clm_apply.2 fun v => continuous_clm_apply.2 fun w => ?_
  simp only [roughCylinderForm_apply]
  fun_prop

/-- The form `ρ ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` is symmetric. -/
theorem roughCylinderForm_symm (ρ : ℝ)
    (v w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    roughCylinderForm ρ v w = roughCylinderForm ρ w v := by
  rw [roughCylinderForm_apply, roughCylinderForm_apply, real_inner_comm, real_inner_comm w.2]

/-- The form `ρ ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` is positive definite when `0 < ρ`. -/
theorem roughCylinderForm_pos {ρ : ℝ} (hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) (hv : v ≠ 0) :
    0 < roughCylinderForm ρ v v := by
  rw [roughCylinderForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have h : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    exact hv (Prod.ext hcon.1 hcon.2)
  rcases h with h | h
  · have := norm_pos_iff.2 h
    positivity
  · have := norm_pos_iff.2 h
    positivity

/-- The form `ρ ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` is preserved by a map that is the identity on the first
factor and preserves the inner product of the second. -/
theorem roughCylinderForm_prodMap (ρ : ℝ)
    {A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)}
    (hA : ∀ u u', inner ℝ (A u) (A u') = inner ℝ u u')
    (v w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    roughCylinderForm ρ ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prodMap A v)
      ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prodMap A w) =
      roughCylinderForm ρ v w := by
  simp [roughCylinderForm_apply, hA]

set_option backward.isDefEq.respectTransparency false in
/-- A Riemannian metric of class `C⁰` on the cylinder over the circle: the form
`ρ ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫`, where the factor `ρ` is one near the two ends of the cylinder and has
a corner in the middle. -/
def roughCylinderMetric : ContMDiffRiemannianMetric ((𝓡 1).prod (𝓡∂ 1)) 0
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))
    (fun x : FlatTorus 1 × Icc (0 : ℝ) 1 => TangentSpace ((𝓡 1).prod (𝓡∂ 1)) x) where
  inner x := roughCylinderForm (roughCylinderFactor x)
  symm x v w := roughCylinderForm_symm (roughCylinderFactor x) v w
  pos x v hv := roughCylinderForm_pos (lt_of_lt_of_le one_pos (one_le_roughCylinderFactor x)) v hv
  isVonNBounded x := isVonNBounded_setOf_posDef_lt_one (roughCylinderForm (roughCylinderFactor x))
    (roughCylinderForm_pos (lt_of_lt_of_le one_pos (one_le_roughCylinderFactor x)))
  contMDiff := by
    intro x
    rw [contMDiffAt_section]
    have hc : ContMDiffAt ((𝓡 1).prod (𝓡∂ 1))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ]
          (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ) 0
        (fun y : FlatTorus 1 × Icc (0 : ℝ) 1 => roughCylinderForm (roughCylinderFactor y)) x :=
      (contMDiff_zero_iff.2
        (continuous_roughCylinderForm.comp continuous_roughCylinderFactor)).contMDiffAt
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1))
      x).open_source.mem_nhds (mem_chart_source _ x)] with y hy
    refine ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => ?_
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    have hb : y ∈ (trivializationAt
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
        (fun x : FlatTorus 1 × Icc (0 : ℝ) 1 => TangentSpace ((𝓡 1).prod (𝓡∂ 1)) x →L[ℝ] ℝ)
        x).baseSet := by
      simp only [hom_trivializationAt_baseSet, TangentBundle.trivializationAt_baseSet]
      exact ⟨hy, mem_univ y⟩
    rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hb]
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply]
    rw [TangentBundle.symmL_trivializationAt_eq_core hy]
    have hy' : y.1 ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) x.1).source ∧
        y.2 ∈ (chartAt (EuclideanHalfSpace 1) x.2).source := hy
    have hA : (tangentBundleCore ((𝓡 1).prod (𝓡∂ 1)) (FlatTorus 1 × Icc (0 : ℝ) 1)).coordChange
        (achart (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) x)
        (achart (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) y) y =
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).prodMap
          (tangentCoordChange (𝓡∂ 1) x.2 y.2 y.2) := by
      have h := tangentCoordChange_prod (I := 𝓡 1) (J := 𝓡∂ 1) (p := x) (q := y) (z := y)
        ⟨by rw [extChartAt_source]; exact hy'.1, mem_extChartAt_source y.1⟩
        ⟨by rw [extChartAt_source]; exact hy'.2, mem_extChartAt_source y.2⟩
      rw [tangentCoordChange_eq_id (by rw [extChartAt_source]; exact hy'.1)
        (mem_extChartAt_source y.1)] at h
      exact h
    rw [hA]
    have ht : ∀ r : ℝ, (Trivialization.continuousLinearMapAt ℝ
        (trivializationAt ℝ (fun _ : FlatTorus 1 × Icc (0 : ℝ) 1 => ℝ) x) y) r = r :=
      fun r => by simp
    rw [ht]
    exact roughCylinderForm_prodMap (roughCylinderFactor y) (inner_tangentCoordChange_Icc hy'.2)
      v w

/-- The rough metric of the cylinder is `ρ ⟪v₁, w₁⟫ + ⟪v₂, w₂⟫` on every tangent space. -/
theorem roughCylinderMetric_inner (x : FlatTorus 1 × Icc (0 : ℝ) 1)
    (v w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    roughCylinderMetric.inner x v w =
      roughCylinderFactor x * inner ℝ v.1 w.1 + inner ℝ v.2 w.2 :=
  roughCylinderForm_apply (roughCylinderFactor x) v w

/-- At the heights `t ≤ 1/4` and `3/4 ≤ t` the rough metric of the cylinder is the flat metric
of the cylinder of length one. -/
theorem roughCylinderMetric_inner_eq_cylinderMetric {x : FlatTorus 1 × Icc (0 : ℝ) 1}
    (hx : 1 / 4 ≤ |(x.2 : ℝ) - 1 / 2|)
    (v w : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    roughCylinderMetric.inner x v w = (cylinderMetric 1 1 one_pos).inner x v w := by
  rw [roughCylinderMetric_inner, cylinderMetric_inner, roughCylinderFactor_eq_one hx, one_mul,
    one_pow, one_mul]

/-- The rough metric of the cylinder over the circle has product collars at its two ends. -/
theorem exists_collar_roughCylinderMetric :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ c₀ c₁ : FlatTorus 1 × EuclideanHalfSpace 1 → FlatTorus 1 × Icc (0 : ℝ) 1,
        (∀ y, c₀ (y, 0) = (y, ⊥)) ∧ (∀ y, c₁ (y, 0) = (y, ⊤)) ∧
        IsOpenEmbedding (Sum.elim
          (Set.domRestrict {p : FlatTorus 1 × EuclideanHalfSpace 1 | p.2.1 0 < ε} c₀)
          (Set.domRestrict {p : FlatTorus 1 × EuclideanHalfSpace 1 | p.2.1 0 < ε} c₁)) ∧
        (∀ p : FlatTorus 1 × EuclideanHalfSpace 1, p.2.1 0 < ε →
          ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ c₀ p ∧
            ∀ v w : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p,
              roughCylinderMetric.inner (c₀ p)
                (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₀ p v)
                (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₀ p w) =
                  (metric 1).inner p.1 v.1 w.1 + inner ℝ v.2 w.2) ∧
        ∀ p : FlatTorus 1 × EuclideanHalfSpace 1, p.2.1 0 < ε →
          ContMDiffAt ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ c₁ p ∧
            ∀ v w : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) p,
              roughCylinderMetric.inner (c₁ p)
                (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₁ p v)
                (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) c₁ p w) =
                  (metric 1).inner p.1 v.1 w.1 + inner ℝ v.2 w.2 := by
  have hc₀ : ((1 : ℝ) / 1) ^ 2 * 1 ^ 2 = 1 := by norm_num
  have hc₁ : (-((1 : ℝ) / 1)) ^ 2 * 1 ^ 2 = 1 := by norm_num
  refine ⟨1 / 4, by norm_num, Cylinder.collar 0 (1 / 1), Cylinder.collar 1 (-(1 / 1)),
    Cylinder.collar_zero_bot _, Cylinder.collar_one_top _,
    Cylinder.isOpenEmbedding_sumElim_collar (by norm_num) (by norm_num), fun p hp => ?_,
    fun p hp => ?_⟩
  · have hp' := Cylinder.eventually_collar_zero_mem one_pos
      (hp.trans (by norm_num : (1 : ℝ) / 4 < 1))
    refine ⟨Cylinder.contMDiffAt_collar hp', fun v w => ?_⟩
    have hmem : (0 : ℝ) + 1 / 1 * p.2.1 0 ∈ Icc (0 : ℝ) 1 := hp'.self_of_nhds
    have hval : ((Cylinder.collar 0 (1 / 1) p).2 : ℝ) = 0 + 1 / 1 * p.2.1 0 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hmem)
    have h0 : 0 ≤ p.2.1 0 := p.2.2
    have hx : 1 / 4 ≤ |((Cylinder.collar 0 (1 / 1) p).2 : ℝ) - 1 / 2| := by
      rw [hval, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    exact (roughCylinderMetric_inner_eq_cylinderMetric hx _ _).trans
      (cylinderMetric_collar 1 one_pos hc₀ hp' v w)
  · have hp' := Cylinder.eventually_collar_one_mem one_pos
      (hp.trans (by norm_num : (1 : ℝ) / 4 < 1))
    refine ⟨Cylinder.contMDiffAt_collar hp', fun v w => ?_⟩
    have hmem : (1 : ℝ) + -(1 / 1) * p.2.1 0 ∈ Icc (0 : ℝ) 1 := hp'.self_of_nhds
    have hval : ((Cylinder.collar 1 (-(1 / 1)) p).2 : ℝ) = 1 + -(1 / 1) * p.2.1 0 :=
      congrArg Subtype.val (projIcc_of_mem zero_le_one hmem)
    have h0 : 0 ≤ p.2.1 0 := p.2.2
    have hx : 1 / 4 ≤ |((Cylinder.collar 1 (-(1 / 1)) p).2 : ℝ) - 1 / 2| := by
      rw [hval, abs_of_nonneg (by linarith)]
      linarith
    exact (roughCylinderMetric_inner_eq_cylinderMetric hx _ _).trans
      (cylinderMetric_collar 1 one_pos hc₁ hp' v w)

/-- The horizontal unit vector field of the cylinder over the circle: the coordinate vector field
of the circle at every height. -/
def horizontalField (x : FlatTorus 1 × Icc (0 : ℝ) 1) : TangentSpace ((𝓡 1).prod (𝓡∂ 1)) x :=
  ((torusFrame 0 x.1 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1)))

/-- The horizontal unit vector field of the cylinder over the circle is smooth. -/
theorem contMDiff_horizontalField :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1))
      (((𝓡 1).prod (𝓡∂ 1)).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) ∞
      (fun x : FlatTorus 1 × Icc (0 : ℝ) 1 => (Bundle.TotalSpace.mk'
        (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) x (horizontalField x) :
          TangentBundle ((𝓡 1).prod (𝓡∂ 1)) (FlatTorus 1 × Icc (0 : ℝ) 1))) := by
  have h1 : ContMDiff ((𝓡 1).prod (𝓡∂ 1))
      (((𝓡 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))).prod
        ((𝓡∂ 1).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)))) ∞
      (fun x : FlatTorus 1 × Icc (0 : ℝ) 1 =>
        ((Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 1)) x.1 (torusFrame 0 x.1) :
            TangentBundle (𝓡 1) (FlatTorus 1)),
          (Bundle.zeroSection (EuclideanSpace ℝ (Fin 1)) (TangentSpace (𝓡∂ 1)) x.2 :
            TangentBundle (𝓡∂ 1) (Icc (0 : ℝ) 1)))) :=
    ((contMDiff_torusFrame 0).comp contMDiff_fst).prodMk
      ((contMDiff_zeroSection ℝ (TangentSpace (𝓡∂ 1))).comp contMDiff_snd)
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡 1) (M := FlatTorus 1) (I' := 𝓡∂ 1)
    (M' := Icc (0 : ℝ) 1)).comp h1

/-- For the rough metric of the cylinder, the square of the length of the horizontal unit vector
field is the factor of the metric. -/
theorem roughCylinderMetric_inner_horizontalField (x : FlatTorus 1 × Icc (0 : ℝ) 1) :
    roughCylinderMetric.inner x (horizontalField x) (horizontalField x) =
      roughCylinderFactor x := by
  refine (roughCylinderMetric_inner x _ _).trans ?_
  simp [horizontalField, torusFrame_apply]

/-- For the rough metric of the cylinder over the circle, the square of the length of the
horizontal unit vector field is not a smooth function. -/
theorem not_contMDiff_roughCylinderMetric_inner :
    ¬ ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ) ∞ (fun x : FlatTorus 1 × Icc (0 : ℝ) 1 =>
      roughCylinderMetric.inner x (horizontalField x) (horizontalField x)) := by
  intro h
  have hι : ContMDiff (𝓡 1) ((𝓡 1).prod (𝓡∂ 1)) ∞ (fun q : FlatTorus 1 =>
      ((q, ⟨1 / 2, by norm_num, by norm_num⟩) : FlatTorus 1 × Icc (0 : ℝ) 1)) :=
    contMDiff_id.prodMk contMDiff_const
  refine not_contMDiff_roughFactor ?_
  have h2 := h.comp hι
  have he : ((fun x : FlatTorus 1 × Icc (0 : ℝ) 1 =>
      roughCylinderMetric.inner x (horizontalField x) (horizontalField x)) ∘
        fun q : FlatTorus 1 => ((q, ⟨1 / 2, by norm_num, by norm_num⟩) :
          FlatTorus 1 × Icc (0 : ℝ) 1)) = roughFactor :=
    funext fun q => (roughCylinderMetric_inner_horizontalField _).trans
      (roughCylinderFactor_half q)
  rw [he] at h2
  exact h2

end Manifold.FlatTorus
