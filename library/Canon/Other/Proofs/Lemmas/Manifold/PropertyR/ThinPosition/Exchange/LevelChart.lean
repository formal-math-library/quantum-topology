import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.ThinPosition.Width
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Charts of space in which the levels of the height are planes

Space without the origin and without a ray from it is the plane times the line, the last coordinate
being the logarithm of the distance from the origin; the height is a strictly increasing function
of this coordinate alone. A finite number of smooth curves in space leaves some ray free, so all
of them, a knot off the origin among them, lie in one such chart.

## Main definitions

* `Canon.ThinPosition.levelHeight`, `Canon.ThinPosition.levelChart`,
  `Canon.ThinPosition.chartMap`.

## Main results

* `Canon.ThinPosition.height_chartMap`, `Canon.ThinPosition.isOpenEmbedding_chartMap`
* `Canon.ThinPosition.exists_levelChart_of_curves`
-/

noncomputable section

open Set Topology MeasureTheory
open scoped ContDiff

namespace Canon.ThinPosition

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The height on the sphere about the origin of radius `exp y`. -/
def levelHeight (y : ℝ) : ℝ := 1 - 2 / (Real.exp (2 * y) + 1)

lemma contDiff_levelHeight : ContDiff ℝ ∞ levelHeight :=
  contDiff_const.sub (contDiff_const.div
    ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).add contDiff_const)
    fun y => by positivity)

lemma hasDerivAt_levelHeight (y : ℝ) :
    HasDerivAt levelHeight (4 * Real.exp (2 * y) / (Real.exp (2 * y) + 1) ^ 2) y := by
  have hne : Real.exp (2 * y) + 1 ≠ 0 := by positivity
  refine ((hasDerivAt_const y (1 : ℝ)).sub ((hasDerivAt_const y (2 : ℝ)).div
    ((((hasDerivAt_id y).const_mul (2 : ℝ)).exp).add_const 1) hne)).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

lemma deriv_levelHeight_pos (y : ℝ) : 0 < deriv levelHeight y := by
  rw [(hasDerivAt_levelHeight y).deriv]
  positivity

lemma strictMono_levelHeight : StrictMono levelHeight :=
  strictMono_of_deriv_pos deriv_levelHeight_pos

/-- A unit vector for each point of the plane, missing only the pole. -/
def unitPoint (z : ℂ) : E3 :=
  !₂[2 * z.re / (z.re ^ 2 + z.im ^ 2 + 1), 2 * z.im / (z.re ^ 2 + z.im ^ 2 + 1),
    (z.re ^ 2 + z.im ^ 2 - 1) / (z.re ^ 2 + z.im ^ 2 + 1)]

lemma norm_unitPoint (z : ℂ) : ‖unitPoint z‖ = 1 := by
  have hne : z.re ^ 2 + z.im ^ 2 + 1 ≠ 0 := by positivity
  have h : ‖unitPoint z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    simp [unitPoint]
    field_simp
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])

lemma contDiff_unitPoint : ContDiff ℝ ∞ unitPoint := by
  have hre : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [unitPoint] <;>
    refine ContDiff.div (by fun_prop) (by fun_prop) fun z => by positivity

lemma norm_exp_smul (y : ℝ) (u : E3) (hu : ‖u‖ = 1) : ‖Real.exp y • u‖ = Real.exp y := by
  rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (Real.exp_pos y).le]

/-- Space without the origin and the ray through `R e₃` as the plane times the line. -/
def levelChart (R : E3 ≃ₗᵢ[ℝ] E3) : OpenPartialHomeomorph (ℂ × ℝ) E3 where
  toFun p := Real.exp p.2 • R (unitPoint p.1)
  invFun x := ((R.symm x 0 / (‖x‖ - R.symm x 2) : ℝ) + (R.symm x 1 / (‖x‖ - R.symm x 2) : ℝ) *
    Complex.I, Real.log ‖x‖)
  source := univ
  target := {x | R.symm x 2 < ‖x‖}
  map_source' := fun p _ => by
    have he := Real.exp_pos p.2
    show R.symm (Real.exp p.2 • R (unitPoint p.1)) 2 < _
    rw [norm_exp_smul _ _ (by rw [R.norm_map, norm_unitPoint]), map_smul, R.symm_apply_apply]
    have hlt : unitPoint p.1 2 < 1 := by
      simp only [unitPoint, PiLp.toLp_apply, Matrix.cons_val]
      rw [div_lt_one (by positivity)]
      linarith
    simpa using (mul_lt_iff_lt_one_right he).2 hlt
  map_target' := fun _ _ => mem_univ _
  left_inv' := fun p _ => by
    have hq : p.1.re ^ 2 + p.1.im ^ 2 + 1 ≠ 0 := by positivity
    have he := (Real.exp_pos p.2).ne'
    have hn := norm_exp_smul p.2 (R (unitPoint p.1)) (by rw [R.norm_map, norm_unitPoint])
    refine Prod.ext ?_ ?_
    · simp only [hn, map_smul, R.symm_apply_apply, PiLp.smul_apply, smul_eq_mul]
      have hd : Real.exp p.2 - Real.exp p.2 * unitPoint p.1 2 =
          Real.exp p.2 * (2 / (p.1.re ^ 2 + p.1.im ^ 2 + 1)) := by
        simp [unitPoint]
        field_simp
        ring
      have h0 : Real.exp p.2 * unitPoint p.1 0 /
          (Real.exp p.2 - Real.exp p.2 * unitPoint p.1 2) = p.1.re := by
        rw [hd]
        simp [unitPoint]
        field_simp
      have h1 : Real.exp p.2 * unitPoint p.1 1 /
          (Real.exp p.2 - Real.exp p.2 * unitPoint p.1 2) = p.1.im := by
        rw [hd]
        simp [unitPoint]
        field_simp
      rw [h0, h1, Complex.re_add_im]
    · simp only [hn, Real.log_exp]
  right_inv' := fun x hx => by
    set u := R.symm x with hu
    have hxu : ‖x‖ = ‖u‖ := (R.symm.norm_map x).symm
    have hd : ‖x‖ - u 2 ≠ 0 := sub_ne_zero.2 (ne_of_gt hx)
    have hpos : 0 < ‖x‖ := by
      rcases (norm_nonneg x).eq_or_lt with h | h
      · have hx0 : x = 0 := norm_eq_zero.1 h.symm
        subst hx0
        simp at hx
      · exact h
    have hsq : ‖x‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      rw [hxu, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    refine R.symm.injective ?_
    simp only [map_smul, R.symm_apply_apply, Real.exp_log hpos, ← hu]
    have hq : (u 0 / (‖x‖ - u 2)) ^ 2 + (u 1 / (‖x‖ - u 2)) ^ 2 + 1 =
        2 * ‖x‖ / (‖x‖ - u 2) := by
      field_simp
      linear_combination -hsq
    ext i
    simp only [unitPoint, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, add_zero, zero_add, mul_one, hq]
    fin_cases i <;> simp <;> field_simp
    linear_combination -hsq
  open_source := isOpen_univ
  open_target := isOpen_lt ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
    R.symm.continuous) continuous_norm
  continuousOn_toFun := ((Real.continuous_exp.comp continuous_snd).smul
    (R.continuous.comp (contDiff_unitPoint.continuous.comp continuous_fst))).continuousOn
  continuousOn_invFun := by
    have hd : ∀ x ∈ {x : E3 | R.symm x 2 < ‖x‖}, ‖x‖ - R.symm x 2 ≠ 0 := fun x hx =>
      sub_ne_zero.2 (ne_of_gt hx)
    have hc : ∀ i : Fin 3, Continuous fun x : E3 => R.symm x i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp R.symm.continuous
    have hdc : ∀ i : Fin 3, ContinuousOn (fun x : E3 =>
        ((R.symm x i / (‖x‖ - R.symm x 2) : ℝ) : ℂ)) {x | R.symm x 2 < ‖x‖} := fun i =>
      Complex.continuous_ofReal.comp_continuousOn
        ((hc i).continuousOn.div (continuous_norm.sub (hc 2)).continuousOn hd)
    refine ((hdc 0).add ((hdc 1).mul continuousOn_const)).prodMk
      (continuous_norm.continuousOn.log fun x hx h => ?_)
    rw [norm_eq_zero] at h
    subst h
    simp at hx

lemma contDiff_levelChart (R : E3 ≃ₗᵢ[ℝ] E3) : ContDiff ℝ ∞ (levelChart R) :=
  (Real.contDiff_exp.comp contDiff_snd).smul
    (R.contDiff.comp (contDiff_unitPoint.comp contDiff_fst))

lemma norm_levelChart (R : E3 ≃ₗᵢ[ℝ] E3) (p : ℂ × ℝ) : ‖levelChart R p‖ = Real.exp p.2 :=
  norm_exp_smul p.2 _ (by rw [R.norm_map, norm_unitPoint])

lemma contDiffOn_levelChart_symm (R : E3 ≃ₗᵢ[ℝ] E3) :
    ContDiffOn ℝ ∞ (levelChart R).symm (levelChart R).target := by
  intro x hx
  have hx' : R.symm x 2 < ‖x‖ := hx
  have hne : x ≠ 0 := by rintro rfl; simp at hx'
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun x : E3 => R.symm x i) x := fun i =>
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp R.symm.contDiff).contDiffAt
  have hn : ContDiffAt ℝ ∞ (fun x : E3 => ‖x‖) x := contDiffAt_norm ℝ hne
  have hd : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun x : E3 =>
      ((R.symm x i / (‖x‖ - R.symm x 2) : ℝ) : ℂ)) x := fun i =>
    Complex.ofRealCLM.contDiff.contDiffAt.comp x
      ((hc i).div (hn.sub (hc 2)) (sub_ne_zero.2 (ne_of_gt hx')))
  exact (((hd 0).add ((hd 1).mul contDiffAt_const)).prodMk
    (hn.log (norm_ne_zero_iff.2 hne))).contDiffWithinAt

/-- The chart followed by the stereographic embedding in the three-sphere. -/
def chartMap (R : E3 ≃ₗᵢ[ℝ] E3) (p : ℂ × ℝ) : SphereThree := toSphereThree (levelChart R p)

lemma isOpenEmbedding_chartMap (R : E3 ≃ₗᵢ[ℝ] E3) : IsOpenEmbedding (chartMap R) :=
  isOpenEmbedding_toSphereThree.comp ((levelChart R).isOpenEmbedding rfl)

lemma height_toSphereThree (x : E3) : (toSphereThree x).1 3 = 1 - 2 / (‖x‖ ^ 2 + 1) := by
  have h : sqLength x = ‖x‖ ^ 2 := by
    simp [sqLength, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have := (sqLength_add_one_pos x).ne'
  rw [← h]
  simp [toSphereThree, SphereThree.mk']
  field_simp
  ring

/-- In the chart the height is a function of the last coordinate alone. -/
lemma height_chartMap (R : E3 ≃ₗᵢ[ℝ] E3) (p : ℂ × ℝ) :
    (chartMap R p).1 3 = levelHeight p.2 := by
  rw [chartMap, height_toSphereThree, norm_levelChart, levelHeight, ← Real.exp_nat_mul]
  norm_num

/-- Finitely many smooth curves, none through the origin, lie together in one chart. -/
theorem exists_levelChart_of_curves {ι : Type*} [Finite ι] (γ : ι → ℝ → E3)
    (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, ∀ i t, γ i t ≠ 0 → γ i t ∈ (levelChart R).target := by
  let μ : Measure E3 := volume
  have hnull : μ (⋃ i, (fun p : EuclideanSpace ℝ (Fin 2) => p 0 • γ i (p 1)) '' univ) = 0 :=
    measure_iUnion_null fun i => Skein.null_image_of_finrank_lt μ (by simp) _ fun p _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt).smul
        (((hγ i).differentiable (by simp) _).comp p
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt)
  obtain ⟨x, -, hx⟩ := Skein.exists_mem_notMem_of_null μ isOpen_univ univ_nonempty
    (measure_union_null hnull (measure_singleton (0 : E3)))
  rw [mem_union, not_or, mem_singleton_iff] at hx
  set v : E3 := ‖x‖⁻¹ • x with hv
  set e : E3 := EuclideanSpace.single (2 : Fin 3) 1 with he
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx.2
  have hvn : ‖e‖ = ‖v‖ := by
    rw [hv, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne', he,
      PiLp.norm_single, norm_one]
  refine ⟨Submodule.reflection (Submodule.span ℝ {e - v})ᗮ, fun i t hne => ?_⟩
  set R := Submodule.reflection (Submodule.span ℝ {e - v})ᗮ
  have hR : R e = v := Submodule.reflection_sub hvn
  show R.symm (γ i t) 2 < ‖γ i t‖
  set u := R.symm (γ i t) with hu
  have hun : ‖γ i t‖ = ‖u‖ := (R.symm.norm_map _).symm
  have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [Real.norm_eq_abs, sq_abs]
  by_contra! h
  rw [hun] at h
  have h2 : u 2 = ‖u‖ := le_antisymm (by
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), norm_nonneg u, sq_nonneg (u 2 - ‖u‖)]) h
  rw [h2] at hsq
  have h0 : u 0 = 0 := (sq_eq_zero_iff).1 (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  have h1 : u 1 = 0 := (sq_eq_zero_iff).1 (by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
  have hue : u = ‖u‖ • e := by
    ext j
    fin_cases j <;> simp [he, h0, h1, ← h2]
  have hg : γ i t = ‖u‖ • v := by
    rw [← R.apply_symm_apply (γ i t), ← hu, hue, map_smul, hR]
    rw [← hue]
  refine hx.1 (mem_iUnion.2 ⟨i, !₂[‖x‖ / ‖γ i t‖, t], mem_univ _, ?_⟩)
  have hgn : ‖u‖ ≠ 0 := by rw [← hun]; exact norm_ne_zero_iff.2 hne
  simp only [Matrix.cons_val]
  rw [hun, hg, hv, smul_smul, smul_smul]
  field_simp
  simp

end Canon.ThinPosition

end
