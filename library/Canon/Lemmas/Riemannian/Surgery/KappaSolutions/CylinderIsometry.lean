/-
Local isometries of the round cylinder.
-/
import Canon.Lemmas.Riemannian.Elliptisation.Necks.Cylinder
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.ConeChart
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Local isometries of the round cylinder

A local isometry of the cylinder `2 |x|⁻² |dx|²` keeps the Ricci tensor, whose null line is the
radial one, so it multiplies `log |x|` by `1` or `-1` and adds a constant.  Divided by that
constant, and composed with the inversion in the second case, it keeps the norm and the Euclidean
product, so it is orthogonal.

* `Riemannian.Neck.exists_dilation_or_inversion`: near each point it is `c O x` or
  `(c / |x|²) O x` with `c > 0` and `O` orthogonal.
* `Riemannian.Neck.hasFDerivAt_unitInversion`: the derivative of `x ↦ x / |x|²`.
-/

open Set Filter
open scoped ContDiff Topology RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Neck

open Surgery (cylinder)
open Coord (Space)

/-- The inversion in the unit sphere. -/
def unitInversion (x : Space 3) : Space 3 := (‖x‖ ^ 2)⁻¹ • x

theorem unitInversion_eq : unitInversion = EuclideanGeometry.inversion (0 : Space 3) 1 := by
  funext x
  simp [unitInversion, EuclideanGeometry.inversion, dist_eq_norm]

theorem norm_unitInversion (x : Space 3) : ‖unitInversion x‖ = ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [unitInversion]
  rw [unitInversion, norm_smul, norm_inv, norm_pow, norm_norm]
  field_simp

theorem unitInversion_ne_zero {x : Space 3} (hx : x ≠ 0) : unitInversion x ≠ 0 :=
  smul_ne_zero (by positivity) hx

theorem unitInversion_unitInversion (x : Space 3) : unitInversion (unitInversion x) = x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [unitInversion]
  have h := norm_ne_zero_iff.2 hx
  rw [unitInversion, norm_unitInversion, unitInversion, smul_smul, inv_pow, inv_inv,
    mul_inv_cancel₀ (pow_ne_zero 2 h), one_smul]

theorem contDiffAt_unitInversion {x : Space 3} (hx : x ≠ 0) : ContDiffAt ℝ ∞ unitInversion x :=
  ((contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hx))).smul contDiffAt_id

/-- The derivative of the inversion is a reflection over the square of the norm. -/
theorem hasFDerivAt_unitInversion {x : Space 3} (hx : x ≠ 0) :
    HasFDerivAt unitInversion
      ((‖x‖ ^ 2)⁻¹ • ((ℝ ∙ x)ᗮ.reflection : Space 3 →L[ℝ] Space 3)) x := by
  have h := EuclideanGeometry.hasFDerivAt_inversion (c := (0 : Space 3)) (R := 1) hx
  rw [← unitInversion_eq, sub_zero, dist_zero_right, div_pow, one_pow, one_div] at h
  exact h

/-- The derivative of the inversion multiplies products by `|x|⁻⁴`. -/
theorem inner_fderiv_unitInversion {x : Space 3} (hx : x ≠ 0) (u v : Space 3) :
    ⟪fderiv ℝ unitInversion x u, fderiv ℝ unitInversion x v⟫ = ⟪u, v⟫ / ‖x‖ ^ 4 := by
  have key : ∀ w : Space 3, fderiv ℝ unitInversion x w = (‖x‖ ^ 2)⁻¹ • ((ℝ ∙ x)ᗮ.reflection w) :=
    fun w => congrArg (fun L : Space 3 →L[ℝ] Space 3 => L w) (hasFDerivAt_unitInversion hx).fderiv
  rw [key u, key v, real_inner_smul_left, real_inner_smul_right, LinearIsometryEquiv.inner_map_map]
  field_simp

/-- The derivative of the inversion reverses the radial vector. -/
theorem fderiv_unitInversion_self {x : Space 3} (hx : x ≠ 0) :
    fderiv ℝ unitInversion x x = -unitInversion x := by
  rw [(hasFDerivAt_unitInversion hx).fderiv]
  show (‖x‖ ^ 2)⁻¹ • (ℝ ∙ x)ᗮ.reflection x = _
  rw [Submodule.reflection_orthogonalComplement_singleton_eq_neg, smul_neg]
  rfl

/-- A map of punctured space is an isometry of the cylinder near `z`. -/
def IsCylinderIsometryAt (h : Space 3 → Space 3) (z : Space 3) : Prop :=
  ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ h y ∧ y ≠ 0 ∧ h y ≠ 0 ∧
    ∀ u v, ⟪fderiv ℝ h y u, fderiv ℝ h y v⟫ = ‖h y‖ ^ 2 / ‖y‖ ^ 2 * ⟪u, v⟫

variable {h : Space 3 → Space 3} {z : Space 3}

/-- A local isometry of the cylinder keeps the null line of the Ricci tensor: it takes the radial
vector to the radial vector or its negative. -/
theorem IsCylinderIsometryAt.fderiv_self (hh : IsCylinderIsometryAt h z) :
    fderiv ℝ h z z = h z ∨ fderiv ℝ h z z = -h z := by
  obtain ⟨hd, hz, hhz, hz'⟩ := hh.self_of_nhds
  have hp : PullsBackNear cylinder cylinder h z := by
    filter_upwards [hh] with y hy u v
    rw [Surgery.cylinder_apply, Surgery.cylinder_apply, hy.2.2.2]
    field_simp [norm_ne_zero_iff.2 hy.2.1, norm_ne_zero_iff.2 hy.2.2.1]
  have h0 := ricci_pullback isMetricOn_cylinder isMetricOn_cylinder (mem_compl_singleton_iff.2 hz)
    (mem_compl_singleton_iff.2 hhz) (hd.of_le (WithTop.coe_le_coe.2 le_top)) hp z z
  rw [ricci_cylinder hhz, ricci_cylinder hz, real_inner_self_eq_norm_sq z] at h0
  set a := fderiv ℝ h z z
  have hn : 0 < ‖h z‖ ^ 2 := by positivity
  have hzn : 0 < ‖z‖ ^ 2 := by positivity
  have haa : ⟪a, a⟫ = ‖h z‖ ^ 2 := by
    rw [hz' z z, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hzn.ne']
  have hr : (‖z‖ ^ 2 - ‖z‖ ^ 2 * ‖z‖ ^ 2 / ‖z‖ ^ 2) / ‖z‖ ^ 2 = 0 := by
    rw [mul_div_assoc, div_self hzn.ne', mul_one, sub_self, zero_div]
  rw [hr, div_eq_zero_iff, or_iff_left hn.ne', sub_eq_zero, haa, eq_div_iff hn.ne'] at h0
  set t := ⟪h z, a⟫ / ‖h z‖ ^ 2
  have ht : t ^ 2 = 1 := by
    rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 2 hn.ne')]
    linarith [h0]
  have ha : a = t • h z := by
    refine sub_eq_zero.1 (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq (h z), haa, real_inner_comm (h z) a]
    have : ⟪h z, a⟫ = t * ‖h z‖ ^ 2 := (div_mul_cancel₀ _ hn.ne').symm
    rw [this]
    linear_combination (-(‖h z‖ ^ 2)) * ht
  rcases sq_eq_one_iff.1 ht with h1 | h1
  · exact .inl (by rw [ha, h1, one_smul])
  · exact .inr (by rw [ha, h1, neg_one_smul])

/-- A local isometry of the cylinder that keeps the radial vector is a dilation of an orthogonal
map. -/
theorem IsCylinderIsometryAt.exists_dilation (hh : IsCylinderIsometryAt h z)
    (hs : ∀ᶠ y in 𝓝 z, fderiv ℝ h y y = h y) :
    ∃ (c : ℝ) (O : Space 3 ≃ₗᵢ[ℝ] Space 3), 0 < c ∧ ∀ᶠ y in 𝓝 z, h y = c • O y := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hh.and hs)
  have hder : ∀ y ∈ Metric.ball z r,
      HasFDerivAt (fun y => ‖h y‖ ^ 2 * (‖y‖ ^ 2)⁻¹) (0 : Space 3 →L[ℝ] ℝ) y := fun y hy => by
    obtain ⟨⟨hd, hy0, -, hiso⟩, hsy⟩ := hball y hy
    have hne := pow_ne_zero 2 (norm_ne_zero_iff.2 hy0)
    have hinv : HasFDerivAt (fun w : Space 3 => (‖w‖ ^ 2)⁻¹) _ y :=
      (hasDerivAt_inv hne).comp_hasFDerivAt (f := fun w : Space 3 => ‖w‖ ^ 2) y
        (hasStrictFDerivAt_norm_sq y).hasFDerivAt
    refine ((hd.differentiableAt (by simp)).hasFDerivAt.norm_sq.mul hinv).congr_fderiv ?_
    ext v
    have := hiso y v
    rw [hsy] at this
    simp
    rw [this]
    field_simp
    ring
  set q := ‖h z‖ ^ 2 * (‖z‖ ^ 2)⁻¹
  have hconst : ∀ y ∈ Metric.ball z r, ‖h y‖ ^ 2 * (‖y‖ ^ 2)⁻¹ = q := fun y hy =>
    ((convex_ball z r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun w hw => (hder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hder w hw).hasFDerivWithinAt.fderivWithin
        (Metric.isOpen_ball.uniqueDiffWithinAt hw))
      hy (Metric.mem_ball_self hr))
  have hq : 0 < q := by
    obtain ⟨-, hz, hhz, -⟩ := hh.self_of_nhds
    positivity
  set c := √q
  have hc : 0 < c := Real.sqrt_pos.2 hq
  obtain ⟨O, hO⟩ := FlatCone.exists_linearIsometryEquiv (h := fun y => c⁻¹ • h y) (z := z) (by
    filter_upwards [Metric.ball_mem_nhds z hr] with y hy
    obtain ⟨⟨hd, hy0, -, hiso⟩, -⟩ := hball y hy
    have hne := pow_ne_zero 2 (norm_ne_zero_iff.2 hy0)
    have h2 : ‖h y‖ ^ 2 = c ^ 2 * ‖y‖ ^ 2 := by
      rw [Real.sq_sqrt hq.le, ← hconst y hy, inv_mul_cancel_right₀ hne]
    refine ⟨hd.const_smul c⁻¹, ?_, fun u v => ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc.le),
        ← sq_eq_sq₀ (by positivity) (norm_nonneg _), mul_pow, h2]
      field_simp
    · rw [fderiv_fun_const_smul (hd.differentiableAt (by simp))]
      simp only [smul_apply, real_inner_smul_left, real_inner_smul_right, hiso, h2]
      field_simp)
  refine ⟨c, O, hc, hO.mono fun y hy => ?_⟩
  rw [← hy, smul_inv_smul₀ hc.ne']

/-- **Local isometries of the cylinder.** Near each point they are dilations of orthogonal maps
or inversions composed with such. -/
theorem exists_dilation_or_inversion (hh : IsCylinderIsometryAt h z) :
    ∃ (c : ℝ) (O : Space 3 ≃ₗᵢ[ℝ] Space 3), 0 < c ∧
      ((∀ᶠ y in 𝓝 z, h y = c • O y) ∨ ∀ᶠ y in 𝓝 z, h y = (c / ‖y‖ ^ 2) • O y) := by
  have hsign : ∀ᶠ y in 𝓝 z, fderiv ℝ h y y = h y ∨ fderiv ℝ h y y = -h y :=
    (eventually_eventually_nhds.2 hh).mono fun y hy => IsCylinderIsometryAt.fderiv_self hy
  obtain ⟨hd, hz, hhz, -⟩ := hh.self_of_nhds
  have hcont : ContinuousAt (fun y => ⟪h y, fderiv ℝ h y y⟫) z :=
    hd.continuousAt.inner ((hd.fderiv_right (m := 0) (by simp)).continuousAt.clm_apply
      continuousAt_id)
  have hpos : ∀ w : Space 3, w ≠ 0 → 0 < ⟪w, w⟫ := fun w hw => real_inner_self_pos.2 hw
  rcases hsign.self_of_nhds with hz' | hz'
  · have : ∀ᶠ y in 𝓝 z, 0 < ⟪h y, fderiv ℝ h y y⟫ :=
      hcont.eventually (lt_mem_nhds (by dsimp only; rw [hz']; exact hpos _ hhz))
    obtain ⟨c, O, hc, hO⟩ := hh.exists_dilation (by
      filter_upwards [hsign, this, hh] with y hy hy' hy''
      refine hy.resolve_right fun he => ?_
      rw [he, inner_neg_right] at hy'
      linarith [hpos _ hy''.2.2.1])
    exact ⟨c, O, hc, .inl hO⟩
  · have : ∀ᶠ y in 𝓝 z, ⟪h y, fderiv ℝ h y y⟫ < 0 :=
      hcont.eventually (gt_mem_nhds (by
        dsimp only
        rw [hz', inner_neg_right]
        linarith [hpos _ hhz]))
    have hcomp : ∀ᶠ y in 𝓝 z, HasFDerivAt (unitInversion ∘ h)
        ((fderiv ℝ unitInversion (h y)).comp (fderiv ℝ h y)) y := hh.mono fun y hy =>
      (((hasFDerivAt_unitInversion hy.2.2.1).differentiableAt).hasFDerivAt).comp y
        (hy.1.differentiableAt (by simp)).hasFDerivAt
    have hh' : IsCylinderIsometryAt (unitInversion ∘ h) z := by
      filter_upwards [hh, hcomp] with y ⟨hyd, hy0, hhy, hiso⟩ hyc
      refine ⟨(contDiffAt_unitInversion hhy).comp y hyd, hy0, unitInversion_ne_zero hhy,
        fun u v => ?_⟩
      rw [hyc.fderiv]
      simp only [ContinuousLinearMap.comp_apply, inner_fderiv_unitInversion hhy, hiso,
        Function.comp_apply, norm_unitInversion, inv_pow]
      field_simp
    obtain ⟨c, O, hc, hO⟩ := hh'.exists_dilation (by
      filter_upwards [hsign, this, hh, hcomp] with y hy hy' ⟨_, _, hhy, _⟩ hyc
      have he : fderiv ℝ h y y = -h y := hy.resolve_left fun he => by
        rw [he] at hy'
        linarith [hpos _ hhy]
      rw [hyc.fderiv, ContinuousLinearMap.comp_apply, he, map_neg, fderiv_unitInversion_self hhy,
        neg_neg, Function.comp_apply])
    refine ⟨c⁻¹, O, inv_pos.2 hc, .inr (hO.mono fun y hy => ?_)⟩
    have h2 : h y = unitInversion (c • O y) :=
      (unitInversion_unitInversion (h y)).symm.trans (congrArg unitInversion hy)
    rw [h2, unitInversion, norm_smul, O.norm_map, Real.norm_of_nonneg hc.le, mul_pow, smul_smul]
    congr 1
    field_simp

end Riemannian.Neck
