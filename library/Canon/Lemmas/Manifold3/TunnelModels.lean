/-
Standard maps of euclidean space into the three-sphere used for tunnel systems of the great circle.
-/
import Canon.Lemmas.EulerStructure.SphereTwist
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Models for tunnels at the great circle

The solid torus `x₂² + x₃² ≤ 1/2` is the closed tube around the great circle `x₂ = x₃ = 0`.

* `Knot.SphereTunnel.exteriorMap` carries `z² + (x² + y² - 5/9)² ≤ (4/9)²` onto the other solid
  torus `1/2 ≤ x₂² + x₃²`.
* `Knot.SphereTunnel.chartMap` is a chart of the 3-sphere in which the closed tube is `1 ≤ |z|`
  and the semicircle `(cos s, 0, sin s, 0)`, `0 < s < π`, is the axis.
* `Knot.SphereTunnel.semicircle` parametrizes the closed semicircle by `[0, 1]`.
-/

open scoped Manifold ContDiff Topology
open Set Metric

noncomputable section

namespace Knot.SphereTunnel

/-- The unit 3-sphere. -/
abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- `ℝ⁴` has dimension `3 + 1`. -/
theorem fact_finrank : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] fact_finrank

variable {V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4)}

/-- The radial projection to the sphere of a map without zeros. -/
def normalise (hV : ∀ q, V q ≠ 0) (q : EuclideanSpace ℝ (Fin 3)) : S3 :=
  ⟨‖V q‖⁻¹ • V q, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hV q))]⟩

/-- A coordinate of the radial projection. -/
theorem coe_normalise (hV : ∀ q, V q ≠ 0) (q : EuclideanSpace ℝ (Fin 3)) (i : Fin 4) :
    (normalise hV q : EuclideanSpace ℝ (Fin 4)) i = ‖V q‖⁻¹ * V q i := rfl

/-- The radial projection of a smooth map is smooth. -/
theorem contMDiff_normalise (hV : ∀ q, V q ≠ 0) (hs : ContDiff ℝ ∞ V) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (normalise hV) :=
  ((((hs.norm ℝ hV).inv fun q => norm_ne_zero_iff.2 (hV q)).smul hs).contMDiff).codRestrict_sphere
    fun q => (normalise hV q).2

/-- Where a map `G`, constant on rays, is a local left inverse of `V`, the radial projection of
`V` is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_normalise (hV : ∀ q, V q ≠ 0) (hs : ContDiff ℝ ∞ V)
    {G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 3)} {q : EuclideanSpace ℝ (Fin 3)}
    (hG : DifferentiableAt ℝ G (normalise hV q : EuclideanSpace ℝ (Fin 4)))
    (hGV : ∀ᶠ p in 𝓝 q, G (‖V p‖⁻¹ • V p) = p) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (normalise hV) q := by
  have hn := contMDiff_normalise hV hs
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (BoundarylessManifold.isInteriorPoint (I := 𝓡 3))
    (Filter.Eventually.of_forall fun p => hn p) ?_
  set F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    Subtype.val ∘ normalise hV with hF
  have hσ : MDifferentiableAt (𝓡 3) (𝓡 3) (normalise hV) q := hn.mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : S3 → EuclideanSpace ℝ (Fin 4)) (normalise hV q) :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have hFd : DifferentiableAt ℝ F q :=
    (((hs.norm ℝ hV).inv fun q => norm_ne_zero_iff.2 (hV q)).smul hs).differentiable (by simp) q
  have hinj : Function.Injective (fderiv ℝ F q) := by
    have h1 : fderiv ℝ (G ∘ F) q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [(show G ∘ F =ᶠ[𝓝 q] id from hGV).fderiv_eq, fderiv_id]
    rw [fderiv_comp q hG hFd] at h1
    exact Function.LeftInverse.injective (g := fderiv ℝ G (F q)) fun v => DFunLike.congr_fun h1 v
  have hcomp : mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) F q =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (normalise hV q)).comp
        (mfderiv (𝓡 3) (𝓡 3) (normalise hV) q) := mfderiv_comp q hval hσ
  have hinj' : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (normalise hV) q) := by
    intro v w hvw
    apply hinj
    rw [← mfderiv_eq_fderiv, hcomp]
    exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (normalise hV q)) hvw
  exact ⟨hinj', (LinearMap.injective_iff_surjective (f :=
    ((show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
      mfderiv (𝓡 3) (𝓡 3) (normalise hV) q) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _))).1 hinj'⟩

/-- The scalar by which the first two coordinates of the exterior are stretched. -/
def stretch (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (q 0 ^ 2 + q 1 ^ 2 + (1 - Real.smoothTransition (36 * (q 0 ^ 2 + q 1 ^ 2) - 1)))

/-- The stretch is positive. -/
theorem stretch_arg_pos (q : EuclideanSpace ℝ (Fin 3)) :
    0 < q 0 ^ 2 + q 1 ^ 2 + (1 - Real.smoothTransition (36 * (q 0 ^ 2 + q 1 ^ 2) - 1)) := by
  have h1 := Real.smoothTransition.le_one (36 * (q 0 ^ 2 + q 1 ^ 2) - 1)
  rcases (add_nonneg (sq_nonneg (q 0)) (sq_nonneg (q 1))).eq_or_lt with h | h
  · rw [← h, Real.smoothTransition.zero_of_nonpos (by norm_num)]; norm_num
  · linarith

/-- Away from the axis the stretch is the distance to the axis. -/
theorem stretch_eq {q : EuclideanSpace ℝ (Fin 3)} (h : 1 / 18 ≤ q 0 ^ 2 + q 1 ^ 2) :
    stretch q = Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by
  rw [stretch, Real.smoothTransition.one_of_one_le (by linarith), sub_self, add_zero]

/-- The map whose radial projection is `exteriorMap`. -/
def exteriorVec (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[9 / 4 * (q 0 ^ 2 + q 1 ^ 2 - 5 / 9) * stretch q, 9 / 4 * q 2 * stretch q, q 0, q 1]

/-- The map `exteriorVec` has no zero. -/
theorem exteriorVec_ne_zero (q : EuclideanSpace ℝ (Fin 3)) : exteriorVec q ≠ 0 := by
  intro h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) h
  simp [exteriorVec, (Real.sqrt_pos.2 (stretch_arg_pos q)).ne', stretch] at h0 h2 h3
  rw [h2, h3] at h0
  norm_num at h0

/-- The map `exteriorVec` is smooth. -/
theorem contDiff_exteriorVec : ContDiff ℝ ∞ exteriorVec := by
  have hu : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q 0 ^ 2 + q 1 ^ 2 := by fun_prop
  have hs : ContDiff ℝ ∞ stretch :=
    (hu.add (contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hu).sub contDiff_const)))).sqrt fun q => (stretch_arg_pos q).ne'
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (contDiff_const.mul (hu.sub contDiff_const)).mul hs
  · exact (contDiff_const.mul (by fun_prop)).mul hs
  · exact contDiff_piLp_apply 2
  · exact contDiff_piLp_apply 2

/-- A map of `ℝ³` into the 3-sphere carrying the standard solid torus
`z² + (x² + y² - 5/9)² ≤ (4/9)²` onto `1/2 ≤ x₂² + x₃²`. -/
def exteriorMap : EuclideanSpace ℝ (Fin 3) → S3 := normalise exteriorVec_ne_zero

/-- The inverse of `exteriorMap`, constant on rays. -/
def exteriorInv (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.sqrt (5 / 9 + 4 / 9 * (y 0 / Real.sqrt (y 2 ^ 2 + y 3 ^ 2))) * y 2 /
      Real.sqrt (y 2 ^ 2 + y 3 ^ 2),
    Real.sqrt (5 / 9 + 4 / 9 * (y 0 / Real.sqrt (y 2 ^ 2 + y 3 ^ 2))) * y 3 /
      Real.sqrt (y 2 ^ 2 + y 3 ^ 2),
    4 / 9 * (y 1 / Real.sqrt (y 2 ^ 2 + y 3 ^ 2))]

/-- The inverse is constant on rays. -/
theorem exteriorInv_smul {c : ℝ} (hc : 0 < c) (y : EuclideanSpace ℝ (Fin 4)) :
    exteriorInv (c • y) = exteriorInv y := by
  have hr : Real.sqrt ((c * y 2) ^ 2 + (c * y 3) ^ 2) = c * Real.sqrt (y 2 ^ 2 + y 3 ^ 2) := by
    rw [show (c * y 2) ^ 2 + (c * y 3) ^ 2 = c ^ 2 * (y 2 ^ 2 + y 3 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hd : ∀ x r : ℝ, c * x / (c * r) = x / r := fun x r => mul_div_mul_left x r hc.ne'
  simp only [exteriorInv, PiLp.smul_apply, smul_eq_mul, hr, hd, mul_div_assoc]

/-- The inverse is a left inverse away from the axis. -/
theorem exteriorInv_normalise {q : EuclideanSpace ℝ (Fin 3)} (h : 1 / 18 ≤ q 0 ^ 2 + q 1 ^ 2) :
    exteriorInv (‖exteriorVec q‖⁻¹ • exteriorVec q) = q := by
  rw [exteriorInv_smul (inv_pos.2 (norm_pos_iff.2 (exteriorVec_ne_zero q)))]
  have hp : 0 < Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := Real.sqrt_pos.2 (by linarith)
  have e : 5 / 9 + 4 / 9 * (9 / 4 * (q 0 ^ 2 + q 1 ^ 2 - 5 / 9)) = q 0 ^ 2 + q 1 ^ 2 := by ring
  ext i
  fin_cases i <;> simp [exteriorInv, exteriorVec, stretch_eq h, hp.ne', e]
  ring

/-- The distance from a point of `exteriorVec` to the great circle, away from the axis. -/
theorem sq_add_sq_exteriorVec (q : EuclideanSpace ℝ (Fin 3)) :
    exteriorVec q 2 ^ 2 + exteriorVec q 3 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  simp [exteriorVec]

/-- The map `exteriorMap` is a local diffeomorphism away from the axis. -/
theorem isLocalDiffeomorphAt_exteriorMap {q : EuclideanSpace ℝ (Fin 3)}
    (h : 1 / 18 < q 0 ^ 2 + q 1 ^ 2) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ exteriorMap q := by
  have hev : ∀ᶠ p in 𝓝 q, exteriorInv (‖exteriorVec p‖⁻¹ • exteriorVec p) = p := by
    have ho : IsOpen {p : EuclideanSpace ℝ (Fin 3) | 1 / 18 < p 0 ^ 2 + p 1 ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [ho.mem_nhds h] with p hp using exteriorInv_normalise (le_of_lt hp)
  refine isLocalDiffeomorphAt_normalise _ contDiff_exteriorVec ?_ hev
  set y : EuclideanSpace ℝ (Fin 4) := ‖exteriorVec q‖⁻¹ • exteriorVec q with hy
  change DifferentiableAt ℝ exteriorInv y
  have hy2 : y 2 ^ 2 + y 3 ^ 2 = (‖exteriorVec q‖⁻¹) ^ 2 * (q 0 ^ 2 + q 1 ^ 2) := by
    rw [← sq_add_sq_exteriorVec, hy]; simp only [PiLp.smul_apply, smul_eq_mul]; ring
  have hpos : 0 < y 2 ^ 2 + y 3 ^ 2 := by
    rw [hy2]
    have := norm_pos_iff.2 (exteriorVec_ne_zero q)
    have : (0 : ℝ) < q 0 ^ 2 + q 1 ^ 2 := by linarith
    positivity
  have harg : 5 / 9 + 4 / 9 * (y 0 / Real.sqrt (y 2 ^ 2 + y 3 ^ 2)) = q 0 ^ 2 + q 1 ^ 2 := by
    have hs : Real.sqrt (y 2 ^ 2 + y 3 ^ 2) =
        ‖exteriorVec q‖⁻¹ * Real.sqrt (q 0 ^ 2 + q 1 ^ 2) := by
      rw [hy2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 (norm_nonneg _))]
    have hn := norm_ne_zero_iff.2 (exteriorVec_ne_zero q)
    have hp : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    rw [hs, hy]
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [mul_div_mul_left _ _ (inv_ne_zero hn)]
    simp [exteriorVec, stretch_eq h.le, hp]
    ring
  have hρ : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 4) =>
      Real.sqrt (v 2 ^ 2 + v 3 ^ 2)) y :=
    DifferentiableAt.sqrt (by fun_prop) hpos.ne'
  have hρi := hρ.inv (Real.sqrt_pos.2 hpos).ne'
  have hu : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 4) =>
      5 / 9 + 4 / 9 * (v 0 / Real.sqrt (v 2 ^ 2 + v 3 ^ 2))) y := by
    simp only [div_eq_mul_inv]
    exact ((DifferentiableAt.mul (by fun_prop) hρi).const_mul _).const_add _
  have hsu := hu.sqrt (by rw [harg]; linarith)
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i <;> simp only [exteriorInv, div_eq_mul_inv] at hsu ⊢
  · exact (hsu.mul (by fun_prop)).mul hρi
  · exact (hsu.mul (by fun_prop)).mul hρi
  · exact (DifferentiableAt.mul (by fun_prop) hρi).const_mul _

/-- The map `exteriorMap` is injective away from the axis. -/
theorem injOn_exteriorMap :
    InjOn exteriorMap {q | 1 / 18 ≤ q 0 ^ 2 + q 1 ^ 2} := fun p hp q hq h => by
  rw [← exteriorInv_normalise hp, ← exteriorInv_normalise hq]
  exact congrArg exteriorInv (congrArg Subtype.val h)

/-- The image of the standard solid torus is the solid torus `1/2 ≤ x₂² + x₃²`. -/
theorem image_exteriorMap :
    exteriorMap '' {q | q 2 ^ 2 + (q 0 ^ 2 + q 1 ^ 2 - 5 / 9) ^ 2 ≤ (4 / 9) ^ 2} =
      {y : S3 | 1 / 2 ≤ y.1 2 ^ 2 + y.1 3 ^ 2} := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_ofPred_eq] at hq ⊢
    have hu : 1 / 9 ≤ q 0 ^ 2 + q 1 ^ 2 := by nlinarith [sq_nonneg (q 2)]
    have hn : ‖exteriorVec q‖ ^ 2 = ((9 / 4 * (q 0 ^ 2 + q 1 ^ 2 - 5 / 9)) ^ 2 +
        (9 / 4 * q 2) ^ 2 + 1) * (q 0 ^ 2 + q 1 ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [exteriorVec, stretch_eq (q := q) (by linarith), mul_pow, Real.sq_sqrt
        (show 0 ≤ q 0 ^ 2 + q 1 ^ 2 by positivity)]
      ring
    have hpos := norm_pos_iff.2 (exteriorVec_ne_zero q)
    simp only [exteriorMap, coe_normalise, mul_pow, ← mul_add, sq_add_sq_exteriorVec]
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (pow_pos hpos 2), hn]
    nlinarith
  · intro hy
    rw [mem_ofPred_eq] at hy
    obtain ⟨v, hv⟩ := y
    simp only at hy
    have hv1 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.1 hv
      have h2 := EuclideanSpace.norm_sq_eq v
      rw [h, Fin.sum_univ_four] at h2
      simpa [sq_abs] using h2.symm
    set ρ : ℝ := Real.sqrt (v 2 ^ 2 + v 3 ^ 2) with hρ
    have hρ2 : ρ ^ 2 = v 2 ^ 2 + v 3 ^ 2 := Real.sq_sqrt (by positivity)
    have hρp : 0 < ρ := Real.sqrt_pos.2 (by linarith)
    have hab : (v 0 / ρ) ^ 2 + (v 1 / ρ) ^ 2 ≤ 1 := by
      rw [div_pow, div_pow, ← add_div, div_le_one (by positivity)]
      linarith
    set u : ℝ := 5 / 9 + 4 / 9 * (v 0 / ρ) with hu
    have hu9 : 1 / 9 ≤ u := by nlinarith [sq_nonneg (v 1 / ρ)]
    have hsu : Real.sqrt u ^ 2 = u := Real.sq_sqrt (by linarith)
    have hsp : 0 < Real.sqrt u := Real.sqrt_pos.2 (by linarith)
    have hq : exteriorInv v 0 ^ 2 + exteriorInv v 1 ^ 2 = u := by
      simp [exteriorInv, ← hρ, ← hu, div_pow, mul_pow, hsu]
      field_simp
      linear_combination -hρ2
    refine ⟨exteriorInv v, ?_, ?_⟩
    · rw [mem_ofPred_eq, hq]
      simp [exteriorInv, ← hρ]
      rw [hu]
      nlinarith
    · have hvec : exteriorVec (exteriorInv v) = (Real.sqrt u / ρ) • v := by
        ext i
        fin_cases i <;>
          simp [exteriorVec, stretch_eq (q := exteriorInv v) (by linarith), hq]
        · rw [hu]; ring
        · simp [exteriorInv, ← hρ]; ring
        · simp [exteriorInv, ← hρ, ← hu]; ring
        · simp [exteriorInv, ← hρ, ← hu]; ring
      apply Subtype.ext
      change ‖exteriorVec (exteriorInv v)‖⁻¹ • exteriorVec (exteriorInv v) = v
      have hc : 0 < Real.sqrt u / ρ := by positivity
      rw [hvec, norm_smul, Real.norm_of_nonneg hc.le, mem_sphere_zero_iff_norm.1 hv, mul_one,
        inv_smul_smul₀ hc.ne']

/-- The map whose radial projection is `chartMap`. -/
def chartVec (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[q 2 * Real.sqrt (1 + q 0 ^ 2) / Real.sqrt (1 + q 1 ^ 2),
    q 1 * Real.sqrt (1 + q 0 ^ 2) / Real.sqrt (1 + q 1 ^ 2), 1, q 0]

/-- The map `chartVec` has no zero. -/
theorem chartVec_ne_zero (q : EuclideanSpace ℝ (Fin 3)) : chartVec q ≠ 0 := fun h => by
  simpa [chartVec] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h

/-- The map `chartVec` is smooth. -/
theorem contDiff_chartVec : ContDiff ℝ ∞ chartVec := by
  have h0 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => Real.sqrt (1 + q 0 ^ 2) :=
    ContDiff.sqrt (by fun_prop) fun q => by positivity
  have h1 : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => Real.sqrt (1 + q 1 ^ 2) :=
    ContDiff.sqrt (by fun_prop) fun q => by positivity
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact ((contDiff_piLp_apply 2).mul h0).div h1 fun q => by positivity
  · exact ((contDiff_piLp_apply 2).mul h0).div h1 fun q => by positivity
  · exact contDiff_const
  · exact contDiff_piLp_apply 2

/-- A chart of the 3-sphere, onto a neighbourhood of the open semicircle `(cos s, 0, sin s, 0)`,
`0 < s < π`, in which the closed tube around the great circle is `1 ≤ |z|`. -/
def chartMap : EuclideanSpace ℝ (Fin 3) → S3 := normalise chartVec_ne_zero

/-- The inverse of `chartMap`, constant on rays. -/
def chartInv (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[y 3 / y 2,
    y 1 / Real.sqrt (y 2 ^ 2 + y 3 ^ 2) /
      Real.sqrt (1 - (y 1 / Real.sqrt (y 2 ^ 2 + y 3 ^ 2)) ^ 2),
    y 0 / Real.sqrt (y 2 ^ 2 + y 3 ^ 2) /
      Real.sqrt (1 - (y 1 / Real.sqrt (y 2 ^ 2 + y 3 ^ 2)) ^ 2)]

/-- The inverse is constant on rays. -/
theorem chartInv_smul {c : ℝ} (hc : 0 < c) (y : EuclideanSpace ℝ (Fin 4)) :
    chartInv (c • y) = chartInv y := by
  have hr : Real.sqrt ((c * y 2) ^ 2 + (c * y 3) ^ 2) = c * Real.sqrt (y 2 ^ 2 + y 3 ^ 2) := by
    rw [show (c * y 2) ^ 2 + (c * y 3) ^ 2 = c ^ 2 * (y 2 ^ 2 + y 3 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hd : ∀ x r : ℝ, c * x / (c * r) = x / r := fun x r => mul_div_mul_left x r hc.ne'
  simp only [chartInv, PiLp.smul_apply, smul_eq_mul, hr, hd]

/-- The chart has a left inverse. -/
theorem chartInv_normalise (q : EuclideanSpace ℝ (Fin 3)) :
    chartInv (‖chartVec q‖⁻¹ • chartVec q) = q := by
  rw [chartInv_smul (inv_pos.2 (norm_pos_iff.2 (chartVec_ne_zero q)))]
  have hb : 0 < Real.sqrt (1 + q 1 ^ 2) := Real.sqrt_pos.2 (by positivity)
  have ha : 0 < Real.sqrt (1 + q 0 ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hc : Real.sqrt (1 - (q 1 / Real.sqrt (1 + q 1 ^ 2)) ^ 2) = 1 / Real.sqrt (1 + q 1 ^ 2) := by
    rw [div_pow, Real.sq_sqrt (by positivity), one_sub_div (by positivity), add_sub_cancel_right,
      Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h2 : q 1 * Real.sqrt (1 + q 0 ^ 2) / Real.sqrt (1 + q 1 ^ 2) / Real.sqrt (1 + q 0 ^ 2) =
      q 1 / Real.sqrt (1 + q 1 ^ 2) := by field_simp
  ext i
  fin_cases i <;> simp [chartInv, chartVec, h2, hc] <;> field_simp

/-- The chart is a local diffeomorphism. -/
theorem isLocalDiffeomorph_chartMap : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ chartMap := by
  intro q
  refine isLocalDiffeomorphAt_normalise _ contDiff_chartVec ?_
    (Filter.Eventually.of_forall chartInv_normalise)
  set y : EuclideanSpace ℝ (Fin 4) := ‖chartVec q‖⁻¹ • chartVec q with hy
  change DifferentiableAt ℝ chartInv y
  have hn : 0 < ‖chartVec q‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (chartVec_ne_zero q))
  have hy2 : y 2 ≠ 0 := by simp [hy, chartVec]
  have hpos : 0 < y 2 ^ 2 + y 3 ^ 2 := by positivity
  have hc : (y 1 / Real.sqrt (y 2 ^ 2 + y 3 ^ 2)) ^ 2 < 1 := by
    rw [div_pow, Real.sq_sqrt hpos.le, div_lt_one hpos, hy]
    simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
    refine mul_lt_mul_of_pos_left ?_ (pow_pos hn 2)
    simp [chartVec, mul_pow, div_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (q 0)]
  have hρ : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 4) =>
      Real.sqrt (v 2 ^ 2 + v 3 ^ 2)) y :=
    DifferentiableAt.sqrt (by fun_prop) hpos.ne'
  have hρi := hρ.inv (Real.sqrt_pos.2 hpos).ne'
  have hy1 : DifferentiableAt ℝ (fun v : EuclideanSpace ℝ (Fin 4) =>
      v 1 / Real.sqrt (v 2 ^ 2 + v 3 ^ 2)) y := by
    simp only [div_eq_mul_inv]
    exact DifferentiableAt.mul (by fun_prop) hρi
  have hk := ((hy1.pow 2).const_sub 1).sqrt (by simpa using (sub_pos.2 hc).ne')
  have hki := hk.inv (Real.sqrt_pos.2 (by simpa using sub_pos.2 hc)).ne'
  rw [differentiableAt_euclidean]
  intro i
  fin_cases i <;> simp only [chartInv, div_eq_mul_inv] at hy1 hki ⊢
  · exact DifferentiableAt.mul (by fun_prop) (DifferentiableAt.inv (by fun_prop) hy2)
  · exact hy1.mul hki
  · exact (DifferentiableAt.mul (by fun_prop) hρi).mul hki

/-- The chart is injective. -/
theorem injective_chartMap : Function.Injective chartMap := fun p q h => by
  rw [← chartInv_normalise p, ← chartInv_normalise q]
  exact congrArg chartInv (congrArg Subtype.val h)

/-- In the chart the solid torus `x₂² + x₃² ≤ 1/2` is `1 ≤ |z|`. -/
theorem chartMap_mem_iff (q : EuclideanSpace ℝ (Fin 3)) :
    (chartMap q).1 2 ^ 2 + (chartMap q).1 3 ^ 2 ≤ 1 / 2 ↔ 1 ≤ |q 2| := by
  have hn : ‖chartVec q‖ ^ 2 =
      (q 2 ^ 2 + q 1 ^ 2) * (1 + q 0 ^ 2) / (1 + q 1 ^ 2) + (1 + q 0 ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [chartVec, mul_pow, div_pow, Real.sq_sqrt (show 0 ≤ 1 + q 0 ^ 2 by positivity),
      Real.sq_sqrt (show 0 ≤ 1 + q 1 ^ 2 by positivity)]
    ring
  have hpos : 0 < ‖chartVec q‖ := norm_pos_iff.2 (chartVec_ne_zero q)
  have hv : chartVec q 2 ^ 2 + chartVec q 3 ^ 2 = 1 + q 0 ^ 2 := by simp [chartVec]
  simp only [chartMap, coe_normalise, mul_pow, ← mul_add, hv]
  rw [inv_pow, inv_mul_eq_div, div_le_iff₀ (pow_pos hpos 2), hn, ← one_le_sq_iff_one_le_abs]
  rw [show 1 / 2 * ((q 2 ^ 2 + q 1 ^ 2) * (1 + q 0 ^ 2) / (1 + q 1 ^ 2) + (1 + q 0 ^ 2)) =
    (q 2 ^ 2 + q 1 ^ 2 + (1 + q 1 ^ 2)) * (1 + q 0 ^ 2) / (2 * (1 + q 1 ^ 2)) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]

/-- The chart carries the axis to the open semicircle. -/
theorem coe_chartMap_axis {q : EuclideanSpace ℝ (Fin 3)} (h0 : q 0 = 0) (h1 : q 1 = 0) :
    (chartMap q : EuclideanSpace ℝ (Fin 4)) =
      (Real.sqrt (1 + q 2 ^ 2))⁻¹ • !₂[q 2, 0, 1, 0] := by
  have hv : chartVec q = !₂[q 2, 0, 1, 0] := by simp [chartVec, h0, h1]
  change ‖chartVec q‖⁻¹ • chartVec q = _
  rw [hv, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  congr 3
  simp [add_comm]

/-- The semicircle `(cos πs, 0, sin πs, 0)`, an arc with both ends on the great circle. -/
def semicircle (s : ℝ) : S3 :=
  ⟨!₂[Real.cos (Real.pi * s), 0, Real.sin (Real.pi * s), 0], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩

end Knot.SphereTunnel

end
