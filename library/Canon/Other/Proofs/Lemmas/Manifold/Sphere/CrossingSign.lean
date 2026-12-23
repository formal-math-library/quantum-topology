import Canon.Other.Proofs.Knot.Sphere.Basic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Signs of crossings on the three-sphere

Three functions on the three-sphere have at each point a determinant: that of the point and of the
derivatives of their radial extensions. It is not zero where the three are a submersion. Along a
curve on which the first two vanish it orients the curve: there is one sign by which the third rises
along a parameter wherever its determinant is positive.

## Main definitions

* `Canon.SphereThree.crossingDet`

## Main results

* `Canon.SphereThree.crossingDet_ne_zero`
* `Canon.SphereThree.exists_crossing_direction`
-/

noncomputable section

open Set Filter Topology Function Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.SphereThree

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The point of the sphere under a vector, the pole for zero. -/
def radialPoint (y : E4) : SphereThree :=
  if h : y = 0 then northPole
  else ⟨‖y‖⁻¹ • y, by simp [norm_smul, norm_ne_zero_iff.2 h]⟩

/-- The extension of a function on the sphere constant along rays. -/
def radialExtend (f : SphereThree → ℝ) (y : E4) : ℝ := f (radialPoint y)

theorem ne_zero (x : SphereThree) : (x : E4) ≠ 0 := fun h => by
  simpa [h] using mem_sphere_zero_iff_norm.1 x.2

@[simp]
theorem radialPoint_coe (x : SphereThree) : radialPoint (x : E4) = x := by
  rw [radialPoint, dif_neg x.ne_zero]
  exact Subtype.ext (by simp [mem_sphere_zero_iff_norm.1 x.2])

theorem radialPoint_smul {r : ℝ} (hr : 0 < r) {y : E4} (hy : y ≠ 0) :
    radialPoint (r • y) = radialPoint y := by
  rw [radialPoint, radialPoint, dif_neg (smul_ne_zero hr.ne' hy), dif_neg hy]
  refine Subtype.ext ?_
  show ‖r • y‖⁻¹ • r • y = ‖y‖⁻¹ • y
  rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv, mul_comm r⁻¹, mul_assoc,
    inv_mul_cancel₀ hr.ne', mul_one]

@[simp]
theorem radialExtend_coe (f : SphereThree → ℝ) (x : SphereThree) : radialExtend f x = f x := by
  simp [radialExtend]

theorem contMDiffAt_radialPoint {y : E4} (hy : y ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E4) (𝓡 3) ∞ radialPoint y := by
  let U : TopologicalSpace.Opens E4 := ⟨{y | y ≠ 0}, isOpen_compl_singleton⟩
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hg : ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ, E4) ∞ fun y : U => ‖(y : E4)‖⁻¹ • (y : E4) := fun y => by
    refine (contMDiffAt_subtype_iff (f := fun y : E4 => ‖y‖⁻¹ • y)).2 ?_
    exact (((contDiffAt_id.norm ℝ y.2).inv (norm_ne_zero_iff.2 y.2)).smul
      contDiffAt_id).contMDiffAt
  have hs : ContMDiff 𝓘(ℝ, E4) (𝓡 3) ∞ fun y : U => radialPoint y := by
    refine (hg.codRestrict_sphere fun y => ?_).congr fun y => Subtype.ext ?_
    · simp [norm_smul, norm_ne_zero_iff.2 y.2]
    · show ((radialPoint y : SphereThree) : E4) = ‖(y : E4)‖⁻¹ • (y : E4)
      rw [radialPoint, dif_neg y.2]
  exact (contMDiffAt_subtype_iff (f := radialPoint)).1 (hs ⟨y, hy⟩)

theorem contDiffAt_radialExtend {f : SphereThree → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {y : E4}
    (hy : y ≠ 0) : ContDiffAt ℝ ∞ (radialExtend f) y :=
  ((hf _).comp y (contMDiffAt_radialPoint hy)).contDiffAt

/-- The derivative of a radial extension vanishes on the point. -/
theorem fderiv_radialExtend_self {f : SphereThree → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (x : SphereThree) : fderiv ℝ (radialExtend f) x (x : E4) = 0 := by
  have hd : HasFDerivAt (radialExtend f) (fderiv ℝ (radialExtend f) x) ((1 : ℝ) • (x : E4)) := by
    rw [one_smul]
    exact ((contDiffAt_radialExtend hf x.ne_zero).differentiableAt (by simp)).hasFDerivAt
  have hl : HasDerivAt (fun r : ℝ => r • (x : E4)) (x : E4) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const (x : E4)
  refine (hd.comp_hasDerivAt (1 : ℝ) hl).unique ?_
  refine (hasDerivAt_const (1 : ℝ) (f x)).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds (one_pos (α := ℝ))] with r hr
  simp [radialExtend, radialPoint_smul hr x.ne_zero]

/-- The rows of the determinant. -/
def crossingRows (f g t : SphereThree → ℝ) (x : SphereThree) : Fin 4 → E4 →L[ℝ] ℝ :=
  ![innerSL ℝ (x : E4), fderiv ℝ (radialExtend f) x, fderiv ℝ (radialExtend g) x,
    fderiv ℝ (radialExtend t) x]

/-- The matrix of the determinant. -/
def crossingMatrix (f g t : SphereThree → ℝ) (x : SphereThree) : Matrix (Fin 4) (Fin 4) ℝ :=
  .of fun i j => crossingRows f g t x i (EuclideanSpace.single j 1)

/-- The determinant of a point and the derivatives of three functions there. -/
def crossingDet (f g t : SphereThree → ℝ) (x : SphereThree) : ℝ := (crossingMatrix f g t x).det

variable {f g t : SphereThree → ℝ}

theorem crossingMatrix_mulVec (x : SphereThree) (v : E4) :
    crossingMatrix f g t x *ᵥ v.ofLp = fun i => crossingRows f g t x i v := by
  funext i
  conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v, map_sum]
  simp [Matrix.mulVec, dotProduct, crossingMatrix, mul_comm]

theorem crossingDet_swap (x : SphereThree) : crossingDet f t g x = -crossingDet f g t x := by
  have h : crossingMatrix f t g x =
      (crossingMatrix f g t x).submatrix (Equiv.swap (2 : Fin 4) 3) id := by
    ext i j
    fin_cases i <;> rfl
  rw [crossingDet, crossingDet, h, det_permute, Equiv.Perm.sign_swap (by decide)]
  simp

theorem continuous_crossingDet (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t) :
    Continuous (crossingDet f g t) := by
  have hrow : ∀ {h : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h → ∀ v : E4,
      Continuous fun x : SphereThree => fderiv ℝ (radialExtend h) x v := fun {h} hh v =>
    continuous_iff_continuousAt.2 fun x =>
      ((((contDiffAt_radialExtend hh x.ne_zero).continuousAt_fderiv (by simp)).comp
        (f := fun y : SphereThree => (y : E4)) continuous_subtype_val.continuousAt).clm_apply
          continuousAt_const)
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  fin_cases i
  · exact ((innerSL ℝ).continuous.comp continuous_subtype_val).clm_apply continuous_const
  exacts [hrow hf _, hrow hg _, hrow ht _]

/-- Where three functions are a submersion their determinant is not zero. -/
theorem crossingDet_ne_zero (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t) {x : SphereThree}
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (f y, g y, t y)) x)) :
    crossingDet f g t x ≠ 0 := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let H : E4 → ℝ × ℝ × ℝ := fun y => (radialExtend f y, radialExtend g y, radialExtend t y)
  have hd : ∀ {h : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h →
      HasFDerivAt (radialExtend h) (fderiv ℝ (radialExtend h) x) (x : E4) := fun hh =>
    ((contDiffAt_radialExtend hh x.ne_zero).differentiableAt (by simp)).hasFDerivAt
  have hH := (hd hf).prodMk ((hd hg).prodMk (hd ht))
  have hc := hH.hasMFDerivAt.comp x ((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞) x
    ).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [show (fun y => (f y, g y, t y)) = H ∘ ((↑) : SphereThree → E4) by funext y; simp [H],
    hc.mfderiv] at h
  have hsurj : Surjective ((fderiv ℝ (radialExtend f) x).prod
      ((fderiv ℝ (radialExtend g) x).prod (fderiv ℝ (radialExtend t) x))) := fun z =>
    let ⟨v, hv⟩ := h z
    ⟨_, hv⟩
  suffices hu : IsUnit (crossingMatrix f g t x) from ((isUnit_iff_isUnit_det _).1 hu).ne_zero
  refine mulVec_surjective_iff_isUnit.1 fun z => ?_
  obtain ⟨v, hv⟩ := hsurj (z 1, z 2, z 3)
  obtain ⟨h1, h2, h3⟩ : fderiv ℝ (radialExtend f) x v = z 1 ∧
      fderiv ℝ (radialExtend g) x v = z 2 ∧ fderiv ℝ (radialExtend t) x v = z 3 :=
    ⟨congrArg Prod.fst hv, congrArg (fun q => q.2.1) hv, congrArg (fun q => q.2.2) hv⟩
  refine ⟨(v + (z 0 - ⟪(x : E4), v⟫) • (x : E4)).ofLp, ?_⟩
  rw [crossingMatrix_mulVec]
  funext i
  fin_cases i
  · show ⟪(x : E4), v + (z 0 - ⟪(x : E4), v⟫) • (x : E4)⟫ = z 0
    rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
      mem_sphere_zero_iff_norm.1 x.2]
    ring
  · simp [crossingRows, h1, fderiv_radialExtend_self hf]
  · simp [crossingRows, h2, fderiv_radialExtend_self hg]
  · simp [crossingRows, h3, fderiv_radialExtend_self ht]

/-- Where two functions are a submersion, a third makes their determinant non-zero. -/
theorem exists_crossingDet_ne_zero (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {x : SphereThree}
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)) :
    ∃ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t ∧ crossingDet f g t x ≠ 0 := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hd : ∀ {h : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h →
      HasFDerivAt (radialExtend h) (fderiv ℝ (radialExtend h) x) (x : E4) := fun hh =>
    ((contDiffAt_radialExtend hh x.ne_zero).differentiableAt (by simp)).hasFDerivAt
  have hc := ((hd hf).prodMk (hd hg)).hasMFDerivAt.comp x
    ((contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞) x).mdifferentiableAt (by simp)).hasMFDerivAt
  rw [show (fun y => (f y, g y)) =
    (fun y => (radialExtend f y, radialExtend g y)) ∘ ((↑) : SphereThree → E4) by funext y; simp,
    hc.mfderiv] at h
  have hsurj : Surjective
      ((fderiv ℝ (radialExtend f) x).prod (fderiv ℝ (radialExtend g) x)) := fun z =>
    let ⟨v, hv⟩ := h z
    ⟨_, hv⟩
  let M : E4 →L[ℝ] ℝ × ℝ × ℝ := (innerSL ℝ (x : E4)).prod
    ((fderiv ℝ (radialExtend f) x).prod (fderiv ℝ (radialExtend g) x))
  have hM : Surjective M := fun z => by
    obtain ⟨v, hv⟩ := hsurj z.2
    obtain ⟨h1, h2⟩ : fderiv ℝ (radialExtend f) x v = z.2.1 ∧
        fderiv ℝ (radialExtend g) x v = z.2.2 := ⟨congrArg Prod.fst hv, congrArg Prod.snd hv⟩
    refine ⟨v + (z.1 - ⟪(x : E4), v⟫) • (x : E4), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
    · show ⟪(x : E4), v + (z.1 - ⟪(x : E4), v⟫) • (x : E4)⟫ = z.1
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.1 x.2]
      ring
    · simp [M, h1, fderiv_radialExtend_self hf]
    · simp [M, h2, fderiv_radialExtend_self hg]
  have hker : Module.finrank ℝ M.toLinearMap.ker = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker M.toLinearMap
    rw [LinearMap.range_eq_top.2 hM, finrank_top] at h
    simp at h
    omega
  obtain ⟨⟨w, hw⟩, hw0, hspan⟩ := finrank_eq_one_iff'.1 hker
  have hw0' : w ≠ 0 := fun h' => hw0 (Subtype.ext h')
  have hMw : ⟪(x : E4), w⟫ = 0 := congrArg Prod.fst hw
  let u : SphereThree → ℝ := fun y => ⟪w, (y : E4)⟫
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := (innerSL ℝ w).contMDiff.comp contMDiff_coe_sphere
  refine ⟨u, hu, fun h0 => ?_⟩
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h0
  set v' : E4 := WithLp.toLp 2 v
  have hrow : ∀ i, crossingRows f g u x i v' = 0 := fun i => by
    have := congrFun ((crossingMatrix_mulVec (f := f) (g := g) (t := u) x v').symm.trans hMv) i
    simpa using this
  obtain ⟨c, hc⟩ := hspan ⟨v', Prod.ext (hrow 0) (Prod.ext (hrow 1) (hrow 2))⟩
  have hcv : c • w = v' := congrArg Subtype.val hc
  -- the derivative along the kernel
  have hnw : fderiv ℝ (radialExtend u) x w = ⟪w, w⟫ := by
    have hl : HasDerivAt (fun r : ℝ => (x : E4) + r • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (x : E4)
    have hd' : HasFDerivAt (radialExtend u) (fderiv ℝ (radialExtend u) x)
        ((fun r : ℝ => (x : E4) + r • w) 0) := by
      simpa using hd hu
    have hn : ∀ r : ℝ, ‖(x : E4) + r • w‖ = Real.sqrt (1 + r * r * ⟪w, w⟫) := fun r => by
      rw [norm_eq_sqrt_real_inner, inner_add_add_self, inner_smul_right, real_inner_smul_left,
        inner_smul_right, real_inner_smul_left, real_inner_comm (x : E4) w, hMw,
        real_inner_self_eq_norm_sq (x : E4), mem_sphere_zero_iff_norm.1 x.2]
      ring_nf
    refine (hd'.comp_hasDerivAt (0 : ℝ) hl).unique ?_
    have hq : HasDerivAt (fun r : ℝ => r * ⟪w, w⟫ / Real.sqrt (1 + r * r * ⟪w, w⟫)) ⟪w, w⟫ 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).mul_const ⟪w, w⟫).fun_div
        (((((hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' (0 : ℝ))).mul_const ⟪w, w⟫).const_add
          1).sqrt (by simp)) (by simp)
      simpa using h
    refine hq.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_)
    have hne : (x : E4) + r • w ≠ 0 := fun h' => by
      have h1 := hn r
      rw [h', norm_zero] at h1
      have : 0 < 1 + r * r * ⟪w, w⟫ := by
        nlinarith [real_inner_self_nonneg (x := w), mul_self_nonneg r]
      exact (Real.sqrt_pos.2 this).ne h1
    show u (radialPoint _) = _
    simp only [u, radialPoint, dif_neg hne, inner_smul_right, hn, inner_add_right,
      real_inner_comm (x : E4) w, hMw, zero_add]
    ring
  have h3 : fderiv ℝ (radialExtend u) x v' = 0 := hrow 3
  rw [← hcv, map_smul, hnw, smul_eq_mul] at h3
  rcases mul_eq_zero.1 h3 with hc0 | hc0
  · refine hv ?_
    have : v' = 0 := by rw [← hcv, hc0, zero_smul]
    simpa [v'] using congrArg WithLp.ofLp this
  · exact hw0' (inner_self_eq_zero.1 hc0)

/-- The map that straightens a curve at a point where the determinant is not zero. -/
private theorem exists_straight_deriv (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t) {x : SphereThree}
    (h0 : crossingDet f g t x ≠ 0) :
    ∃ L : E4 ≃L[ℝ] (Fin 4 → ℝ), (∀ v i, L v i = crossingRows f g t x i v) ∧ HasStrictFDerivAt
      (fun y : E4 => ![‖y‖ ^ 2 / 2, radialExtend f y, radialExtend g y, radialExtend t y])
      (L : E4 →L[ℝ] Fin 4 → ℝ) (x : E4) := by
  let A : E4 →L[ℝ] Fin 4 → ℝ := ContinuousLinearMap.pi (crossingRows f g t x)
  have hA : ∀ v, A v = crossingMatrix f g t x *ᵥ v.ofLp := fun v =>
    (crossingMatrix_mulVec x v).symm
  have hu : IsUnit (crossingMatrix f g t x) :=
    (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h0)
  have hinj : Injective A := fun v v' h => WithLp.ofLp_injective 2
    (mulVec_injective_iff_isUnit.2 hu (by rw [← hA, ← hA, h]))
  have hsur : Surjective A := fun z => by
    obtain ⟨v, hv⟩ := mulVec_surjective_iff_isUnit.2 hu z
    exact ⟨WithLp.toLp 2 v, (hA _).trans hv⟩
  let L := (LinearEquiv.ofBijective A.toLinearMap ⟨hinj, hsur⟩).toContinuousLinearEquiv
  refine ⟨L, fun v i => rfl, ?_⟩
  rw [show (L : E4 →L[ℝ] Fin 4 → ℝ) = A from ContinuousLinearMap.ext fun v => rfl]
  have hs : ∀ {h : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h →
      HasStrictFDerivAt (radialExtend h) (fderiv ℝ (radialExtend h) x) (x : E4) := fun hh =>
    (contDiffAt_radialExtend hh x.ne_zero).hasStrictFDerivAt (by simp)
  have hn : HasStrictFDerivAt (fun y : E4 => ‖y‖ ^ 2 / 2) (innerSL ℝ (x : E4)) (x : E4) := by
    have h := (hasStrictFDerivAt_norm_sq (x : E4)).const_mul (2 : ℝ)⁻¹
    simp only [div_eq_inv_mul]
    refine h.congr_fderiv ?_
    ext v
    simp
  refine hasStrictFDerivAt_pi.2 fun i => ?_
  fin_cases i
  exacts [hn, hs hf, hs hg, hs ht]

/-- Near a point where the determinant is not zero the third function is injective on the curve. -/
theorem exists_injOn_of_crossingDet_ne_zero (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t) {x : SphereThree}
    (h0 : crossingDet f g t x ≠ 0) :
    ∃ V ∈ 𝓝 x, InjOn t {y ∈ V | f y = 0 ∧ g y = 0} := by
  obtain ⟨L, -, hΦ⟩ := exists_straight_deriv hf hg ht h0
  refine ⟨Subtype.val ⁻¹' (hΦ.toOpenPartialHomeomorph _).source,
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((hΦ.toOpenPartialHomeomorph _).open_source.mem_nhds hΦ.mem_toOpenPartialHomeomorph_source),
    fun y hy z hz hyz => Subtype.ext ((hΦ.toOpenPartialHomeomorph _).injOn hy.1 hz.1 ?_)⟩
  rw [hΦ.toOpenPartialHomeomorph_coe]
  funext i
  fin_cases i
  · show ‖(y : E4)‖ ^ 2 / 2 = ‖(z : E4)‖ ^ 2 / 2
    rw [mem_sphere_zero_iff_norm.1 y.2, mem_sphere_zero_iff_norm.1 z.2]
  · show radialExtend f y = radialExtend f z
    simp [hy.2.1, hz.2.1]
  · show radialExtend g y = radialExtend g z
    simp [hy.2.2, hz.2.2]
  · show radialExtend t y = radialExtend t z
    simp [hyz]

/-- Near a point of the curve two functions rise and fall together when their determinants have one
sign, and oppositely otherwise. -/
theorem eventually_increments (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) (ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t)
    {t' : SphereThree → ℝ} (ht' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t') {x : SphereThree}
    (hfx : f x = 0) (hgx : g x = 0) (h0 : crossingDet f g t x ≠ 0)
    (h0' : crossingDet f g t' x ≠ 0) :
    ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0 → y ≠ x →
      0 < crossingDet f g t x * crossingDet f g t' x * ((t y - t x) * (t' y - t' x)) := by
  obtain ⟨L, hL, hΦ⟩ := exists_straight_deriv hf hg ht h0
  set G : E4 → Fin 4 → ℝ := fun y =>
    ![‖y‖ ^ 2 / 2, radialExtend f y, radialExtend g y, radialExtend t y]
  -- the derivative of the other function in terms of the rows
  obtain ⟨c, hc⟩ := vecMul_surjective_iff_isUnit.2
    ((isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h0))
    fun j => crossingRows f g t' x 3 (EuclideanSpace.single j 1)
  have hdet : crossingDet f g t' x = c 3 * crossingDet f g t x := by
    have h : crossingMatrix f g t' x =
        (crossingMatrix f g t x).updateRow 3 (∑ k, c k • (crossingMatrix f g t x) k) := by
      ext i j
      rcases eq_or_ne i 3 with rfl | hi
      · rw [updateRow_self, Finset.sum_apply]
        exact (congrFun hc j).symm
      · rw [updateRow_ne hi]
        fin_cases i
        exacts [rfl, rfl, rfl, absurd rfl hi]
    rw [crossingDet, h, det_updateRow_sum, smul_eq_mul]
    rfl
  have hℓ : ∀ v, fderiv ℝ (radialExtend t') x v = ∑ k, c k * L v k := fun v => by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v, map_sum]
    have : ∀ j, fderiv ℝ (radialExtend t') x (EuclideanSpace.single j 1) =
        ∑ k, c k * crossingMatrix f g t x k j := fun j => (congrFun hc j).symm
    simp only [hL, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
      smul_eq_mul, this, ← congrFun (crossingMatrix_mulVec x v), Matrix.mulVec, dotProduct,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hrem : (fun y : E4 => radialExtend t' y - radialExtend t' x -
      ∑ k, c k * (G y k - G x k)) =o[𝓝 (x : E4)] fun y => G y - G x := by
    have hG : (fun y : E4 => G y - G x - L (y - x)) =o[𝓝 (x : E4)] fun y => y - (x : E4) :=
      hΦ.hasFDerivAt.isLittleO
    have ht'' :=
      ((contDiffAt_radialExtend ht' x.ne_zero).differentiableAt (by simp)).hasFDerivAt.isLittleO
    have hbig : (fun y : E4 => y - (x : E4)) =O[𝓝 (x : E4)] fun y => G y - G x :=
      (L.isBigO_sub_rev (𝓝 (x : E4)) (x : E4)).trans
        (((hG.trans_isBigO (L.isBigO_sub_rev (𝓝 (x : E4)) (x : E4))).right_isBigO_add).congr_right
          fun y => sub_add_cancel _ _)
    let φ : (Fin 4 → ℝ) →L[ℝ] ℝ := ∑ k, c k • ContinuousLinearMap.proj k
    refine ((ht''.sub ((φ.isBigO_comp _ _).trans_isLittleO hG)).trans_isBigO hbig).congr_left
      fun y => ?_
    simp only [φ, FunLike.coe_sum, FunLike.coe_smul,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
      hℓ, mul_sub, Finset.sum_sub_distrib]
    ring
  have hne : c 3 ≠ 0 := fun h => h0' (by rw [hdet, h, zero_mul])
  have hcoe : Tendsto ((↑) : SphereThree → E4) (𝓝 x) (𝓝 (x : E4)) :=
    continuous_subtype_val.continuousAt
  obtain ⟨V, hV, hinj⟩ := exists_injOn_of_crossingDet_ne_zero hf hg ht h0
  filter_upwards [hcoe.eventually (hrem.bound (half_pos (abs_pos.2 hne))), hV]
    with y hy hyV hfy hgy hyx
  have h012 : ∀ k : Fin 4, k ≠ 3 → G y k - G x k = 0 := by
    intro k hk
    fin_cases k
    · show ‖(y : E4)‖ ^ 2 / 2 - ‖(x : E4)‖ ^ 2 / 2 = 0
      rw [mem_sphere_zero_iff_norm.1 y.2, mem_sphere_zero_iff_norm.1 x.2, sub_self]
    · simp [G, hfy, hfx]
    · simp [G, hgy, hgx]
    · exact absurd rfl hk
  set a := t y - t x
  have ha : G y 3 - G x 3 = a := by simp [G, a]
  have hnorm : ‖G y - G x‖ ≤ |a| := (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun k => by
    by_cases hk : k = 3
    · subst hk
      rw [Pi.sub_apply, ha, Real.norm_eq_abs]
    · rw [Pi.sub_apply, h012 k hk, norm_zero]
      exact abs_nonneg _
  rw [Finset.sum_eq_single (3 : Fin 4) (fun k _ hk => by rw [h012 k hk, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h), ha, radialExtend_coe, radialExtend_coe,
    Real.norm_eq_abs] at hy
  have hy' := hy.trans (mul_le_mul_of_nonneg_left hnorm (half_pos (abs_pos.2 hne)).le)
  have ha0 : a ≠ 0 := fun h => hyx (hinj ⟨hyV, hfy, hgy⟩ ⟨mem_of_mem_nhds hV, hfx, hgx⟩
    (sub_eq_zero.1 h))
  rw [hdet]
  have hsq : 0 < crossingDet f g t x * crossingDet f g t x := mul_self_pos.2 h0
  have hmain : 0 < c 3 * (a * (t' y - t' x)) := by
    set b := t' y - t' x
    have h1 : |b - c 3 * a| * |c 3 * a| ≤ (c 3 * a) * (c 3 * a) / 2 := by
      have h2 := mul_le_mul_of_nonneg_right hy' (abs_nonneg (c 3 * a))
      rw [abs_mul] at h2 ⊢
      nlinarith [sq_abs (c 3), sq_abs a]
    have h2 : 0 < (c 3 * a) * (c 3 * a) := mul_self_pos.2 (mul_ne_zero hne ha0)
    have h3 := neg_abs_le ((b - c 3 * a) * (c 3 * a))
    rw [abs_mul] at h3
    nlinarith
  nlinarith [mul_pos hsq hmain]

/-- Along a curve on which two functions vanish there is one sign by which any third function
rises where its determinant is positive. -/
theorem exists_crossing_direction (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) {p : ℝ → SphereThree} (hp : Continuous p)
    (hz : ∀ u, f (p u) = 0 ∧ g (p u) = 0) (hinj : ∀ u, InjOn p (Icc (u - 1) (u + 1)))
    (hreg : ∀ u, ∃ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t ∧ crossingDet f g t (p u) ≠ 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t → ∀ u,
      crossingDet f g t (p u) ≠ 0 → ∀ᶠ v in 𝓝[≠] u,
        0 < σ * crossingDet f g t (p u) * ((t (p v) - t (p u)) * (v - u)) := by
  let P : ℝ → ℝ → Prop := fun σ u => ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ t →
    crossingDet f g t (p u) ≠ 0 → ∀ᶠ v in 𝓝[≠] u,
      0 < σ * crossingDet f g t (p u) * ((t (p v) - t (p u)) * (v - u))
  have hloc : ∀ u₀, ∃ σ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ u in 𝓝 u₀, P σ u := by
    intro u₀
    obtain ⟨t, ht, h0⟩ := hreg u₀
    obtain ⟨V, hV, hVinj⟩ := exists_injOn_of_crossingDet_ne_zero hf hg ht h0
    set Ω := fun u => crossingDet f g t (p u)
    have hΩ : Continuous Ω := (continuous_crossingDet hf hg ht).comp hp
    obtain ⟨e, he, hball⟩ : ∃ e > 0, ∀ u, |u - u₀| ≤ e → p u ∈ V ∧ 0 < Ω u₀ * Ω u := by
      obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (hp.continuousAt hV)
        ((isOpen_lt continuous_const (continuous_const.mul hΩ)).mem_nhds
          (show 0 < Ω u₀ * Ω u₀ from mul_self_pos.2 h0)))
      exact ⟨e / 2, half_pos he, fun u hu => hsub (by
        rw [Metric.mem_ball, Real.dist_eq]; linarith)⟩
    set r := min e 1
    have hr : 0 < r := lt_min he one_pos
    have hrI : ∀ u ∈ Icc (u₀ - r) (u₀ + r), |u - u₀| ≤ e := fun u hu =>
      abs_le.2 ⟨by linarith [hu.1, min_le_left e 1], by linarith [hu.2, min_le_left e 1]⟩
    have htinj : InjOn (t ∘ p) (Icc (u₀ - r) (u₀ + r)) := fun a ha b hb hab => by
      refine (hinj u₀).mono ?_ ha hb (hVinj ⟨(hball a (hrI a ha)).1, hz a⟩
        ⟨(hball b (hrI b hb)).1, hz b⟩ hab)
      exact Icc_subset_Icc (by linarith [min_le_right e 1]) (by linarith [min_le_right e 1])
    obtain ⟨d, hd, hmono⟩ : ∃ d : ℝ, (d = 1 ∨ d = -1) ∧ ∀ a ∈ Icc (u₀ - r) (u₀ + r),
        ∀ b ∈ Icc (u₀ - r) (u₀ + r), a ≠ b →
          0 < d * ((t (p b) - t (p a)) * (b - a)) := by
      rcases ((ht.continuous.comp hp).continuousOn).strictMonoOn_of_injOn_Icc'
        (by linarith) htinj with h | h
      · refine ⟨1, .inl rfl, fun a ha b hb hab => ?_⟩
        rw [one_mul]
        rcases hab.lt_or_gt with h' | h'
        · exact mul_pos (sub_pos.2 (h ha hb h')) (sub_pos.2 h')
        · exact mul_pos_of_neg_of_neg (sub_neg.2 (h hb ha h')) (sub_neg.2 h')
      · refine ⟨-1, .inr rfl, fun a ha b hb hab => ?_⟩
        rcases hab.lt_or_gt with h' | h'
        · have h1 := mul_pos (sub_pos.2 (show t (p b) < t (p a) from h ha hb h')) (sub_pos.2 h')
          linarith
        · have h1 := mul_pos (sub_pos.2 (show t (p a) < t (p b) from h hb ha h')) (sub_pos.2 h')
          linarith
    obtain ⟨s, hs, hspos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * Ω u₀ := by
      rcases lt_or_gt_of_ne h0 with h | h
      · exact ⟨-1, .inr rfl, by linarith [show Ω u₀ < 0 from h]⟩
      · exact ⟨1, .inl rfl, by linarith [show 0 < Ω u₀ from h]⟩
    refine ⟨d * s, by rcases hd with rfl | rfl <;> rcases hs with rfl | rfl <;> norm_num, ?_⟩
    filter_upwards [Ioo_mem_nhds (show u₀ - r < u₀ by linarith) (show u₀ < u₀ + r by linarith)]
      with u hu t' ht' h'
    have huI : u ∈ Icc (u₀ - r) (u₀ + r) := Ioo_subset_Icc_self hu
    have hΩu : Ω u ≠ 0 := fun h => by simpa [h] using (hball u (hrI u huI)).2
    have hev := eventually_increments hf hg ht ht' (hz u).1 (hz u).2 hΩu h'
    have hnear : ∀ᶠ v in 𝓝[≠] u, v ∈ Icc (u₀ - r) (u₀ + r) ∧ v ∈ Icc (u - 1) (u + 1) :=
      mem_nhdsWithin_of_mem_nhds (inter_mem (Icc_mem_nhds hu.1 hu.2)
        (Icc_mem_nhds (by linarith) (by linarith)))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hp.continuousAt.preimage_mem_nhds hev), hnear,
      self_mem_nhdsWithin] with v hv hvI hvu
    have hvu : v ≠ u := hvu
    have hpne : p v ≠ p u := fun h => hvu (hinj u hvI.2 ⟨by linarith, by linarith⟩ h)
    have h1 := hv (hz v).1 (hz v).2 hpne
    have h2 := hmono u huI v hvI.1 hvu.symm
    have h3 : 0 < s * Ω u := by
      have h5 : 0 < (s * Ω u₀) * (Ω u₀ * Ω u) := mul_pos hspos (hball u (hrI u huI)).2
      nlinarith [mul_self_pos.2 h0, sq_nonneg (Ω u₀)]
    have hprod := mul_pos (mul_pos h1 h2) h3
    set a := t (p v) - t (p u)
    set b := t' (p v) - t' (p u)
    set w := v - u
    set Ω' := crossingDet f g t' (p u)
    have hpos : 0 < a * a * (Ω u * Ω u) := by
      have : a ≠ 0 := fun h => by simp [h] at h2
      exact mul_pos (mul_self_pos.2 this) (mul_self_pos.2 hΩu)
    by_contra hcon
    have hcon' : d * s * Ω' * (b * w) ≤ 0 := not_lt.1 hcon
    have := mul_nonpos_of_nonneg_of_nonpos hpos.le hcon'
    nlinarith
  have huniq : ∀ u σ σ', (σ = 1 ∨ σ = -1) → (σ' = 1 ∨ σ' = -1) → P σ u → P σ' u → σ = σ' := by
    intro u σ σ' hσ hσ' h h'
    obtain ⟨t, ht, h0⟩ := hreg u
    obtain ⟨v, hv, hv'⟩ := ((h t ht h0).and (h' t ht h0)).exists
    rcases hσ with rfl | rfl <;> rcases hσ' with rfl | rfl <;> first | rfl | nlinarith
  choose σ hσ hσu using hloc
  have hconst : ∀ u, σ u = σ 0 := by
    have hlc : IsLocallyConstant σ := (IsLocallyConstant.iff_eventually_eq σ).2 fun u => by
      filter_upwards [hσu u] with v hv
      exact huniq v _ _ (hσ v) (hσ u) (hσu v).self_of_nhds hv
    exact fun u => hlc.apply_eq_of_preconnectedSpace u 0
  refine ⟨σ 0, by rcases hσ 0 with h | h <;> simp [h], fun t ht u h0 => ?_⟩
  rw [← hconst u]
  exact (hσu u).self_of_nhds t ht h0

end Canon.SphereThree

end
