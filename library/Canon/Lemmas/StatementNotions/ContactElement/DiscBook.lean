/-
The contact diagram of the three-sphere with disc pages.
-/
import Canon.HeegaardFloer.Contact
import Canon.HeegaardFloer.ContactClass.Reversed
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.FloerAnalysis.Naturality.TorusNeck
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold3.SphereBook

/-!
# The disc open book of the three-sphere

The open book of the three-sphere with a great circle as binding has discs as pages, so no arc is
needed to cut a page into a disc.  Two opposite pages form an equatorial sphere, and the diagram of
genus zero is the contact diagram of the structures that this open book supports.

## Main results

* `StatementNotions.discDiffeomorphism`: an isometry that carries the diagram of genus zero to the
  sphere with the opposite orientation.
* `StatementNotions.isContactDiagram_disc`: the carried diagram is a contact diagram.
-/

open FloerAnalysis HeegaardFloer Manifold3.ContactSanity Set

open scoped Manifold ContDiff

noncomputable section

namespace StatementNotions

/-- The page over `-1` of the disc open book is an open hemisphere. -/
theorem pageAngle_eq_neg_one_iff (x : S3) :
    pageAngle x = -1 ↔ (x : E4) 2 < 0 ∧ (x : E4) 3 = 0 := by
  rw [Complex.ext_iff]
  simp only [pageAngle, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul,
    one_mul, mul_zero, sub_zero, add_zero, zero_add, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, neg_zero]
  constructor
  · rintro ⟨h2, h3⟩
    have h0 : (x : E4) 3 = 0 := (mul_eq_zero.1 h3).resolve_right fun h => by
      rw [h] at h2
      norm_num at h2
    refine ⟨lt_of_not_ge fun h => ?_, h0⟩
    have := mul_nonneg h (inv_nonneg.2 (Real.sqrt_nonneg ((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2)))
    linarith
  · rintro ⟨h2, h3⟩
    rw [h3]
    refine ⟨?_, zero_mul _⟩
    rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_neg h2, inv_neg, mul_neg,
      mul_inv_cancel₀ h2.ne]

/-- The pages with angle in `[0, π]` and the binding make a closed hemisphere, and so do those with
angle in `[π, 2π]`. -/
theorem pageAngle_im (x : S3) : (0 ≤ (pageAngle x).im ↔ 0 ≤ (x : E4) 3) ∧
    ((pageAngle x).im ≤ 0 ↔ (x : E4) 3 ≤ 0) := by
  have h : (pageAngle x).im = (x : E4) 3 * (Real.sqrt ((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2))⁻¹ := by
    simp [pageAngle]
  rcases eq_or_ne ((x : E4) 3) 0 with h0 | h0
  · rw [h, h0]
    simp
  · have hp : 0 < (Real.sqrt ((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2))⁻¹ := by positivity
    rw [h]
    refine ⟨mul_nonneg_iff_of_pos_right hp, ?_⟩
    rw [← neg_nonneg, ← neg_mul, mul_nonneg_iff_of_pos_right hp, neg_nonneg]

/-- The isometry `(y₀, y₁, y₂, y₃) ↦ (y₂, y₃, y₀, -y₁)` as a linear map. -/
def discMirrorLinear : E4 →ₗ[ℝ] E4 where
  toFun y := !₂[y 2, y 3, y 0, -y 1]
  map_add' y z := by
    ext i
    fin_cases i <;> simp
    ring
  map_smul' r y := by
    ext i
    fin_cases i <;> simp

/-- The isometry `(y₀, y₁, y₂, y₃) ↦ (y₂, y₃, y₀, -y₁)`. -/
def discMirror : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometry.toLinearIsometryEquiv ⟨discMirrorLinear, fun y => by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [discMirrorLinear, Fin.sum_univ_four, sq_abs]
    ring⟩ rfl

/-- The values of the isometry. -/
theorem discMirror_apply (y : E4) : discMirror y = !₂[y 2, y 3, y 0, -y 1] := rfl

/-- The isometry reverses orientation. -/
theorem det_discMirror : LinearMap.det (discMirror.toLinearEquiv : E4 →ₗ[ℝ] E4) = -1 := by
  have e := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det_comp
    (discMirror.toLinearEquiv : E4 →ₗ[ℝ] E4) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  rw [Module.Basis.det_self, mul_one] at e
  rw [← e, show ((discMirror.toLinearEquiv : E4 →ₗ[ℝ] E4) ∘
      ⇑(EuclideanSpace.basisFun (Fin 4) ℝ).toBasis) =
    ![discMirror (EuclideanSpace.single 0 1), discMirror (EuclideanSpace.single 1 1),
      discMirror (EuclideanSpace.single 2 1), discMirror (EuclideanSpace.single 3 1)] from by
    funext i; fin_cases i <;> simp, Manifold3.det_basisFun_fin_four]
  simp [discMirror_apply]

/-- The three-sphere with the point `(0, 0, -1, 0)` of the page over `-1`. -/
def discSphere : BasedThreeManifold :=
  { StabilisationExample.baseSphere with
    basepoint := (⟨!₂[0, 0, -1, 0], by simp [EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩ : S3) }

/-- The isometry as a diffeomorphism from the based sphere to the one with the opposite
orientation. -/
def discDiffeomorphism : BasedDiffeomorphism StabilisationExample.baseSphere
    (reversedBased discSphere.orientation discSphere.basepoint) :=
  haveI := Manifold.fact_finrank_euclideanSpace_succ 3
  let e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 :=
    { toEquiv := Manifold.sphereEquiv discMirror
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  { toDiffeomorph := e
    preserves := by
      have : ConnectedSpace S3 := StabilisationExample.baseSphere.connectedSpace
      refine (Manifold.Orientation.preserves_or_neg_of_diffeomorph (M := S3) (M' := S3)
        (Manifold.sphereOrientation 3) (Manifold.sphereOrientation 3) e).resolve_left fun h => ?_
      have := (Manifold.preserves_sphereEquiv_iff 3 discMirror).1 h
      rw [det_discMirror] at this
      linarith
    map_basepoint := by
      refine Subtype.ext ?_
      show discMirror (SphereDiagram.embed ((0 : ℂ) : OnePoint ℂ)).1 = !₂[0, 0, -1, 0]
      rw [SphereDiagram.embed_zero, SphereDiagram.coe_wPt, discMirror_apply]
      ext i
      fin_cases i <;> simp }

/-- The last two coordinates vanish on the great circle. -/
theorem coord_of_mem_greatCircle {q : S3} (hq : q ∈ ⋃ i, range (Knot.SphereTube.greatCircle i)) :
    (q : E4) 2 = 0 ∧ (q : E4) 3 = 0 := by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hq
  constructor
  · show Knot.SphereTube.tubeFun 0 (t, 0) 2 = 0
    simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist]
  · show Knot.SphereTube.tubeFun 0 (t, 0) 3 = 0
    simp [Knot.SphereTube.tubeFun, Knot.SphereTube.rho, Knot.SphereTube.twist]

/-- The open hemisphere `y₂ < 0` of the sphere `y₃ = 0` is a disc. -/
theorem nonempty_hemisphere_homeomorph :
    Nonempty (↥{q : S3 | (q : E4) 2 < 0 ∧ (q : E4) 3 = 0} ≃ₜ Metric.ball (0 : ℂ) 1) := by
  have hsq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hc : ∀ j : Fin 4, Continuous fun q : S3 => (q : E4) j := fun j =>
    (EuclideanSpace.proj j : E4 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hz : ∀ z : Metric.ball (0 : ℂ) 1, 0 < 1 - ‖z.1‖ ^ 2 := fun z => by
    have := mem_ball_zero_iff.1 z.2
    nlinarith [norm_nonneg z.1]
  refine ⟨{ toFun := fun q => ⟨⟨(q.1 : E4) 0, (q.1 : E4) 1⟩, ?_⟩
            invFun := fun z => ⟨⟨!₂[z.1.re, z.1.im, -√(1 - ‖z.1‖ ^ 2), 0], ?_⟩, ?_, ?_⟩
            left_inv := fun q => Subtype.ext (Subtype.ext ?_)
            right_inv := fun z => Subtype.ext (Complex.ext ?_ ?_)
            continuous_toFun := ?_
            continuous_invFun := ?_ }⟩
  · have h := Manifold.sum_sq_of_mem_sphere_fin_four q.1
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), hsq]
    have := q.2.1
    simp only
    nlinarith [sq_nonneg ((q.1 : E4) 3)]
  · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    simp [Real.sq_sqrt (hz z).le]
    linarith [hsq z.1]
  · simpa using Real.sqrt_pos.2 (hz z)
  · simp
  · have h := Manifold.sum_sq_of_mem_sphere_fin_four q.1
    have h2 := q.2.1
    have h3 := q.2.2
    have : √(1 - ‖(⟨(q.1 : E4) 0, (q.1 : E4) 1⟩ : ℂ)‖ ^ 2) = -(q.1 : E4) 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by
        rw [hsq]
        simp only
        nlinarith [sq_nonneg ((q.1 : E4) 2)]) (by linarith), hsq]
      simp only
      rw [h3] at h
      linarith
    ext i
    fin_cases i <;> simp [this, h3]
  · simp
  · simp
  · exact (Complex.equivRealProdCLM.symm.continuous.comp (((hc 0).comp
      continuous_subtype_val).prodMk ((hc 1).comp continuous_subtype_val))).subtype_mk _
  · refine .subtype_mk (.subtype_mk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_)) _) _
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtype_val
    · exact Complex.continuous_im.comp continuous_subtype_val
    · exact (Real.continuous_sqrt.comp (continuous_const.sub
        ((continuous_norm.comp continuous_subtype_val).pow 2))).neg
    · exact continuous_const

/-- The isometry carries a set given by the second coordinate to one given by the fourth. -/
theorem discMirror_image (P : ℝ → Prop) : Manifold.sphereEquiv discMirror '' {y | P ((y : E4) 1)} =
    {q : S3 | P (-(q : E4) 3)} := by
  refine Set.ext fun q => ⟨?_, fun hq => ⟨(Manifold.sphereEquiv discMirror).symm q, ?_,
    (Manifold.sphereEquiv discMirror).apply_symm_apply q⟩⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [discMirror_apply] using hy
  · have h := congrArg (fun q : S3 => -(q : E4) 3)
      ((Manifold.sphereEquiv discMirror).apply_symm_apply q)
    simp only [Manifold.coe_sphereEquiv, discMirror_apply] at h
    have h' : ((Manifold.sphereEquiv discMirror).symm q : E4) 1 = -(q : E4) 3 := by simpa using h
    exact (congrArg P h').mpr hq

/-- **The diagram of genus zero is a contact diagram** of the structures that the disc open book
supports. -/
theorem isContactDiagram_disc {α : (x : S3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h : Manifold3.IsSupportingOpenBook (Manifold.sphereOrientation 3) α
      Knot.SphereTube.greatCircle pageAngle)
    (x : (carriedDiagram discDiffeomorphism StabilisationExample.base).Generator) :
    IsContactDiagram discSphere.orientation α
      (carriedDiagram discDiffeomorphism StabilisationExample.base) x := by
  have hb : ∀ q : S3, ((q ∈ ⋃ i, range (Knot.SphereTube.greatCircle i)) ∨ 0 ≤ (pageAngle q).im ↔
      0 ≤ (q : E4) 3) ∧ ((q ∈ ⋃ i, range (Knot.SphereTube.greatCircle i)) ∨
        (pageAngle q).im ≤ 0 ↔ (q : E4) 3 ≤ 0) := fun q =>
    ⟨⟨fun h => h.elim (fun h => (coord_of_mem_greatCircle h).2.ge) (pageAngle_im q).1.1,
        fun h => .inr ((pageAngle_im q).1.2 h)⟩,
      ⟨fun h => h.elim (fun h => (coord_of_mem_greatCircle h).2.le) (pageAngle_im q).2.1,
        fun h => .inr ((pageAngle_im q).2.2 h)⟩⟩
  have hp : ∀ (E : Fin 0 → Set S3) (q : S3), (q : E4) 2 < 0 ∧ (q : E4) 3 = 0 →
      q ∈ ({q | pageAngle q = -1} \ ⋃ i, range (Knot.SphereTube.greatCircle i)) \
        ⋃ i, E i := fun E q h =>
    ⟨⟨(pageAngle_eq_neg_one_iff q).2 h, fun hL => h.1.ne (coord_of_mem_greatCircle hL).1⟩,
      fun h => (mem_iUnion.1 h).elim fun i => i.elim0⟩
  obtain ⟨H, -, -, hH, -⟩ := FarFloer.Contact.exists_pageTurn h.2.1.1 h.2.1.2.2.choose_spec.2
  refine ⟨1, Knot.SphereTube.greatCircle, pageAngle, h, ?_, ?_, fun t => (H t).toHomeomorph,
    fun i => i.elim0, fun i => i.elim0, hH, ⟨fun i => i.elim0, fun i => i.elim0, ?_⟩,
    fun i => i.elim0, fun i => i.elim0, ?_, fun i => i.elim0,
    (SphereDiagram.subsingleton_symmetricProduct _).elim _ _⟩
  · have e : Manifold3.UnknotDiagram.upper = {y : S3 | (y : E4) 1 ≤ 0} :=
      Set.ext Manifold3.UnknotDiagram.mem_upper_iff
    refine ((congrArg (Manifold.sphereEquiv discMirror '' ·) e).trans
      (discMirror_image (· ≤ 0))).trans (Set.ext fun q => ?_)
    exact (neg_nonpos (a := (q : E4) 3)).trans (hb q).1.symm
  · have e : Manifold3.UnknotDiagram.lower = {y : S3 | 0 ≤ (y : E4) 1} :=
      Set.ext Manifold3.UnknotDiagram.mem_lower_iff
    refine ((congrArg (Manifold.sphereEquiv discMirror '' ·) e).trans
      (discMirror_image (0 ≤ ·))).trans (Set.ext fun q => ?_)
    exact (neg_nonneg (a := (q : E4) 3)).trans (hb q).2.symm
  · exact nonempty_hemisphere_homeomorph.map ((Homeomorph.setCongr (Set.ext fun q =>
      ⟨fun h => (pageAngle_eq_neg_one_iff q).1 h.1.1, hp _ q⟩)).trans ·)
  · exact Eq.subst (motive := (· ∈ _)) discDiffeomorphism.map_basepoint.symm
      (hp _ discSphere.basepoint ⟨by simp [discSphere], by simp [discSphere]⟩)

end StatementNotions

end
