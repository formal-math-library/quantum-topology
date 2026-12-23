/-
A twisted band in the three-sphere does not lie on the page of the Hopf book of the other hand.
-/
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.TwistedAnnulusLinking
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.Manifold3.NegativeHopfBook

/-!
# Hopf bands and Hopf annuli

The core and an edge of a band with one full twist in three-space have linking number `-1` or `1`,
according to the hand of the twist, also after an orientation-preserving embedding into the
three-sphere, by the disc theorem.  Two homotopic disjoint closed curves on the annular page of a
Hopf book have linking number a square or the opposite of one, according to the hand of the book.
So the band lies on the page of a Hopf book of its own hand only.

* `Manifold3.HopfBand.band`: the two bands.
* `Manifold3.HopfBand.not_forall_band_mem_negHopf`, `Manifold3.HopfBand.not_forall_band_mem_hopf`:
  the bands do not lie on the annuli of the other hand.
-/

open scoped Manifold ContDiff
open Set Metric Real

noncomputable section

namespace Manifold3.HopfBand

open SphereBook

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The band with one full twist of the hand `e` about the unit circle of the plane `y = 0`. -/
def band (e : ℤˣ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (1 + sin p.2 * cos p.1)⁻¹ •
    !₂[cos p.2 * cos p.1, (e : ℤ) * (sin p.2 * sin p.1), cos p.2 * sin p.1]

/-- The denominator of the band is positive on its width. -/
theorem den_pos {φ τ : ℝ} (h : τ ∈ Icc (-(π / 4)) (π / 4)) :
    1 / 4 < 1 + sin τ * cos φ := by
  have h1 : |sin τ| ≤ √2 / 2 := by
    rw [← sin_pi_div_four, abs_le, ← sin_neg]
    constructor <;> refine sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ ?_ <;>
      linarith [h.1, h.2, pi_pos]
  have h2 : |sin τ * cos φ| ≤ √2 / 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one φ)).trans h1
  have h3 : √2 < 3 / 2 := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  linarith [neg_le_of_abs_le h2]

/-- The square of the norm of a point of the band. -/
theorem norm_sq_band (e : ℤˣ) {φ τ : ℝ} (h : τ ∈ Icc (-(π / 4)) (π / 4)) :
    ‖band e (φ, τ)‖ ^ 2 = (1 - sin τ * cos φ) / (1 + sin τ * cos φ) := by
  have hd : 1 + sin τ * cos φ ≠ 0 := by linarith [den_pos (φ := φ) h]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [band, PiLp.smul_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  simp
  field_simp
  have he := Knot.HopfBook.coe_sign_sq e
  rw [he]
  linear_combination (cos τ ^ 2 + sin τ ^ 2) * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq τ

/-- The isometry of four-space that moves the stereographic image of the core to the great
circle. -/
def straightenLinear : E4 →ₗ[ℝ] E4 where
  toFun y := !₂[y 0, y 2, -y 3, -y 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- The isometry as an equivalence. -/
def straighten : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometry.toLinearIsometryEquiv ⟨straightenLinear, fun x => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp [straightenLinear, Fin.sum_univ_four]
    ring⟩ rfl

/-- The isometry has positive determinant. -/
theorem det_straighten_pos : 0 < LinearMap.det (straighten.toLinearEquiv : E4 →ₗ[ℝ] E4) := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (straighten.toLinearEquiv : E4 →ₗ[ℝ] E4) =
      !![1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1; 0, -1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, straighten, straightenLinear]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The band on the sphere after the isometry. -/
theorem straighten_band (e : ℤˣ) {φ τ : ℝ} (h : τ ∈ Icc (-(π / 4)) (π / 4)) :
    straighten (Knot.stereoInv (band e (φ, τ)) : E4) =
      !₂[cos τ * cos φ, cos τ * sin φ, sin τ * cos φ, -((e : ℤ) * (sin τ * sin φ))] := by
  have hd : 1 + sin τ * cos φ ≠ 0 := by linarith [den_pos (φ := φ) h]
  have hn := norm_sq_band e (φ := φ) h
  have hn1 : ‖band e (φ, τ)‖ ^ 2 + 1 = 2 / (1 + sin τ * cos φ) := by
    rw [hn]
    field_simp
    ring
  rw [Knot.stereoInv_apply, hn1, hn]
  ext i
  fin_cases i <;> simp [straighten, straightenLinear, band] <;> field_simp
  ring

/-- The core and an edge of a positively embedded band of the hand `e` have linking number `-e`. -/
theorem exists_link (e : ℤˣ) {Φ : EuclideanSpace ℝ (Fin 3) → S3} (hi : Function.Injective Φ)
    (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) Φ) :
    ∃ L : Knot.Link (𝓡 3) S3 2, (∀ t, L 0 t = Φ (band e (t, 0))) ∧
      (∀ t, L 1 t = Φ (band e (t, π / 4))) ∧ L.sphereLinkingNumber 0 1 = -(e : ℤ) := by
  let Ψ : EuclideanSpace ℝ (Fin 3) → S3 := fun x => move straighten (Knot.stereoInv x)
  have hΨi : Function.Injective Ψ := (move straighten).injective.comp Knot.stereoInv_injective
  have hΨs : ContMDiff (𝓡 3) (𝓡 3) ∞ Ψ :=
    (move straighten).contMDiff.comp Knot.contMDiff_stereoInv
  have hΨo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) Ψ :=
    preserves_sphereDiffeomorph_comp _ det_straighten_pos Knot.preserves_stereoInv
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp))
  obtain ⟨g, hg, hgb⟩ : ∃ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ 3 → g (Φ x) = Ψ x := by
    have hm : ContMDiff (𝓡 3) (𝓡 3) ∞ fun v : EuclideanSpace ℝ (Fin 3) => (3 : ℝ) • v :=
      (contDiff_const_smul (3 : ℝ)).contMDiff
    have hmo : (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3)
        fun v : EuclideanSpace ℝ (Fin 3) => (3 : ℝ) • v := fun v =>
      Manifold.Orientation.preservesAt_ofModel_of_det_pos _ (by
        have h : fderiv ℝ (fun v : EuclideanSpace ℝ (Fin 3) => (3 : ℝ) • v) v =
          (3 : ℝ) • ContinuousLinearMap.id ℝ _ := ((hasFDerivAt_id v).const_smul (3 : ℝ)).fderiv
        rw [h]
        simp [ContinuousLinearMap.det])
    have hl : ∀ {F : EuclideanSpace ℝ (Fin 3) → S3}, ContMDiff (𝓡 3) (𝓡 3) ∞ F →
        (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) F →
        (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3)
          (fun v => F ((3 : ℝ) • v)) := fun hF hFo v =>
      (hFo _).comp (hmo v) ((hF.mdifferentiable (by simp)) _) ((hm.mdifferentiable (by simp)) v)
    have h3 : Function.Injective fun v : EuclideanSpace ℝ (Fin 3) => (3 : ℝ) • v :=
      smul_right_injective _ (by norm_num)
    have : SimplyConnectedSpace S3 := EuclideanSpace.simplyConnectedSpace_sphere (by norm_num)
    obtain ⟨g, hg, -, hgv⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
      (Manifold.sphereOrientation 3) isOpen_univ isPreconnected_univ
      (fun x _ => BoundarylessManifold.isInteriorPoint)
      ((hl hs ho).isLocalDiffeomorph (hs.comp hm)) (hi.comp h3) (hl hs ho) (fun _ => mem_univ _)
      ((hl hΨs hΨo).isLocalDiffeomorph (hΨs.comp hm)) (hΨi.comp h3) (hl hΨs hΨo)
      fun _ => mem_univ _
    refine ⟨g, hg _, fun x hx => ?_⟩
    have h := hgv ((3 : ℝ)⁻¹ • x) (by
      rw [mem_closedBall_zero_iff, norm_smul]
      norm_num
      linarith)
    simpa only [smul_inv_smul₀ (by norm_num : (3 : ℝ) ≠ 0)] using h
  let P := (Knot.SphereTube.tube (-(e : ℤ))).corePair 0
  have hb : ∀ τ ∈ Icc (-(π / 4)) (π / 4), ∀ t, ‖band e (t, τ)‖ ≤ 3 := fun τ hτ t => by
    have hd := den_pos (φ := t) hτ
    have h9 : ‖band e (t, τ)‖ ^ 2 ≤ 3 ^ 2 := by
      rw [norm_sq_band e hτ, div_le_iff₀ (by linarith)]
      linarith
    exact abs_le_of_sq_le_sq' h9 (by norm_num) |>.2
  have h0 : (0 : ℝ) ∈ Icc (-(π / 4)) (π / 4) := ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have h1 : π / 4 ∈ Icc (-(π / 4)) (π / 4) := ⟨by linarith [pi_pos], le_rfl⟩
  have hP : ∀ {x y : S3}, g x = y → g.symm y = x := fun h => (g.toEquiv.symm_apply_eq).2 h.symm
  refine ⟨P.mapDiffeo g.symm, fun t => hP ((hgb _ (hb 0 h0 t)).trans (Subtype.ext ?_)),
    fun t => hP ((hgb _ (hb _ h1 t)).trans (Subtype.ext ?_)), ?_⟩
  · rw [Knot.Tube.corePair_zero]
    refine (straighten_band e h0).trans ?_
    rw [Knot.SphereTube.coe_greatCircle]
    simp
  · rw [Knot.Tube.corePair_one]
    refine (straighten_band e h1).trans (Eq.trans ?_ (Knot.SphereTube.tubeFun_one _ t).symm)
    have h2 : √2 / 2 = (√2)⁻¹ := by
      field_simp
      exact sq_sqrt (by norm_num)
    rcases Int.units_eq_one_or e with rfl | rfl <;> ext i <;> fin_cases i <;> simp [h2]
  · rw [← Knot.Link.sphereLinkingNumber_mapDiffeo _ g hg]
    refine Eq.trans ?_ (Knot.SphereTube.sphereLinkingNumber_corePair_tube (-(e : ℤ)))
    congr 1
    exact Knot.Link.ext fun i t => g.toEquiv.apply_symm_apply _

/-- The isometry of four-space that moves a page of the Hopf book of the hand `-e` to the annulus
about the great circle. -/
def unfoldLinear (e : ℤˣ) : E4 →ₗ[ℝ] E4 where
  toFun y := (√2)⁻¹ • !₂[y 0 + y 2, y 1 + (e : ℤ) * y 3, y 2 - y 0, y 3 - (e : ℤ) * y 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

/-- The isometry as an equivalence. -/
def unfold (e : ℤˣ) : E4 ≃ₗᵢ[ℝ] E4 :=
  LinearIsometry.toLinearIsometryEquiv ⟨unfoldLinear e, fun x => by
    have he := Knot.HopfBook.coe_sign_sq e
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp [unfoldLinear, Fin.sum_univ_four, mul_pow]
    linear_combination (x 1 ^ 2 + x 3 ^ 2) / 2 * he⟩ rfl

/-- The isometry has positive determinant. -/
theorem det_unfold_pos (e : ℤˣ) : 0 < LinearMap.det ((unfold e).toLinearEquiv : E4 →ₗ[ℝ] E4) := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis ((unfold e).toLinearEquiv : E4 →ₗ[ℝ] E4) =
      (√2)⁻¹ • !![1, 0, 1, 0; 0, 1, 0, ((e : ℤ) : ℝ); -1, 0, 1, 0; 0, -((e : ℤ) : ℝ), 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, unfold, unfoldLinear]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h, Matrix.det_smul]
  refine mul_pos (by positivity) ?_
  have he := Knot.HopfBook.coe_sign_sq e
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  nlinarith

/-- On a page of the Hopf book of the hand `-e` the image under the isometry lies on the annulus. -/
theorem exists_tubeFun_eq_unfold (e : ℤˣ) {y : E4} (hy : ‖y‖ = 1)
    (h : y 0 * y 3 = (e : ℤ) * (y 1 * y 2)) (h' : 0 ≤ y 0 * y 2 + (e : ℤ) * (y 1 * y 3)) :
    ∃ θ w : ℝ, Knot.SphereTube.tubeFun e (θ, (w : ℂ)) = unfold e y := by
  have he := Knot.HopfBook.coe_sign_sq e
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.norm_sq_eq] at hy
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] at hy
  set ε : ℝ := ((e : ℤ) : ℝ) with hε
  set r : ℝ := √((y 0 + y 2) ^ 2 + (y 1 + ε * y 3) ^ 2) with hr
  have hpos : 0 < (y 0 + y 2) ^ 2 + (y 1 + ε * y 3) ^ 2 := by nlinarith
  have hr0 : 0 < r := sqrt_pos.2 hpos
  have hr2 : r ^ 2 = (y 0 + y 2) ^ 2 + (y 1 + ε * y 3) ^ 2 := sq_sqrt hpos.le
  obtain ⟨θ, hc, hs⟩ := Knot.HopfBook.exists_cos_sin (a := (y 0 + y 2) / r)
    (b := (y 1 + ε * y 3) / r)
    (by rw [div_pow, div_pow, ← add_div, ← hr2, div_self (by positivity)])
  rw [eq_div_iff hr0.ne'] at hc hs
  have hcs := sin_sq_add_cos_sq θ
  have hperp : (y 3 - ε * y 1) * cos θ = ε * (y 2 - y 0) * sin θ := by
    refine mul_right_cancel₀ hr0.ne' ?_
    rw [mul_assoc, hc, mul_assoc, hs]
    linear_combination 2 * h - (y 2 * y 3 - y 0 * y 3) * he
  set β := (y 2 - y 0) * cos θ + ε * (y 3 - ε * y 1) * sin θ with hβ
  have h2 : y 2 - y 0 = β * cos θ := by
    rw [hβ]
    linear_combination -(y 2 - y 0) * hcs - ε * sin θ * hperp - (y 2 - y 0) * sin θ ^ 2 * he
  have h3 : y 3 - ε * y 1 = ε * β * sin θ := by
    rw [hβ]
    linear_combination cos θ * hperp - (y 3 - ε * y 1) * sin θ ^ 2 * he - (y 3 - ε * y 1) * hcs
  have hβr : β ^ 2 + r ^ 2 = 2 := by
    linear_combination -(y 2 - y 0 + β * cos θ) * h2 - (y 3 - ε * y 1 + ε * β * sin θ) * h3 -
      β ^ 2 * hcs - β ^ 2 * sin θ ^ 2 * he + hr2 + 2 * hy + (y 1 ^ 2 + y 3 ^ 2) * he
  have hrho : (Knot.SphereTube.rho (θ, ((β / r : ℝ) : ℂ)))⁻¹ = (√2)⁻¹ * r := by
    have h : 1 + ‖((β / r : ℝ) : ℂ)‖ ^ 2 = 2 / r ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, ← hβr]
      field_simp
      ring
    rw [Knot.SphereTube.rho, h, sqrt_div zero_le_two, sqrt_sq hr0.le, inv_div, div_eq_inv_mul]
  have htw : Knot.SphereTube.twist e (θ, ((β / r : ℝ) : ℂ)) =
      ⟨β / r * cos θ, ε * (β / r * sin θ)⟩ := by
    rw [Knot.SphereTube.twist, show ((e : ℤ) : ℂ) * (θ : ℂ) * Complex.I =
      ((ε * θ : ℝ) : ℂ) * Complex.I by push_cast [hε]; ring]
    have hcε : cos (ε * θ) = cos θ ∧ sin (ε * θ) = ε * sin θ := by
      rcases Int.units_eq_one_or e with rfl | rfl <;> simp [hε]
    apply Complex.ext
    · rw [Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, hcε.1, mul_comm]
    · rw [Complex.im_mul_ofReal, Complex.exp_ofReal_mul_I_im, hcε.2]
      ring
  refine ⟨θ, β / r, ?_⟩
  rw [Knot.SphereTube.tubeFun, hrho, htw]
  show _ = (√2)⁻¹ • !₂[y 0 + y 2, y 1 + ε * y 3, y 2 - y 0, y 3 - ε * y 1]
  rw [mul_smul, ← hc, ← hs, h2, h3]
  congr 1
  ext i
  fin_cases i <;> simp <;> field_simp

/-- An orientation-preserving embedding of three-space into the three-sphere does not carry the
band of the hand `e` into the page of angle zero of the Hopf book of the hand `-e`, written out in
coordinates. -/
theorem not_forall_band_mem (e : ℤˣ) {Φ : EuclideanSpace ℝ (Fin 3) → S3}
    (hi : Function.Injective Φ) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) Φ) :
    ¬ ∀ φ ∈ Icc (-(π / 4)) (7 * π / 4), ∀ τ ∈ Icc (-(π / 4)) (π / 4), ∀ y : E4,
      y = Φ (band e (φ, τ)) →
        y 0 * y 3 = (e : ℤ) * (y 1 * y 2) ∧ 0 ≤ y 0 * y 2 + (e : ℤ) * (y 1 * y 3) := by
  intro h
  obtain ⟨L, h0, h1, hlk⟩ := exists_link e hi hs ho
  have hτ : ∀ u : ℝ, π / 4 * sin (π / 2 * u) ∈ Icc (-(π / 4)) (π / 4) := fun u => by
    constructor <;> nlinarith [pi_pos, neg_one_le_sin (π / 2 * u), sin_le_one (π / 2 * u)]
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => band e (p.2, π / 4 * sin (π / 2 * p.1)) := by
    refine ContDiff.smul
      (f := fun p : ℝ × ℝ => (1 + sin (π / 4 * sin (π / 2 * p.1)) * cos p.2)⁻¹)
      (ContDiff.inv (by fun_prop) fun p => ?_) ?_
    · linarith [den_pos (φ := p.2) (hτ p.1)]
    · rw [contDiff_euclidean]
      intro i
      fin_cases i <;> simp <;> fun_prop
  have hA : ∀ p : ℝ × ℝ, ∃ θ w : ℝ, Knot.SphereTube.tubeMap e (θ, (w : ℂ)) =
      move (unfold e) (Φ (band e (p.2, π / 4 * sin (π / 2 * p.1)))) := fun p => by
    obtain ⟨φ, hφ, hpφ⟩ := (show Function.Periodic
      (fun φ => band e (φ, π / 4 * sin (π / 2 * p.1))) (2 * π) from fun φ => by
        simp [band]).exists_mem_Ico two_pi_pos p.2 (-(π / 4))
    rw [show band e (p.2, π / 4 * sin (π / 2 * p.1)) = _ from hpφ]
    obtain ⟨h2, h3⟩ := h φ ⟨hφ.1, by linarith [hφ.2]⟩ _ (hτ p.1) _ rfl
    obtain ⟨θ, w, h4⟩ := exists_tubeFun_eq_unfold e (mem_sphere_zero_iff_norm.1 (Subtype.prop _))
      h2 h3
    exact ⟨θ, w, Subtype.ext h4⟩
  obtain ⟨d, hd⟩ := Knot.SphereTube.exists_sphereLinkingNumber_annulus e
    (L := L.mapDiffeo (move (unfold e)))
    ((move (unfold e)).contMDiff.comp (hs.comp hb.contMDiff)) (fun u t => by simp [band]) hA
    (fun t => by simp [h0]) fun t => by simp [h1]
  rw [Knot.Link.sphereLinkingNumber_mapDiffeo _ _
    ((Manifold.preserves_sphereEquiv_iff 3 _).2 (det_unfold_pos e)), hlk] at hd
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp at hd <;> nlinarith [sq_nonneg d]

/-- No orientation-preserving embedding carries the positive Hopf band into the page of angle zero
of the negative Hopf book. -/
theorem not_forall_band_mem_negHopf {Φ : EuclideanSpace ℝ (Fin 3) → S3}
    (hi : Function.Injective Φ) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) Φ) :
    ¬ ∀ φ ∈ Icc (-(π / 4)) (7 * π / 4), ∀ τ ∈ Icc (-(π / 4)) (π / 4),
      (negHopfFun (Φ (band 1 (φ, τ)))).im = 0 ∧ 0 ≤ (negHopfFun (Φ (band 1 (φ, τ)))).re := by
  refine fun h => not_forall_band_mem 1 hi hs ho fun φ hφ τ hτ y hy => ?_
  obtain ⟨h1, h2⟩ := h φ hφ τ hτ
  rw [← hy] at h1 h2
  simp [negHopfFun] at h1 h2
  constructor <;> simp <;> linarith

/-- No orientation-preserving embedding carries the negative Hopf band into the page of angle zero
of the positive Hopf book. -/
theorem not_forall_band_mem_hopf {Φ : EuclideanSpace ℝ (Fin 3) → S3}
    (hi : Function.Injective Φ) (hs : ContMDiff (𝓡 3) (𝓡 3) ∞ Φ)
    (ho : (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) Φ) :
    ¬ ∀ φ ∈ Icc (-(π / 4)) (7 * π / 4), ∀ τ ∈ Icc (-(π / 4)) (π / 4),
      (hopfFun (Φ (band (-1) (φ, τ)))).im = 0 ∧ 0 ≤ (hopfFun (Φ (band (-1) (φ, τ)))).re := by
  refine fun h => not_forall_band_mem (-1) hi hs ho fun φ hφ τ hτ y hy => ?_
  obtain ⟨h1, h2⟩ := h φ hφ τ hτ
  rw [← hy] at h1 h2
  simp [hopfFun] at h1 h2
  constructor <;> simp <;> linarith

end Manifold3.HopfBand
