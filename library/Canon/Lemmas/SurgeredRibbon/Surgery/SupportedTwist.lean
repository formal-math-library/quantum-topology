/-
The surgery on the great circle with framing plus or minus one by a twist that fixes a
neighbourhood of the pole.
-/
import Canon.Lemmas.Export.CGP.SphereGluing.Twist
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A full twist with support

For `ε = ±1` the full twist `-ε` about the great circle exhibits the 3-sphere as the surgery on
the great circle framed `ε` (`Export.SphereGluing.isSurgeryMap_circleTwist`).  It turns the first
complex coordinate by a multiple of the argument of the second.  Turned back where the last real
coordinate is large, it fixes every point above a given height.

## Main results

* `Manifold3.UnknotSurgery.exists_isSurgeryMap_fix`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Knot.SphereTube

noncomputable section

namespace Manifold3.UnknotSurgery

/-- The turn of the first complex coordinate by an angle that depends on the second. -/
def turnFun (η : ℂ → ℝ) (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (η ⟨y 2, y 3⟩) * y 0 - Real.sin (η ⟨y 2, y 3⟩) * y 1,
    Real.sin (η ⟨y 2, y 3⟩) * y 0 + Real.cos (η ⟨y 2, y 3⟩) * y 1, y 2, y 3]

theorem norm_turnFun (η : ℂ → ℝ) (y : EuclideanSpace ℝ (Fin 4)) : ‖turnFun η y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_four]
  simp only [turnFun, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linear_combination (y 0 ^ 2 + y 1 ^ 2) * Real.cos_sq_add_sin_sq (η ⟨y 2, y 3⟩)

theorem turnFun_turnFun (η θ : ℂ → ℝ) (y : EuclideanSpace ℝ (Fin 4)) :
    turnFun η (turnFun θ y) = turnFun (fun w => η w + θ w) y := by
  ext i
  fin_cases i <;> simp [turnFun, Real.cos_add, Real.sin_add] <;> ring

theorem turnFun_of_eq_zero {η : ℂ → ℝ} {y : EuclideanSpace ℝ (Fin 4)} (h : η ⟨y 2, y 3⟩ = 0) :
    turnFun η y = y := by
  ext i
  fin_cases i <;> simp [turnFun, h]

theorem contDiff_turnFun {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) : ContDiff ℝ ∞ (turnFun η) := by
  have hc : ∀ j : Fin 4, ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin 4) => z j :=
    fun j => contDiff_euclidean.1 contDiff_id j
  have hw : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => η ⟨y 2, y 3⟩ :=
    hη.comp (Complex.equivRealProdCLM.symm.contDiff.comp ((hc 2).prodMk (hc 3)))
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
  have hcos := hw.cos
  have hsin := hw.sin
  rw [contDiff_euclidean]
  intro i
  fin_cases i <;>
    simp only [turnFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> fun_prop

/-- The turn of the 3-sphere. -/
def turnMap (η : ℂ → ℝ) (x : S3) : S3 :=
  ⟨turnFun η x, mem_sphere_zero_iff_norm.2 ((norm_turnFun η x).trans (norm_coe_S3 x))⟩

theorem contMDiff_turnMap {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (turnMap η) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiff.codRestrict_sphere
    ((contDiff_turnFun hη).contMDiff.comp (contMDiff_coe_sphere (n := 3))) _

theorem turnMap_turnMap_of_add {η θ : ℂ → ℝ} (h : ∀ w, η w + θ w = 0) (x : S3) :
    turnMap η (turnMap θ x) = x :=
  Subtype.ext ((turnFun_turnFun η θ x).trans (turnFun_of_eq_zero (h _)))

/-- The turn as a diffeomorphism of the 3-sphere. -/
def turnDiffeomorph {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toFun := turnMap η
  invFun := turnMap fun w => -η w
  left_inv := turnMap_turnMap_of_add fun _ => neg_add_cancel _
  right_inv := turnMap_turnMap_of_add fun _ => add_neg_cancel _
  contMDiff_toFun := contMDiff_turnMap hη
  contMDiff_invFun := contMDiff_turnMap hη.neg

theorem coe_turnDiffeomorph {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (x : S3) :
    (turnDiffeomorph hη x : EuclideanSpace ℝ (Fin 4)) = turnFun η x := rfl

/-- A turn that fixes a neighbourhood of the great circle preserves the orientation. -/
theorem preserves_turnDiffeomorph {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (h0 : η =ᶠ[𝓝 0] 0)
    (o : Manifold.Orientation (𝓡 3) S3) : o.Preserves o (turnDiffeomorph hη) := by
  have hrank : (1 : Cardinal) < Module.rank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hpre : IsPreconnected (univ : Set S3) := by
    have := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere hrank (0 : EuclideanSpace ℝ (Fin 4)) 1)
    exact isPreconnected_univ
  let x₀ : S3 := greatCircle 0 0
  refine fun x => Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := (∞ : WithTop ℕ∞)) (by simp) hpre (fun y _ => (turnDiffeomorph hη).isLocalDiffeomorph y)
    (mem_univ x₀) ?_ (mem_univ x)
  refine (o.preservesAt_id x₀).congr_of_eventuallyEq ?_
  have hc : Continuous fun y : S3 => (⟨(y : EuclideanSpace ℝ (Fin 4)) 2,
      (y : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      (((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp continuous_subtype_val).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).continuous.comp continuous_subtype_val))
  have h2 : (⟨(x₀ : EuclideanSpace ℝ (Fin 4)) 2, (x₀ : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ) = 0 := by
    rw [coe_greatCircle]
    rfl
  have h3 := hc.tendsto x₀
  rw [h2] at h3
  filter_upwards [h3.eventually h0] with y hy
  exact (Subtype.ext (turnFun_of_eq_zero hy) : turnDiffeomorph hη y = y).symm

/-- The argument, cut off below a positive height. -/
def cutArg (c : ℝ) (w : ℂ) : ℝ :=
  Real.smoothTransition ((w.im - c / 2) / (c / 2)) * w.arg

theorem cutArg_of_le {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : c ≤ w.im) : cutArg c w = w.arg := by
  rw [cutArg, Real.smoothTransition.one_of_one_le, one_mul]
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem cutArg_of_ge {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : w.im ≤ c / 2) : cutArg c w = 0 := by
  rw [cutArg, Real.smoothTransition.zero_of_nonpos, zero_mul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem contDiff_cutArg {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ (cutArg c) := by
  refine contDiff_iff_contDiffAt.2 fun w => ?_
  by_cases hw : 0 < w.im
  · have hlog : ContDiffAt ℝ ∞ Complex.log w :=
      (Complex.contDiffAt_log (Or.inr hw.ne')).restrict_scalars ℝ
    have harg : ContDiffAt ℝ ∞ Complex.arg w := by
      refine (Complex.imCLM.contDiff.contDiffAt.comp w hlog).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun z => (Complex.log_im z).symm
    exact (Real.smoothTransition.contDiff.contDiffAt.comp w
      (((Complex.imCLM.contDiff.contDiffAt).sub contDiffAt_const).div_const _)).mul harg
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      (show w.im < c / 2 by linarith)] with z hz
    exact cutArg_of_ge hc hz.le

/-- **The surgery on the great circle framed `±1`, with support.** The 3-sphere is the result of
this surgery by a map that fixes every point whose last coordinate is at least `c`. -/
theorem exists_isSurgeryMap_fix {ε : ℤ} (hε : ε = 1 ∨ ε = -1) {c : ℝ} (hc : 0 < c) :
    ∃ φ : S3 → S3, IsSurgeryMap (Manifold.sphereOrientation 3) (tube ε) 0 1
        (Manifold.sphereOrientation 3) φ ∧
      ∀ x : S3, c ≤ (x : EuclideanSpace ℝ (Fin 4)) 3 → φ x = x := by
  have hη : ContDiff ℝ ∞ fun w => ε * cutArg c w := contDiff_const.mul (contDiff_cutArg hc)
  refine ⟨_, (Export.SphereGluing.isSurgeryMap_circleTwist hε).comp_diffeomorph
    (turnDiffeomorph hη) (preserves_turnDiffeomorph hη ?_ _), fun x hx => Subtype.ext ?_⟩
  · filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds
      (show (0 : ℂ).im < c / 2 by simpa using hc)] with z hz
    rw [cutArg_of_ge hc hz.le, mul_zero]
    rfl
  · have h : (Kirby.fullTwistSphere (-ε) x : EuclideanSpace ℝ (Fin 4)) =
        turnFun (fun w => -(ε * w.arg)) x := by
      show Kirby.fullTwist (-ε) x = _
      ext i
      fin_cases i <;> simp [Kirby.fullTwist, turnFun]
    rw [coe_turnDiffeomorph, h, turnFun_turnFun]
    refine turnFun_of_eq_zero ?_
    rw [cutArg_of_le hc hx]
    ring

end Manifold3.UnknotSurgery
