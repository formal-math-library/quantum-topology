import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Two punctured spaces glued to a punctured space

The maps `x ↦ e^‖x‖ x / ‖x‖` and `x ↦ e^(1-‖x‖) ρ x / ‖x‖`, with `ρ` a reflection, send the
punctured space onto the outside of the unit ball and onto the punctured ball of radius `e`,
preserving orientation, and identify the punctured unit balls by reversing the radius.
-/

noncomputable section

namespace Canon.PuncturedSum

open Set Metric Topology Module TopologicalSpace
open scoped Manifold ContDiff RealInnerProductSpace

variable (n : ℕ)

/-- The space that is punctured. -/
abbrev V : Type := EuclideanSpace ℝ (Fin (n + 1))

/-- The standard frame is positive. -/
theorem isPositiveFrame_single (m : ℕ) (p : EuclideanSpace ℝ (Fin m)) :
    IsPositiveFrame ((standardOrientation m).orient p)
      fun i => EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) := by
  have h := isPositiveFrame_orientation_self ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm))
  convert h using 1
  · rfl
  · funext i
    simp

theorem differential_linear {m : ℕ} (L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (v : EuclideanSpace ℝ (Fin m)) : differential (𝓡 m) (𝓡 m) L v = L := by
  show mfderiv (𝓡 m) (𝓡 m) L v = L
  rw [mfderiv_eq_fderiv]
  exact L.fderiv

/-- The reflection in the first coordinate. -/
def reflect : (V n) ≃ₗᵢ[ℝ] (V n) :=
  (ℝ ∙ (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)))ᗮ.reflection

theorem det_reflect : LinearMap.det (reflect n).toLinearEquiv.toLinearMap = -1 := by
  have hv : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ≠ 0 := by simp
  rw [reflect, Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton hv]
  norm_num

/-- An isometry of negative determinant carries the standard frame to frames positive for the
opposite orientation. -/
theorem isPositiveFrame_differential_of_det_neg (e : (V n) ≃ₗᵢ[ℝ] (V n))
    (he : LinearMap.det e.toLinearEquiv.toLinearMap < 0) (v : V n) :
    IsPositiveFrame ((-standardOrientation (n + 1)).orient (e v)) fun j =>
      differential (𝓡 (n + 1)) (𝓡 (n + 1)) e v
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin j) (1 : ℝ)) := by
  have hd : differential (𝓡 (n + 1)) (𝓡 (n + 1)) e v =
      (e.toContinuousLinearEquiv : (V n) →L[ℝ] (V n)) :=
    differential_linear (e.toContinuousLinearEquiv : (V n) →L[ℝ] (V n)) v
  rw [hd]
  obtain ⟨_, h⟩ := (preservesOrientation_or_neg (A := e.toLinearEquiv.toLinearMap)
    e.toLinearEquiv.bijective (euclideanOrientation (n + 1))
    (euclideanOrientation (n + 1))).resolve_left
      (fun h => he.not_gt ((preservesOrientation_self_iff_det_pos _ _).1 h))
  exact (h _).1 (isPositiveFrame_single (n + 1) v)

/-- The punctured space. -/
def punctured : Opens (V n) := ⟨{0}ᶜ, isOpen_compl_singleton⟩

/-- The map `x ↦ g ‖x‖ • x`. -/
def radial (g : ℝ → ℝ) (x : (V n)) : (V n) := g ‖x‖ • x

theorem hasFDerivAt_radial {g : ℝ → ℝ} {g' : ℝ} {x : (V n)} (hx : x ≠ 0)
    (hg : HasDerivAt g g' ‖x‖) :
    HasFDerivAt (radial n g)
      (g ‖x‖ • ContinuousLinearMap.id ℝ (V n) +
        (g' • (‖x‖⁻¹ • innerSL ℝ x)).smulRight x) x := by
  have h1 : HasFDerivAt (fun y : (V n) => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (by simpa using hx)
    have e : (1 / (2 * Real.sqrt (‖x‖ ^ 2))) • 2 • innerSL ℝ x = ‖x‖⁻¹ • innerSL ℝ x := by
      ext v
      simp [Real.sqrt_sq (norm_nonneg x)]
      ring
    rw [e] at h
    exact h.congr_of_eventuallyEq (.of_forall fun y => (Real.sqrt_sq (norm_nonneg y)).symm)
  exact (hg.comp_hasFDerivAt x h1).smul (hasFDerivAt_id x)

theorem det_radial {g : ℝ → ℝ} {g' : ℝ} {x : (V n)} (hx : x ≠ 0) (hg : g ‖x‖ ≠ 0) :
    LinearMap.det (g ‖x‖ • ContinuousLinearMap.id ℝ (V n) +
        (g' • (‖x‖⁻¹ • innerSL ℝ x)).smulRight x).toLinearMap =
      g ‖x‖ ^ n * (g ‖x‖ + g' * ‖x‖) := by
  have key : (g ‖x‖ • ContinuousLinearMap.id ℝ (V n) +
      (g' • (‖x‖⁻¹ • innerSL ℝ x)).smulRight x).toLinearMap =
      g ‖x‖ • LinearMap.transvection
        ((g ‖x‖)⁻¹ • (g' • (‖x‖⁻¹ • innerSL ℝ x)).toLinearMap) x := by
    ext v
    simp [LinearMap.transvection.apply, smul_smul, smul_add]
    left
    field_simp
  rw [key, LinearMap.det_smul, LinearMap.transvection.det, finrank_euclideanSpace_fin, pow_succ]
  simp only [LinearMap.smul_apply, ContinuousLinearMap.coe_coe, FunLike.coe_smul, Pi.smul_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp

/-- The first map of the example: `x ↦ e^‖x‖ x / ‖x‖`, onto the outside of the unit ball. -/
def outer (x : (V n)) : punctured n :=
  if h : x = 0 then ⟨EuclideanSpace.single 0 1, by simp [punctured]⟩
  else ⟨radial n (fun r => Real.exp r / r) x, by simp [punctured, radial, h, Real.exp_ne_zero]⟩

/-- The second map of the example: `x ↦ e^(1-‖x‖) ρ x / ‖x‖`, onto the inside of the ball of
radius `e`. -/
def inner' (x : (V n)) : punctured n :=
  if h : x = 0 then ⟨EuclideanSpace.single 0 1, by simp [punctured]⟩
  else ⟨reflect n (radial n (fun r => Real.exp (1 - r) / r) x),
    by simp [punctured, radial, h, Real.exp_ne_zero]⟩

theorem coe_outer {x : (V n)} (hx : x ≠ 0) :
    (outer n x : (V n)) = (Real.exp ‖x‖ / ‖x‖) • x := by
  simp [outer, hx, radial]

theorem coe_inner' {x : (V n)} (hx : x ≠ 0) :
    (inner' n x : (V n)) = (Real.exp (1 - ‖x‖) / ‖x‖) • reflect n x := by
  simp [inner', hx, radial]

theorem norm_outer {x : (V n)} (hx : x ≠ 0) : ‖(outer n x : (V n))‖ = Real.exp ‖x‖ := by
  have : (‖x‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hx
  rw [coe_outer n hx, norm_smul, Real.norm_of_nonneg (by positivity)]
  field_simp

theorem norm_inner' {x : (V n)} (hx : x ≠ 0) : ‖(inner' n x : (V n))‖ = Real.exp (1 - ‖x‖) := by
  have : (‖x‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hx
  rw [coe_inner' n hx, norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]
  field_simp

theorem contMDiffAt_radial {g : ℝ → ℝ} {x : (V n)} (hx : x ≠ 0) (hg : ContDiffAt ℝ ∞ g ‖x‖) :
    ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (radial n g) x :=
  ((hg.comp x (contDiffAt_norm ℝ hx)).smul contDiffAt_id).contMDiffAt

theorem coe_outer_eventuallyEq {x : (V n)} (hx : x ≠ 0) :
    Subtype.val ∘ outer n =ᶠ[𝓝 x] radial n fun r => Real.exp r / r := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  simp [outer, (hy : y ≠ 0)]

theorem coe_inner'_eventuallyEq {x : (V n)} (hx : x ≠ 0) :
    Subtype.val ∘ inner' n =ᶠ[𝓝 x]
      reflect n ∘ radial n fun r => Real.exp (1 - r) / r := by
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  simp [inner', (hy : y ≠ 0)]

theorem contMDiffAt_outer {x : (V n)} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (outer n) x :=
  (ContMDiffAt.subtypeVal_comp_iff _ _ x).1 ((contMDiffAt_radial n hx
    ((Real.contDiff_exp.contDiffAt).div contDiffAt_id (norm_ne_zero_iff.2 hx))
      ).congr_of_eventuallyEq
      (coe_outer_eventuallyEq n hx))

theorem contMDiffAt_inner' {x : (V n)} (hx : x ≠ 0) :
    ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (inner' n) x :=
  (ContMDiffAt.subtypeVal_comp_iff _ _ x).1
    (((reflect n).toContinuousLinearEquiv.toDiffeomorph.contMDiff.contMDiffAt.comp x
      (contMDiffAt_radial n hx
        ((Real.contDiff_exp.contDiffAt.comp _ (contDiffAt_const.sub contDiffAt_id)).div
          contDiffAt_id (norm_ne_zero_iff.2 hx)))).congr_of_eventuallyEq
      (coe_inner'_eventuallyEq n hx))

/-- A lift to the punctured space preserves orientation where the map itself does. -/
theorem preserves_lift {f : (V n) → punctured n} {h : (V n) → (V n)} {x : (V n)}
    (he : Subtype.val ∘ f =ᶠ[𝓝 x] h)
    (hf : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ f x)
    (hh : PreservesOrientationAt (standardOrientation (n + 1)) (standardOrientation (n + 1)) h x) :
    PreservesOrientationAt (standardOrientation (n + 1))
      ((standardOrientation (n + 1)).restrict (punctured n)) f x :=
  PreservesOrientationAt.of_comp_left (o'' := standardOrientation (n + 1))
    (g := (Subtype.val : punctured n → (V n)))
    ((standardOrientation (n + 1)).isOrientationPreserving_restrict (punctured n) (f x))
    (hh.congr he) (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    (hf.mdifferentiableAt (by simp))

theorem preservesOrientationAt_of_hasFDerivAt {h : (V n) → (V n)} {L : (V n) →L[ℝ] (V n)}
    {x : (V n)}
    (hL : HasFDerivAt h L x) (hdet : 0 < LinearMap.det L.toLinearMap) :
    PreservesOrientationAt (standardOrientation (n + 1)) (standardOrientation (n + 1)) h x := by
  have e : differential (𝓡 (n + 1)) (𝓡 (n + 1)) h x = L := hL.hasMFDerivAt.mfderiv
  unfold PreservesOrientationAt
  rw [e]
  exact (preservesOrientation_self_iff_det_pos _ _).2 hdet

theorem preserves_outer {x : (V n)} (hx : x ≠ 0) :
    PreservesOrientationAt (standardOrientation (n + 1))
      ((standardOrientation (n + 1)).restrict (punctured n)) (outer n) x := by
  have hr : (‖x‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hx
  refine preserves_lift n (coe_outer_eventuallyEq n hx) (contMDiffAt_outer n hx) ?_
  have hg : HasDerivAt (fun r => Real.exp r / r)
      ((Real.exp ‖x‖ * ‖x‖ - Real.exp ‖x‖ * 1) / ‖x‖ ^ 2) ‖x‖ :=
    (Real.hasDerivAt_exp ‖x‖).div (hasDerivAt_id ‖x‖) hr
  refine preservesOrientationAt_of_hasFDerivAt n (hasFDerivAt_radial n hx hg) ?_
  rw [det_radial n (g := fun r => Real.exp r / r) hx (by positivity)]
  have e : Real.exp ‖x‖ / ‖x‖ + (Real.exp ‖x‖ * ‖x‖ - Real.exp ‖x‖ * 1) / ‖x‖ ^ 2 * ‖x‖ =
      Real.exp ‖x‖ := by field_simp; ring
  simp only [e]
  positivity

theorem preserves_inner' {x : (V n)} (hx : x ≠ 0) :
    PreservesOrientationAt (standardOrientation (n + 1))
      ((standardOrientation (n + 1)).restrict (punctured n)) (inner' n) x := by
  have hr : (‖x‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hx
  refine preserves_lift n (coe_inner'_eventuallyEq n hx) (contMDiffAt_inner' n hx) ?_
  have hg : HasDerivAt (fun r => Real.exp (1 - r) / r)
      ((Real.exp (1 - ‖x‖) * -1 * ‖x‖ - Real.exp (1 - ‖x‖) * 1) / ‖x‖ ^ 2) ‖x‖ :=
    (((hasDerivAt_id ‖x‖).const_sub 1).exp).div (hasDerivAt_id ‖x‖) hr
  refine preservesOrientationAt_of_hasFDerivAt n
    ((((reflect n).toContinuousLinearEquiv : (V n) →L[ℝ] (V n)).hasFDerivAt).comp x
      (hasFDerivAt_radial n hx hg)) ?_
  have hd := det_radial n (g := fun r => Real.exp (1 - r) / r)
    (g' := (Real.exp (1 - ‖x‖) * -1 * ‖x‖ - Real.exp (1 - ‖x‖) * 1) / ‖x‖ ^ 2) hx (by positivity)
  rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  erw [hd, det_reflect]
  have e : Real.exp (1 - ‖x‖) / ‖x‖ + (Real.exp (1 - ‖x‖) * -1 * ‖x‖ - Real.exp (1 - ‖x‖) * 1) /
      ‖x‖ ^ 2 * ‖x‖ = -Real.exp (1 - ‖x‖) := by field_simp; ring
  rw [e, mul_neg, neg_one_mul, neg_neg]
  positivity

theorem injOn_outer : InjOn (outer n) ({0} : Set (V n))ᶜ := fun x hx y hy h => by
  simp only [mem_compl_iff, mem_singleton_iff] at hx hy
  have h' : ‖(outer n x : (V n))‖ = ‖(outer n y : (V n))‖ := by rw [h]
  rw [norm_outer n hx, norm_outer n hy, Real.exp_eq_exp] at h'
  have h'' := congrArg Subtype.val h
  rw [coe_outer n hx, coe_outer n hy, h'] at h''
  exact smul_right_injective (V n) (by positivity) h''

theorem injOn_inner' : InjOn (inner' n) ({0} : Set (V n))ᶜ := fun x hx y hy h => by
  simp only [mem_compl_iff, mem_singleton_iff] at hx hy
  have h' : ‖(inner' n x : (V n))‖ = ‖(inner' n y : (V n))‖ := by rw [h]
  rw [norm_inner' n hx, norm_inner' n hy, Real.exp_eq_exp, sub_right_inj] at h'
  have h'' := congrArg Subtype.val h
  rw [coe_inner' n hx, coe_inner' n hy, h'] at h''
  exact (reflect n).injective (smul_right_injective (V n) (by positivity) h'')

theorem union_image_eq_univ :
    outer n '' ({0} : Set (V n))ᶜ ∪ inner' n '' ({0} : Set (V n))ᶜ = univ := by
  rw [eq_univ_iff_forall]
  rintro ⟨y, hy⟩
  simp only [punctured, Opens.mem_mk, mem_compl_iff, mem_singleton_iff] at hy
  have hr : 0 < ‖y‖ := norm_pos_iff.2 hy
  by_cases h1 : 1 < ‖y‖
  · left
    have hl : 0 < Real.log ‖y‖ := Real.log_pos h1
    have hne : (Real.log ‖y‖ / ‖y‖) • y ≠ 0 := smul_ne_zero (by positivity) hy
    refine ⟨(Real.log ‖y‖ / ‖y‖) • y, by simpa using hne, Subtype.ext ?_⟩
    rw [coe_outer n hne, norm_smul, Real.norm_of_nonneg (by positivity), smul_smul,
      div_mul_cancel₀ _ hr.ne', Real.exp_log hr]
    rw [show ‖y‖ / Real.log ‖y‖ * (Real.log ‖y‖ / ‖y‖) = 1 by field_simp, one_smul]
  · right
    have hl : 0 < 1 - Real.log ‖y‖ := by
      have := Real.log_nonpos hr.le (not_lt.1 h1); linarith
    have hne : ((1 - Real.log ‖y‖) / ‖y‖) • reflect n y ≠ 0 :=
      smul_ne_zero (by positivity) (by simpa using hy)
    refine ⟨((1 - Real.log ‖y‖) / ‖y‖) • reflect n y, by simpa using hne, Subtype.ext ?_⟩
    rw [coe_inner' n hne, norm_smul, Real.norm_of_nonneg (by positivity),
      LinearIsometryEquiv.norm_map, div_mul_cancel₀ _ hr.ne', sub_sub_cancel, Real.exp_log hr,
      map_smul, reflect, Submodule.reflection_reflection, smul_smul]
    rw [show ‖y‖ / (1 - Real.log ‖y‖) * ((1 - Real.log ‖y‖) / ‖y‖) = 1 by field_simp, one_smul]

/-- The two maps agree exactly where the punctured unit balls are identified. -/
theorem outer_eq_inner'_iff {p q : V n} (hp : p ≠ 0) (hq : q ≠ 0) :
    outer n p = inner' n q ↔ ∃ u ∈ sphere (0 : V n) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      p = t • u ∧ q = reflect n ((1 - t) • u) := by
  simp only [ne_eq] at hp hq
  have hp' : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hq' : 0 < ‖q‖ := norm_pos_iff.2 hq
  constructor
  · intro h
    have hn : ‖(outer n p : (V n))‖ = ‖(inner' n q : (V n))‖ := by rw [h]
    rw [norm_outer n hp, norm_inner' n hq, Real.exp_eq_exp] at hn
    have h' := congrArg Subtype.val h
    rw [coe_outer n hp, coe_inner' n hq, ← hn] at h'
    refine ⟨‖p‖⁻¹ • p, by simp [norm_smul, hp'.ne'], ‖p‖, ⟨hp', by linarith⟩, ?_, ?_⟩
    · simp [smul_smul, hp'.ne']
    · have h2 : ‖p‖⁻¹ • p = ‖q‖⁻¹ • reflect n q := by
        have := congrArg ((Real.exp ‖p‖)⁻¹ • ·) h'
        simpa [smul_smul, div_eq_mul_inv, ← mul_assoc, Real.exp_ne_zero] using this
      rw [h2, hn, sub_sub_cancel, smul_smul, mul_inv_cancel₀ hq'.ne', one_smul, reflect,
        Submodule.reflection_reflection]
  · rintro ⟨u, hu, t, ⟨ht0, ht1⟩, rfl, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hu
    have ht2 : 0 < 1 - t := by linarith
    apply Subtype.ext
    rw [coe_outer n hp, coe_inner' n hq, LinearIsometryEquiv.norm_map]
    simp only [norm_smul, hu, mul_one, Real.norm_of_nonneg ht0.le,
      Real.norm_of_nonneg ht2.le, sub_sub_cancel, map_smul, reflect,
      Submodule.reflection_reflection, smul_smul, div_mul_cancel₀ _ ht0.ne',
      div_mul_cancel₀ _ ht2.ne']

section OnOpens

variable {n} {U W : Opens (V n)}

theorem contMDiff_outer_val (hU : ∀ x ∈ U, x ≠ 0) :
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ fun x : U => outer n x := fun x =>
  (contMDiffAt_outer n (hU x x.2)).comp x contMDiff_subtype_val.contMDiffAt

theorem contMDiff_inner'_val (hU : ∀ x ∈ U, x ≠ 0) :
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ fun x : U => inner' n x := fun x =>
  (contMDiffAt_inner' n (hU x x.2)).comp x contMDiff_subtype_val.contMDiffAt

theorem injective_outer_val (hU : ∀ x ∈ U, x ≠ 0) :
    Function.Injective fun x : U => outer n x := fun x y h =>
  Subtype.ext (injOn_outer n (hU x x.2) (hU y y.2) h)

theorem injective_inner'_val (hU : ∀ x ∈ U, x ≠ 0) :
    Function.Injective fun x : U => inner' n x := fun x y h =>
  Subtype.ext (injOn_inner' n (hU x x.2) (hU y y.2) h)

theorem preserves_outer_val (hU : ∀ x ∈ U, x ≠ 0) :
    IsOrientationPreserving ((standardOrientation (n + 1)).restrict U)
      ((standardOrientation (n + 1)).restrict (punctured n)) fun x : U => outer n x := fun x =>
  PreservesOrientationAt.comp (f := (Subtype.val : U → V n)) (g := outer n)
    (preserves_outer n (hU x x.2))
    ((standardOrientation (n + 1)).isOrientationPreserving_restrict U x)
    ((contMDiffAt_outer n (hU x x.2)).mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))

theorem preserves_inner'_val (hU : ∀ x ∈ U, x ≠ 0) :
    IsOrientationPreserving ((standardOrientation (n + 1)).restrict U)
      ((standardOrientation (n + 1)).restrict (punctured n)) fun x : U => inner' n x := fun x =>
  PreservesOrientationAt.comp (f := (Subtype.val : U → V n)) (g := inner' n)
    (preserves_inner' n (hU x x.2))
    ((standardOrientation (n + 1)).isOrientationPreserving_restrict U x)
    ((contMDiffAt_inner' n (hU x x.2)).mdifferentiableAt (by simp))
    (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))

theorem union_range_eq_univ (hU : ∀ x, x ≠ 0 → x ∈ U) (hW : ∀ x, x ≠ 0 → x ∈ W) :
    (range fun x : U => outer n x) ∪ (range fun x : W => inner' n x) = univ := by
  refine eq_univ_of_forall fun y => ?_
  rcases (union_image_eq_univ n).ge (mem_univ y) with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
  exacts [.inl ⟨⟨x, hU x hx⟩, rfl⟩, .inr ⟨⟨x, hW x hx⟩, rfl⟩]

end OnOpens

end Canon.PuncturedSum
