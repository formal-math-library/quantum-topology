/-
Covers of the solid torus by three-space which are radial in the disc.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Coordinates
import Canon.Lemmas.SeibergWitten.SolidTorus.End.Cover
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Radial covers

Let `L` be a smooth function of `S = |z|²` which is constant near the centre and `log (|z| / 2)`
from radius two on.  For a complex `γ` of real part above `-1` the map `z ↦ exp (γ L) z / 2` of
the plane is a diffeomorphism, which on the outside multiplies the logarithm of the radius by
`1 + re γ` and turns by its multiple by `im γ`.  So three-space covers the solid torus
in such a way that the flat coordinates of the end go to any linear coordinates which keep the
direction of the core.

## Main definitions

* `SeibergWitten.SolidTorus.radialLog`: the function `L`.
* `SeibergWitten.SolidTorus.discStretch`: the map of the plane.
* `SeibergWitten.SolidTorus.radialCover`: the cover.

## Main results

* `SeibergWitten.SolidTorus.bijective_discStretch`, `isLocalDiffeomorph_discStretch`: it is a
  diffeomorphism.
* `SeibergWitten.SolidTorus.isSolidTorusCover_radialCover`: the cover is a cover.
* `SeibergWitten.SolidTorus.radialCover_endMap`: its values in the coordinates of the end.
* `SeibergWitten.SolidTorus.IsSolidTorusCover.comp_coreShear`: covers may be sheared.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Real Manifold

noncomputable section

namespace SeibergWitten.SolidTorus

/-- The logarithm of half the radius, smoothed at the centre, as a function of the square of the
radius. -/
def radialLog (S : ℝ) : ℝ :=
  ∫ t in (4 : ℝ)..S, smoothTransition (t - 3) / (2 * t)

theorem contDiff_smoothTransition_div {n : ℕ∞} :
    ContDiff ℝ n fun t : ℝ => smoothTransition (t - 3) / (2 * t) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases lt_or_ge t 3 with ht | ht
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with x (hx : x < 3)
    rw [smoothTransition.zero_of_nonpos (by linarith), zero_div]
  · exact (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt.div
      (contDiffAt_const.mul contDiffAt_id) (by simp; linarith)

theorem hasDerivAt_radialLog (S : ℝ) :
    HasDerivAt radialLog (smoothTransition (S - 3) / (2 * S)) S :=
  ((contDiff_smoothTransition_div (n := 0)).continuous.integral_hasStrictDerivAt 4 S).hasDerivAt

theorem contDiff_radialLog : ContDiff ℝ ∞ radialLog :=
  contDiff_infty_iff_deriv.2 ⟨fun S => (hasDerivAt_radialLog S).differentiableAt, by
    rw [funext fun S => (hasDerivAt_radialLog S).deriv]
    exact contDiff_smoothTransition_div⟩

/-- From radius two on it is the logarithm of half the radius. -/
theorem radialLog_exp {t : ℝ} (ht : log 2 ≤ t) : radialLog (exp (2 * t)) = t - log 2 := by
  have h4 : (4 : ℝ) ≤ exp (2 * t) := by
    calc (4 : ℝ) = exp (log 2) * exp (log 2) := by norm_num [exp_log]
      _ ≤ exp (2 * t) := by rw [← exp_add]; exact exp_le_exp.2 (by linarith)
  rw [radialLog, intervalIntegral.integral_congr (g := fun x => (2 : ℝ)⁻¹ * x⁻¹) fun x hx => ?_,
    intervalIntegral.integral_const_mul, integral_inv_of_pos four_pos (exp_pos _),
    log_div (exp_pos _).ne' four_ne_zero, log_exp, show (4 : ℝ) = 2 * 2 by norm_num,
    log_mul two_ne_zero two_ne_zero]
  · ring
  · rw [uIcc_of_le h4] at hx
    rw [smoothTransition.one_of_one_le (by linarith [hx.1]), one_div, mul_inv]

variable {γ : ℂ}

/-- The stretched and turned plane. -/
def discStretch (γ : ℂ) (z : ℂ) : ℂ :=
  2⁻¹ * Complex.exp (γ * radialLog (Complex.normSq z)) * z

theorem contDiff_normSq : ContDiff ℝ ∞ Complex.normSq := by
  rw [show (Complex.normSq : ℂ → ℝ) = fun z => z.re * z.re + z.im * z.im from
    funext Complex.normSq_apply]
  exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
    (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)

theorem contDiff_discStretch : ContDiff ℝ ∞ (discStretch γ) :=
  (contDiff_const.mul
    (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_radialLog.comp contDiff_normSq))).cexp).mul
    contDiff_id

theorem norm_discStretch (z : ℂ) :
    ‖discStretch γ z‖ = 2⁻¹ * (exp (γ.re * radialLog (‖z‖ ^ 2)) * ‖z‖) := by
  simp [discStretch, Complex.norm_exp, Complex.normSq_eq_norm_sq, mul_assoc]

/-- The radius of the image is a strictly increasing function of the radius. -/
theorem strictMono_discRadius (hγ : -1 < γ.re) :
    StrictMono fun ρ : ℝ => exp (γ.re * radialLog (ρ ^ 2)) * ρ := by
  have hd : ∀ ρ : ℝ, HasDerivAt (fun ρ : ℝ => exp (γ.re * radialLog (ρ ^ 2)) * ρ)
      (exp (γ.re * radialLog (ρ ^ 2)) *
        (1 + γ.re * (smoothTransition (ρ ^ 2 - 3) / (2 * ρ ^ 2)) * (2 * ρ) * ρ)) ρ := fun ρ => by
    exact ((((hasDerivAt_radialLog _).comp ρ ((hasDerivAt_id' ρ).pow 2)).const_mul γ.re).exp.mul
      (hasDerivAt_id' ρ)).congr_deriv (by simp; ring)
  refine strictMono_of_hasDerivAt_pos hd fun ρ => ?_
  refine mul_pos (exp_pos _) ?_
  rcases eq_or_ne ρ 0 with rfl | hρ
  · simp
  · rw [show γ.re * (smoothTransition (ρ ^ 2 - 3) / (2 * ρ ^ 2)) * (2 * ρ) * ρ =
        γ.re * smoothTransition (ρ ^ 2 - 3) by field_simp]
    nlinarith [smoothTransition.le_one (ρ ^ 2 - 3), smoothTransition.nonneg (ρ ^ 2 - 3),
      mul_nonneg (show (0 : ℝ) ≤ 1 + γ.re by linarith) (smoothTransition.nonneg (ρ ^ 2 - 3))]

/-- The radius of the image takes every non-negative value. -/
theorem exists_discRadius_eq (hγ : -1 < γ.re) {a : ℝ} (ha : 0 ≤ a) :
    ∃ ρ, 0 ≤ ρ ∧ exp (γ.re * radialLog (ρ ^ 2)) * ρ = a := by
  set φ : ℝ → ℝ := fun ρ => exp (γ.re * radialLog (ρ ^ 2)) * ρ
  have hc : Continuous φ :=
    (continuous_const.mul (contDiff_radialLog.continuous.comp (continuous_pow 2))).rexp.mul
      continuous_id
  set t : ℝ := max (log 2) ((log (a + 1) + γ.re * log 2) / (γ.re + 1))
  have hbig : a ≤ φ (exp t) := by
    have ht : (log (a + 1) + γ.re * log 2) / (γ.re + 1) ≤ t := le_max_right _ _
    rw [div_le_iff₀ (by linarith)] at ht
    show a ≤ exp (γ.re * radialLog (exp t ^ 2)) * exp t
    rw [show exp t ^ 2 = exp (2 * t) by rw [two_mul, exp_add, sq],
      radialLog_exp (le_max_left _ _), ← exp_add]
    calc a ≤ exp (log (a + 1)) := by rw [exp_log (by linarith)]; linarith
      _ ≤ _ := exp_le_exp.2 (by nlinarith)
  obtain ⟨ρ, hρ, h⟩ := intermediate_value_Icc (exp_pos t).le hc.continuousOn
    (show a ∈ Icc (φ 0) (φ (exp t)) from ⟨by simp [φ, ha], hbig⟩)
  exact ⟨ρ, hρ.1, h⟩

/-- The stretch is a bijection of the plane. -/
theorem bijective_discStretch (hγ : -1 < γ.re) : Bijective (discStretch γ) := by
  refine ⟨fun z w h => ?_, fun w => ?_⟩
  · have hn := congrArg norm h
    rw [norm_discStretch, norm_discStretch] at hn
    have he := (strictMono_discRadius hγ).injective
      (mul_left_cancel₀ (by norm_num : (2 : ℝ)⁻¹ ≠ 0) hn)
    simp only [discStretch, Complex.normSq_eq_norm_sq, he] at h
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) h
  · obtain ⟨ρ, hρ, h⟩ := exists_discRadius_eq hγ (mul_nonneg two_pos.le (norm_nonneg w))
    refine ⟨2 * Complex.exp (-(γ * radialLog (ρ ^ 2))) * w, ?_⟩
    have hz : ‖2 * Complex.exp (-(γ * radialLog (ρ ^ 2))) * w‖ = ρ := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_exp, Complex.neg_re,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [mul_right_comm, ← h, mul_comm (exp (γ.re * _)), mul_assoc, ← exp_add, add_neg_cancel,
        exp_zero, mul_one]
    rw [discStretch, Complex.normSq_eq_norm_sq, hz, Complex.exp_neg]
    field_simp

/-- **The stretch is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_discStretch (hγ : -1 < γ.re) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (discStretch γ) := fun z => by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun _ => contDiff_discStretch.contMDiff.contMDiffAt) ?_
  suffices Bijective (fderiv ℝ (discStretch γ) z) by rwa [mfderiv_eq_fderiv]
  set P : ℂ →L[ℝ] ℝ := (2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM
  have hN : HasFDerivAt (fun w : ℂ => Complex.normSq w) P z := by
    rw [show (fun w : ℂ => Complex.normSq w) = fun w => w.re * w.re + w.im * w.im from
      funext Complex.normSq_apply]
    exact ((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
      (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)).congr_fderiv (by
        ext v; simp [P]; ring)
  have hL := (hasDerivAt_radialLog (Complex.normSq z)).comp_hasFDerivAt z hN
  have h := (((Complex.ofRealCLM.hasFDerivAt.comp z hL).const_mul γ).cexp.const_mul
    (2⁻¹ : ℂ)).mul (hasFDerivAt_id z)
  have h' : HasFDerivAt (discStretch γ) _ z := h
  rw [h'.fderiv]
  set E₀ : ℂ := Complex.exp (γ * radialLog (Complex.normSq z)) with hE₀
  suffices hinj : Injective _ from
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (_ : ℂ →L[ℝ] ℂ).toLinearMap)).1 hinj⟩
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  set k : ℝ := smoothTransition (Complex.normSq z - 3) / (2 * Complex.normSq z) *
    (2 * z.re * v.re + 2 * z.im * v.im) with hk
  have hv' : (2⁻¹ * E₀) * (v + z * γ * k) = 0 := by
    rw [← hv]
    simp [P, hk, E₀]
    ring
  have hv0 : v = -(z * γ * k) := eq_neg_of_add_eq_zero_left
    ((mul_eq_zero.1 hv').resolve_left (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)))
  rcases eq_or_ne z 0 with rfl | hz
  · simpa using hv0
  have hS : 0 < Complex.normSq z := Complex.normSq_pos.2 hz
  have hre := congrArg Complex.re hv0
  have him := congrArg Complex.im hv0
  simp at hre him
  have hk0 : k * (1 + γ.re * smoothTransition (Complex.normSq z - 3)) = 0 := by
    have : k = smoothTransition (Complex.normSq z - 3) / (2 * Complex.normSq z) *
        (2 * z.re * v.re + 2 * z.im * v.im) := hk
    have e : 2 * z.re * v.re + 2 * z.im * v.im = -(2 * k * γ.re * Complex.normSq z) := by
      rw [Complex.normSq_apply, hre, him]
      ring
    rw [e] at this
    field_simp at this
    linear_combination this
  have hpos : (0 : ℝ) < 1 + γ.re * smoothTransition (Complex.normSq z - 3) := by
    nlinarith [smoothTransition.le_one (Complex.normSq z - 3),
      smoothTransition.nonneg (Complex.normSq z - 3),
      mul_nonneg (show (0 : ℝ) ≤ 1 + γ.re by linarith)
        (smoothTransition.nonneg (Complex.normSq z - 3))]
  have : k = 0 := (mul_eq_zero.1 hk0).resolve_right hpos.ne'
  simpa [this] using hv0

/-- The cover: `exp (i c w 0)` along the core and the stretch in the disc. -/
def radialCover (c : ℝ) (γ : ℂ) (τ : ℂ ≃L[ℝ] ℂ) (w : Fin 3 → ℝ) : Circle × ℂ :=
  (Circle.exp (c * w 0), discStretch γ (τ ⟨w 1, w 2⟩))

/-- The coordinate along the core and the one in the disc. -/
def planeSplit (τ : ℂ ≃L[ℝ] ℂ) : (Fin 3 → ℝ) ≃L[ℝ] ℝ × ℂ :=
  (LinearEquiv.toContinuousLinearEquiv
    { toFun := fun w => (w 0, (⟨w 1, w 2⟩ : ℂ))
      map_add' := fun u v => Prod.ext rfl (Complex.ext rfl rfl)
      map_smul' := fun a v => Prod.ext rfl (Complex.ext (by simp) (by simp))
      invFun := fun p => ![p.1, p.2.re, p.2.im]
      left_inv := fun w => by funext i; fin_cases i <;> rfl
      right_inv := fun p => rfl }).trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr τ)

theorem planeSplit_apply (τ : ℂ ≃L[ℝ] ℂ) (w : Fin 3 → ℝ) :
    planeSplit τ w = (w 0, τ ⟨w 1, w 2⟩) :=
  rfl

/-- **The radial cover is a cover of the solid torus.** -/
theorem isSolidTorusCover_radialCover {c : ℝ} (hc : c ≠ 0) (hγ : -1 < γ.re) (τ : ℂ ≃L[ℝ] ℂ) :
    IsSolidTorusCover ((𝓡 1).prod 𝓘(ℝ, ℂ)) (2 * π / |c|) (radialCover c γ τ) where
  period_pos := div_pos two_pi_pos (abs_pos.2 hc)
  isLocalDiffeomorph := fun w => by
    have h := IsLocalDiffeomorph.prodMap (Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) hc)
      (isLocalDiffeomorph_discStretch hγ)
    rw [chartedSpaceSelf_prod, ← modelWithCornersSelf_prod] at h
    exact IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
      ((planeSplit τ).toDiffeomorph.isLocalDiffeomorph w) (h _)
  surjective := fun p => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective p.1
    obtain ⟨z, hz⟩ := (bijective_discStretch hγ).2 p.2
    refine ⟨(planeSplit τ).symm (c⁻¹ * t, z), ?_⟩
    show Prod.map (fun x => Circle.exp (c * x)) (discStretch γ) (planeSplit τ _) = p
    erw [ContinuousLinearEquiv.apply_symm_apply]
    exact Prod.ext (by simpa [← mul_assoc, hc] using ht) hz
  eq_iff := fun y z => by
    simp only [radialCover, Prod.ext_iff, Circle.exp_eq_exp]
    constructor
    · rintro ⟨⟨n, hn⟩, h⟩
      have h12 := τ.injective ((bijective_discStretch hγ).1 h)
      refine ⟨if 0 < c then -n else n, ?_⟩
      funext i
      fin_cases i
      · simp
        split_ifs with hp
        · rw [abs_of_pos hp]; field_simp; linarith
        · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hp) hc)]; field_simp; linarith
      · simpa using (congrArg Complex.re h12).symm
      · simpa using (congrArg Complex.im h12).symm
    · rintro ⟨m, rfl⟩
      refine ⟨⟨if 0 < c then -m else m, ?_⟩, by simp⟩
      simp
      split_ifs with hp
      · rw [abs_of_pos hp]; field_simp; ring
      · rw [abs_of_neg (lt_of_le_of_ne (not_lt.1 hp) hc)]; field_simp; ring

/-- **The cover on the end**: in the coordinates of the end the logarithm of the radius is
stretched and the angle, with the sign of `τ`, turned by a multiple of it. -/
theorem radialCover_endMap {c ε s : ℝ} {τ : ℂ ≃L[ℝ] ℂ}
    (hτ : ∀ ρ θ : ℝ, τ (ρ * Complex.exp (θ * Complex.I)) =
      ρ * Complex.exp ((ε * θ : ℝ) * Complex.I))
    {u : Fin 3 → ℝ} (hu : log 2 ≤ u 2) :
    radialCover c γ τ (endMap s u) = (Circle.exp (c * u 0),
      Complex.exp ((γ + 1) * (u 2 - log 2 : ℝ) + (ε * endAngle s u : ℝ) * Complex.I)) := by
  refine Prod.ext rfl ?_
  set θ := endAngle s u
  have hz : (⟨endMap s u 1, endMap s u 2⟩ : ℂ) =
      (exp (u 2) : ℝ) * Complex.exp (θ * Complex.I) :=
    Complex.ext (by simp [endMap, Complex.exp_re, θ, -Complex.ofReal_exp])
      (by simp [endMap, Complex.exp_im, θ, -Complex.ofReal_exp])
  show discStretch γ (τ _) = _
  rw [hz, hτ, discStretch]
  have hn : Complex.normSq ((exp (u 2) : ℝ) * Complex.exp ((ε * θ : ℝ) * Complex.I)) =
      exp (2 * u 2) := by
    rw [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, norm_of_nonneg (exp_pos _).le, sq, ← exp_add, two_mul]
  rw [hn, radialLog_exp hu]
  rw [show ((exp (u 2) : ℝ) : ℂ) = 2 * Complex.exp ((u 2 - log 2 : ℝ) : ℂ) by
    rw [← Complex.ofReal_exp, exp_sub, exp_log two_pos]; push_cast; field_simp]
  rw [add_mul, one_mul, Complex.exp_add, Complex.exp_add]
  field_simp

/-- A cover followed by a bijective local diffeomorphism is a cover. -/
theorem IsSolidTorusCover.comp {ℓ : ℝ} {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
    [ChartedSpace H' M'] {Φ : (Fin 3 → ℝ) → M} (hΦ : IsSolidTorusCover I ℓ Φ) {g : M → M'}
    (hg : IsLocalDiffeomorph I I' ∞ g) (hg' : Bijective g) :
    IsSolidTorusCover I' ℓ (g ∘ Φ) where
  period_pos := hΦ.period_pos
  isLocalDiffeomorph := fun w => IsLocalDiffeomorphAt.comp I' M' (hΦ.isLocalDiffeomorph w) (hg _)
  surjective := hg'.2.comp hΦ.surjective
  eq_iff := fun y z => hg'.1.eq_iff.trans (hΦ.eq_iff y z)

/-- The shear along the core by a function of the distance from it. -/
def coreShear (g : ℝ → ℝ) (w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  w + Pi.single 0 (g (coreDistSq w))

/-- A cover preceded by a shear along the core is a cover. -/
theorem IsSolidTorusCover.comp_coreShear {ℓ : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {Φ : (Fin 3 → ℝ) → M} (hΦ : IsSolidTorusCover I ℓ Φ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : IsSolidTorusCover I ℓ (Φ ∘ coreShear g) := by
  have hsm : ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → ContDiff ℝ ∞ (coreShear h) := fun h hh =>
    contDiff_id.add ((ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) 0).contDiff.comp
      (hh.comp contDiff_coreDistSq))
  have hinv : ∀ h : ℝ → ℝ, ∀ w, coreShear (-h) (coreShear h w) = w := fun h w => by
    simp [coreShear, coreDistSq, add_assoc, ← Pi.single_add]
  let S : (Fin 3 → ℝ) ≃ₘ⟮𝓘(ℝ, Fin 3 → ℝ), 𝓘(ℝ, Fin 3 → ℝ)⟯ (Fin 3 → ℝ) :=
    { toFun := coreShear g
      invFun := coreShear (-g)
      left_inv := hinv g
      right_inv := fun w => by simpa using hinv (-g) w
      contMDiff_toFun := (hsm g hg).contMDiff
      contMDiff_invFun := (hsm (-g) hg.neg).contMDiff }
  refine ⟨hΦ.period_pos, fun w => IsLocalDiffeomorphAt.comp I M (S.isLocalDiffeomorph w)
    (hΦ.isLocalDiffeomorph _), hΦ.surjective.comp S.surjective, fun y z => ?_⟩
  have hcomm : ∀ (w : Fin 3 → ℝ) (t : ℝ),
      coreShear g (w + Pi.single 0 t) = coreShear g w + Pi.single 0 t := fun w t => by
    simp [coreShear, coreDistSq, add_right_comm]
  refine (hΦ.eq_iff _ _).trans (exists_congr fun m => ?_)
  rw [← hcomm]
  exact S.injective.eq_iff

end SeibergWitten.SolidTorus

end
