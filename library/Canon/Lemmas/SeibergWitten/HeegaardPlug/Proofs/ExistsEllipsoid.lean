/-
The ellipsoids of the Heegaard plug.
-/
import Canon.Lemmas.Manifold.DifferentialForm.PullbackComp
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BoxShift
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Ellipsoid
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Energy
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ToricField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ToricTube
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ToricWinding

/-!
# The ellipsoids

The Reeb flows of ellipsoids in `ℂ²` live on the three-sphere. In a box, which does not depend on
the length `T` of the long orbit, the differential of a function is added to the contact form.

## Main result

* `SeibergWitten.HeegaardPlug.exists_ellipsoid`: the ellipsoids with the long orbits `T > 6`.
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The space `ℝ⁴`. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {T : ℝ} {ψ : ℂ → ℂ} {γ : ℂ × ℝ → ℝ} {φ : sphere (0 : E4) 1 → ℝ} {p : ℂ × ℝ}

/-! ### The contact form -/

private theorem norm_lt_one (hp : p ∈ stillBox) : ‖p.1‖ < 1 := by
  have h1 := norm_le_norm_add_norm_sub' p.1 (1 / 2)
  have h2 := mem_ball_iff_norm.1 hp.1
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  linarith

private theorem norm_lt_two (hp : p ∈ stillBox) : ‖p.1‖ < 2 := (norm_lt_one hp).trans one_lt_two

private theorem shiftBox_subset : shiftBox ⊆ stillBox :=
  prod_mono (closedBall_subset_ball (by norm_num)) (Icc_subset_Ioo (by norm_num) (by norm_num))

private theorem isCompact_shiftBox : IsCompact shiftBox :=
  (isCompact_closedBall _ _).prod isCompact_Icc

/-- The function `φ` on the sphere is `γ` in the box, and constant outside. -/
private def IsShift (T : ℝ) (γ : ℂ × ℝ → ℝ) (φ : sphere (0 : E4) 1 → ℝ) : Prop :=
  (∀ p ∈ stillBox, ∀ v : ℂ × ℝ, differential (𝓡 3) φ (sphereLine T p)
    ![mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine T) p v] = fderiv ℝ γ p v) ∧
  ∀ x ∉ sphereLine T '' shiftBox, differential (𝓡 3) φ x = 0

private theorem exists_isShift (hT : 6 < T) (hγ : ContDiff ℝ ∞ γ) (h0 : ∀ p ∉ shiftBox, γ p = 0) :
    ∃ φ : sphere (0 : E4) 1 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ ∧ IsShift T γ φ := by
  have hT0 : 0 < T := by linarith
  have h1 : InjOn (sphereLine T) stillBox := fun p hp q hq h => by
    obtain ⟨k, rfl⟩ := (sphereLine_eq_iff hT0 (norm_lt_two hp) (norm_lt_two hq)).1 h
    have hk : k = 0 := by
      by_contra hk
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have h2 : |(k : ℝ) * T| < 6 :=
        abs_lt.2 ⟨by linarith [hp.2.2, hq.2.1], by linarith [hp.2.1, hq.2.2]⟩
      rw [abs_mul, abs_of_pos hT0] at h2
      nlinarith
    subst hk
    simp
  obtain ⟨f, hf, hs, hf'⟩ := exists_isSmoothChart (isOpen_ball.prod isOpen_Ioo) h1
    fun p hp => isLocalDiffeomorphAt_sphereLine hT0 (norm_lt_two hp)
  have h2 : shiftBox ⊆ f.source := hs ▸ shiftBox_subset
  have h3 := contMDiff_indicator isCompact_shiftBox h2 h0 hf hγ
  refine ⟨_, h3, fun p hp v => ?_, fun x hx => ContinuousAlternatingMap.ext_fin_one fun v => ?_⟩
  · have h4 : f.target.indicator (γ ∘ f.symm) ∘ sphereLine T =ᶠ[𝓝 p] γ := by
      filter_upwards [f.open_source.mem_nhds (hs ▸ hp)] with q hq
      rw [Function.comp_apply, ← hf', indicator_of_mem (f.map_source hq), Function.comp_apply,
        f.left_inv hq]
    have h5 := mfderiv_comp p (h3.mdifferentiable (by simp) (sphereLine T p))
      ((isLocalDiffeomorphAt_sphereLine hT0 (norm_lt_two hp)).mdifferentiableAt (by simp))
    rw [h4.mfderiv_eq, mfderiv_eq_fderiv] at h5
    rw [differential_apply (h3.mdifferentiable (by simp) _)]
    exact (DFunLike.congr_fun h5 v).symm
  · rw [differential_apply (h3.mdifferentiable (by simp) _),
      (indicator_eventuallyEq isCompact_shiftBox h2 h0 (hf' ▸ hx)).mfderiv_eq]
    exact DFunLike.congr_fun (mfderiv_const (c := (0 : ℝ))) v

/-- The contact form of the Reeb field is one. -/
private theorem toricForm_toricFrame (hT : 0 < T) (x : sphere (0 : E4) 1) :
    toricForm T x ![toricFrame T 0 x] = 1 := by
  obtain ⟨z, w, hx, h⟩ := exists_eq_pairPoint x
  have h1 := mvfderiv_toricFrame (T := T) hx ![1, 0, 0]
  have h2 : ∑ k, (![1, 0, 0] : Fin 3 → ℝ) k • toricFrame T k x = toricFrame T 0 x := by
    simp [Fin.sum_univ_three]
  rw [h2] at h1
  rw [toricForm_apply T hx (a := (framePair T (z, w) 1 0).1) (b := (framePair T (z, w) 1 0).2) h1]
  rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply] at h
  simp [framePair, turn]
  field_simp
  linarith

/-- The lines run along the Reeb field. -/
private theorem mfderiv_sphereLine (hT : 0 < T) (hp : ‖p.1‖ < 2) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine T) p (0, 1) = toricFrame T 0 (sphereLine T p) := by
  have h1 : (1 / 2 : ℝ) ^ 2 * ‖p.1‖ ^ 2 < 1 := by linarith [sq_div_four_lt_one hp]
  obtain ⟨L, hL, hL'⟩ := exists_hasFDerivAt_discPair (2 * π) (2 * π / T) h1
  have h2 : ∀ᶠ q in 𝓝 p, (sphereLine T q).1 =
      pairPoint (discPair (1 / 2) (2 * π) (2 * π / T) q) := by
    filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hp] with q hq
    rw [coe_sphereLine (le_of_lt hq), linePair_eq]
  rw [mfderiv_eq_sphereVector ((isLocalDiffeomorphAt_sphereLine hT hp).mdifferentiableAt (by simp))
    h2 hL (0, 1), toricFrame, h2.self_of_nhds, pairCoord_pairPoint, hL']
  congr 1
  simp [discPair, framePair, turn]
  constructor <;> ring

private theorem density_eq (hT : 0 < T) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ)
    (x : sphere (0 : E4) 1) : (toricField hT hφ).density x =
      1 + differential (𝓡 3) φ x ![toricFrame T 0 x] := by
  have h1 : (toricField hT hφ).vector ((toricField hT hφ).field x) x = toricFrame T 0 x := by
    simp [toricField, ExactField.vector, Fin.sum_univ_three]
  have h2 : (fun _ : Fin 1 => toricFrame T 0 x) = ![toricFrame T 0 x] := by
    funext i
    fin_cases i
    rfl
  rw [ExactField.density, h1, h2]
  exact congrArg (· + _) (toricForm_toricFrame hT x)

private theorem le_density (hT : 0 < T) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ φ) (h : IsShift T γ φ)
    (hγ : ∀ p, -(1 / 2) ≤ fderiv ℝ γ p (0, 1)) (x : sphere (0 : E4) 1) :
    1 / 2 ≤ (toricField hT hφ).density x := by
  rw [density_eq]
  by_cases hx : x ∈ sphereLine T '' shiftBox
  · obtain ⟨p, hp, rfl⟩ := hx
    rw [← mfderiv_sphereLine hT (norm_lt_two (shiftBox_subset hp)), h.1 p (shiftBox_subset hp)]
    linarith [hγ p]
  · rw [h.2 x hx]
    norm_num

private theorem pullback_toricForm_add (hT : 0 < T) (h : IsShift T γ φ) (hγ : ContDiff ℝ ∞ γ)
    (hp : p ∈ stillBox) :
    pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine T) (toricForm T + differential (𝓡 3) φ) p =
      flatForm p + differential 𝓘(ℝ, ℂ × ℝ) γ p := by
  rw [pullback_add, Pi.add_apply, pullback_toricForm hT (norm_lt_two hp)]
  refine congrArg (flatForm p + ·) (ContinuousAlternatingMap.ext_fin_one fun v => ?_)
  rw [differential_apply (hγ.contMDiff.mdifferentiable (by simp) p), mfderiv_eq_fderiv,
    pullback_apply]
  refine Eq.trans (congrArg _ (funext fun i => ?_)) (h.1 p hp v)
  fin_cases i
  rfl

/-! ### The lines -/

/-- The lines in the coordinate of the page. -/
private def pageLine (T : ℝ) (ψ : ℂ → ℂ) (p : ℂ × ℝ) : sphere (0 : E4) 1 :=
  sphereLine T (ψ p.1, p.2)

private theorem contMDiff_pageLine (hT : 0 < T) (hψ : ContDiff ℝ ∞ ψ) (h2 : ∀ q, ‖ψ q‖ < 2) :
    ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (pageLine T ψ) := fun p =>
  (isLocalDiffeomorphAt_sphereLine hT (p := (ψ p.1, p.2)) (h2 p.1)).contMDiffAt.comp p
    ((hψ.comp contDiff_fst).prodMk contDiff_snd).contMDiff.contMDiffAt

private theorem injective_mfderiv_pageLine (hT : 0 < T) (hψ : ContDiff ℝ ∞ ψ)
    (h2 : ∀ q, ‖ψ q‖ < 2) (hΨ : ∀ q, spreadPage T (ψ q) = q) (p : ℂ × ℝ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (pageLine T ψ) p) := by
  have h3 := isLocalDiffeomorphAt_sphereLine hT (p := (ψ p.1, p.2)) (h2 p.1)
  obtain ⟨L, hL, -⟩ := exists_hasFDerivAt_spreadPage T (h2 p.1)
  have hA := (hψ.differentiable (by simp) p.1).hasFDerivAt
  have h4 (v : ℂ) : L (fderiv ℝ ψ p.1 v) = v := by
    have h := (hL.comp p.1 hA).congr_of_eventuallyEq (.of_forall fun q => (hΨ q).symm)
    exact DFunLike.congr_fun (h.unique (hasFDerivAt_id p.1)) v
  have h5 := (hA.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have h6 := mfderiv_comp p (h3.mdifferentiableAt (by simp)) h5.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, h5.fderiv] at h6
  intro v v' h
  obtain ⟨h7, h8⟩ := Prod.mk.inj ((h3.mfderivToContinuousLinearEquiv (by simp)).injective
    ((DFunLike.congr_fun h6 v).symm.trans (h.trans (DFunLike.congr_fun h6 v'))))
  exact Prod.ext ((h4 v.1).symm.trans ((congrArg L h7).trans (h4 v'.1))) h8

private theorem pageLine_eq_iff (hT : 0 < T) (h2 : ∀ q, ‖ψ q‖ < 2)
    (hΨ : ∀ q, spreadPage T (ψ q) = q) (hΨ' : ∀ p, ‖p‖ < 2 → ψ (spreadPage T p) = p) (p q : ℂ × ℝ) :
    pageLine T ψ p = pageLine T ψ q ↔
      ∃ k : ℤ, q = (exp (-(2 * π * k * T * I)) * p.1, p.2 + k * T) := by
  rw [pageLine, pageLine, sphereLine_eq_iff hT (h2 _) (h2 _)]
  refine exists_congr fun k => ?_
  have h3 := norm_exp_ofReal_mul_I (-(2 * π * k * T))
  push_cast at h3
  rw [neg_mul] at h3
  have h4 : ψ (exp (-(2 * π * k * T * I)) * p.1) = exp (-(2 * π * k * T * I)) * ψ p.1 := by
    conv_lhs => rw [← hΨ p.1, ← spreadPage_mul T h3]
    exact hΨ' _ (by rw [norm_mul, h3, one_mul]; exact h2 _)
  rw [Prod.ext_iff, Prod.ext_iff, ← h4, (Function.LeftInverse.injective hΨ).eq_iff]

private theorem pageCoord_of_lt (hΨ' : ∀ p, ‖p‖ < 2 → ψ (spreadPage T p) = p) {q : ℂ}
    (hq : ‖q‖ < 1) : ψ q = q := by
  have h := hΨ' q (hq.trans one_lt_two)
  rwa [spreadPage_of_lt T hq] at h

private theorem pageLine_eventuallyEq (hΨ' : ∀ p, ‖p‖ < 2 → ψ (spreadPage T p) = p)
    (hp : ‖p.1‖ < 1) : pageLine T ψ =ᶠ[𝓝 p] sphereLine T := by
  filter_upwards [(isOpen_lt continuous_fst.norm continuous_const).mem_nhds hp] with q hq
  rw [pageLine, pageCoord_of_lt hΨ' hq]

private theorem form_pageLine (hT : 0 < T) (hγ : ContDiff ℝ ∞ γ) (h : IsShift T γ φ)
    (h2 : ∀ p ∈ ball (1 / 2) (1 / 4) ×ˢ Ioo (-1) 4, ∀ v, fderiv ℝ γ p v = -(v.1.im / (16 * π)))
    (hΨ' : ∀ p, ‖p‖ < 2 → ψ (spreadPage T p) = p) (z : ℂ) (hz : ‖z‖ < 1 / 4) (t : ℝ)
    (ht : t ∈ Ioo (-1) 4) (v : ℂ × ℝ) :
    (toricForm T + differential (𝓡 3) φ) (pageLine T ψ (1 / 2 + z, t))
      (fun _ => mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (pageLine T ψ) (1 / 2 + z, t) v) =
        v.2 + (conj z * v.1).im / (8 * π) := by
  have h3 : ((1 / 2 + z, t) : ℂ × ℝ) ∈ ball (1 / 2) (1 / 4) ×ˢ Ioo (-1) 4 :=
    ⟨by simpa using hz, ht⟩
  have h4 : ((1 / 2 + z, t) : ℂ × ℝ) ∈ stillBox :=
    prod_mono (ball_subset_ball (by norm_num)) (Ioo_subset_Ioo (by norm_num) (by norm_num)) h3
  have h5 := pullback_congr (I := 𝓘(ℝ, ℂ × ℝ)) (I' := 𝓡 3)
    (pageLine_eventuallyEq hΨ' (norm_lt_one h4)) (toricForm T + differential (𝓡 3) φ)
  have h6 : (fun _ : Fin 1 => v) = ![v] := by
    funext i
    fin_cases i
    rfl
  have h7 : differential 𝓘(ℝ, ℂ × ℝ) γ (1 / 2 + z, t) ![v] = -(v.1.im / (16 * π)) := by
    rw [← h2 _ h3, ← mfderiv_eq_fderiv]
    exact differential_apply (hγ.contMDiff.mdifferentiable (by simp) _) v
  rw [pullback_toricForm_add hT h hγ h4] at h5
  refine (congrArg (· fun _ => v) h5).trans ?_
  rw [h6]
  refine (congrArg₂ (· + ·) (flatForm_apply _ v) h7).trans ?_
  simp
  field_simp
  ring

/-! ### The complex time -/

private theorem tendsto_toricHeight (h2 : ∀ q, ‖ψ q‖ < 2) (hΨ : ∀ q, spreadPage T (ψ q) = q) :
    Tendsto (toricHeight T ∘ ψ) (cocompact ℂ) atBot := by
  have h3 (q : ℂ) : ‖q‖ ≤ 2 * Real.exp (2 * π * -(toricHeight T (ψ q))) := by
    have h4 := cutPrim_nonneg (x := ‖ψ q‖ ^ 2 / 4) (by positivity)
    conv_lhs => rw [← hΨ q, spreadPage, norm_mul, norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm]
    refine mul_le_mul (h2 q).le (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _) two_pos.le
    rw [pageExp, toricHeight]
    field_simp
    linarith
  have h4 := (tendsto_const_mul_atTop_of_pos two_pos).1
    (tendsto_atTop_mono h3 tendsto_norm_cocompact_atTop)
  exact tendsto_neg_atTop_iff.1 ((tendsto_const_mul_atTop_of_pos Real.two_pi_pos).1
    (Real.tendsto_exp_comp_atTop.1 h4))

private theorem toricWinding_pageLine (hT : 0 < T) (h2 : ∀ q, ‖ψ q‖ < 2) (p : ℂ × ℝ) :
    toricWinding (pageLine T ψ p) = exp (2 * π / T * ((toricHeight T ∘ ψ) p.1 + p.2 * I)) := by
  have h3 := sub_pos.2 (sq_div_four_lt_one (h2 p.1))
  have h4 := norm_exp_two_pi_mul (p.2 / T)
  push_cast at h4
  have h5 : √(1 - ‖ψ p.1‖ ^ 2 / 4) = Real.exp (Real.log (1 - ‖ψ p.1‖ ^ 2 / 4) / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h3]
    ring_nf
  rw [pageLine, toricWinding_eq (coe_sphereLine (p := (ψ p.1, p.2)) (h2 p.1).le), norm_mul, h4,
    one_mul, norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h3.le, mul_left_comm, h5,
    ← ofReal_mul, ← Real.exp_add, ofReal_exp, ← Complex.exp_add]
  congr 1
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  rw [Function.comp_apply, toricHeight, cutLog]
  push_cast
  field_simp
  ring

private theorem toricWinding_eq_zero_iff {x : sphere (0 : E4) 1} {z w : ℂ}
    (hx : x.1 = pairPoint (z, w)) : toricWinding x = 0 ↔ w = 0 := by
  rw [toricWinding_eq hx, mul_eq_zero_iff_left (ofReal_ne_zero.2 (Real.exp_ne_zero _))]

private theorem mem_range_pageLine (hT : 0 < T) (hΨ' : ∀ p, ‖p‖ < 2 → ψ (spreadPage T p) = p)
    {x : sphere (0 : E4) 1} (h : toricWinding x ≠ 0) : x ∈ range (pageLine T ψ) := by
  obtain ⟨z, w, hx, h1⟩ := exists_eq_pairPoint x
  obtain ⟨p, hp, hpx⟩ := exists_sphereLine_eq hT hx
  have h2 : 0 < ‖w‖ := norm_pos_iff.2 fun h3 => h ((toricWinding_eq_zero_iff hx).2 h3)
  refine ⟨(spreadPage T p.1, p.2), ?_⟩
  rw [pageLine, hΨ' _ (by nlinarith [norm_nonneg z]), hpx]

/-- The winding vanishes on the short orbit. -/
private theorem toricWinding_eq_zero_iff_exists {S : ℝ × ℂ → sphere (0 : E4) 1}
    (hS : ∀ t : ℝ, (S (t, 0)).1 = pairPoint (exp (2 * π * t * I), 0)) (x : sphere (0 : E4) 1) :
    toricWinding x = 0 ↔ ∃ t, x = S (t, 0) := by
  constructor
  · intro h
    obtain ⟨z, w, hx, h1⟩ := exists_eq_pairPoint x
    obtain rfl := (toricWinding_eq_zero_iff hx).1 h
    rw [norm_zero, zero_pow two_ne_zero, add_zero,
      pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero] at h1
    refine ⟨arg z / (2 * π), Subtype.ext ?_⟩
    rw [hx, hS]
    congr 2
    refine Eq.trans ?_ (congrArg exp ?_ : exp (arg z * I) = _)
    · rw [← one_mul (exp _), ← ofReal_one, ← h1, norm_mul_exp_arg_mul_I]
    · push_cast
      field_simp
  · rintro ⟨t, rfl⟩
    exact (toricWinding_eq_zero_iff (hS t)).2 rfl

/-- The box does not meet the short orbit. -/
private theorem notMem_image_shiftBox (hT : 0 < T) (h2 : ∀ q, ‖ψ q‖ < 2)
    (hΨ' : ∀ p, ‖p‖ < 2 → ψ (spreadPage T p) = p) {x : sphere (0 : E4) 1}
    (hx : toricWinding x = 0) : x ∉ sphereLine T '' shiftBox := by
  rintro ⟨p, hp, rfl⟩
  rw [← (pageLine_eventuallyEq hΨ' (norm_lt_one (shiftBox_subset hp))).self_of_nhds,
    toricWinding_pageLine hT h2] at hx
  exact exp_ne_zero _ hx

/-- **The ellipsoids** exist on the three-sphere. Near the long orbit their lines are
`sphereLine T`. Off a box, which does not depend on `T`, the one-form is `toricForm T`. On the short
orbit it is one on the field. -/
theorem exists_ellipsoid :
    ∃ (o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (C : Set (ℂ × ℝ))
      (η : (p : ℂ × ℝ) → TangentSpace 𝓘(ℝ, ℂ × ℝ) p [⋀^Fin 1]→L[ℝ] ℝ),
      IsCompact C ∧ C ⊆ stillBox ∧ ∀ T > 6, ∃ E : Ellipsoid o T,
        (∀ p : ℂ × ℝ, ‖p.1‖ < 1 → E.line p = sphereLine T p) ∧
        (∀ p ∈ stillBox, pullback 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (sphereLine T) E.form p = η p) ∧
        (∀ t, E.density (E.short (t, 0)) = 1) ∧
        ∀ x ∉ sphereLine T '' C, E.form x = toricForm T x := by
  obtain ⟨γ, hγ, h0, hγ1, hγ2⟩ := exists_boxShift
  refine ⟨sphereOrientation 3, shiftBox, fun p => flatForm p + differential 𝓘(ℝ, ℂ × ℝ) γ p,
    isCompact_shiftBox, shiftBox_subset, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨φ, hφ, h⟩ := exists_isShift hT hγ h0
  obtain ⟨ψ, hψ, h2, hΨ, hΨ'⟩ := exists_pageCoord hT0
  obtain ⟨R, R1, R2, R3⟩ := exists_longTube hT0
  obtain ⟨S, S1, S2, S3⟩ := exists_shortTube hT
  refine ⟨{ toExactField := toricField hT0 hφ
            line := pageLine T ψ
            height := toricHeight T ∘ ψ
            winding := toricWinding
            short := S
            long := R
            dotProduct_self := fun x => by simp [toricField]
            density_ge := le_density hT0 hφ h hγ2
            contMDiff_line := ?_
            injective_mfderiv := ?_
            line_eq_iff := pageLine_eq_iff hT0 h2 hΨ hΨ'
            isProductAt := isProductAt_toricField hT0 hφ hψ h2 hΨ
            height_eq_zero := fun q hq => ?_
            tendsto_height := tendsto_toricHeight h2 hΨ
            form_line := ?_
            contMDiff_winding := contMDiff_toricWinding
            winding_line := toricWinding_pageLine hT0 h2
            mem_range_line := fun x => mem_range_pageLine hT0 hΨ'
            winding_eq_zero_iff := toricWinding_eq_zero_iff_exists S3
            mfderiv_winding := mfderiv_toricWinding T
            long_eq := fun t => Subtype.ext ((R3 t).trans ?_)
            field_short := fun _ _ => rfl
            field_long := fun _ _ => rfl
            short_period := S1
            long_period := R1
            short_shear := fun t => (S2 t).1
            long_shear := fun t => (R2 t).1
            short_rotation := ⟨1, fun t => (S2 t).2.trans (by push_cast; ring)⟩
            long_rotation := ⟨1, fun t => (R2 t).2.trans (by push_cast; ring)⟩ },
    fun p hp => (pageLine_eventuallyEq hΨ' hp).self_of_nhds,
    fun p hp => pullback_toricForm_add hT0 h hγ hp, fun t => ?_,
    fun x hx => (congrArg (toricForm T x + ·) (h.2 x hx)).trans (add_zero _)⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact contMDiff_pageLine hT0 hψ h2
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact injective_mfderiv_pageLine hT0 hψ h2 hΨ
  · rw [Function.comp_apply, pageCoord_of_lt hΨ' hq, toricHeight,
      cutLog_of_ge (by nlinarith [norm_nonneg q]), mul_zero]
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact form_pageLine hT0 hγ h hγ1 hΨ'
  · rw [pageLine, pageCoord_of_lt hΨ' (by simp), coe_sphereLine (by simp), linePair]
    simp
  · have h3 := notMem_image_shiftBox hT0 h2 hΨ' ((toricWinding_eq_zero_iff_exists S3 _).2 ⟨t, rfl⟩)
    exact (density_eq hT0 hφ _).trans (by rw [h.2 _ h3]; exact add_zero _)

end SeibergWitten.HeegaardPlug
