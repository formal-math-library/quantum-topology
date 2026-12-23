/-
The Spin^c class of the generator of the standard diagram of genus one of the three-sphere.
-/
import Canon.Models.FloerAnalysis.CliffordGradientCurves

/-!
# The class of the generator of the Clifford diagram

With `h = -(x₀ + x₂)` the closed caps `h ≥ 7/10` and `h ≤ 0` are balls about the trajectory
through the crossing `(-1, 0, -1, 0) / √2` and about that through a basepoint with
`x₁ = x₂ = 0 < x₀`.  Adding the rotation of the plane `(x₀, x₂)` where `h` is near its maximum
removes the zeros there; composed with the reflection in `h = 0` it gives a field without zeros.

## Main results

* `FloerAnalysis.CliffordGradient.isGeneratorSpinClass`: every class of the sphere is the class
  of the crossing.
-/

open scoped Manifold ContDiff Topology InnerProductSpace
open Set Metric Real Filter Manifold

noncomputable section

namespace FloerAnalysis.CliffordGradient

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The function `-(x₀ + x₂)`. -/
def slope (x : E4) : ℝ := -(x 0 + x 2)

/-- The rotation of the plane `(x₀, x₂)`. -/
def rotation (x : E4) : E4 := !₂[-x 2, 0, x 0, 0]

/-- The field turned back on the cap about the crossing. -/
def capField (x : E4) : E4 :=
  V x + smoothTransition ((slope x - 4 / 5) * 10) • rotation x

/-- The reflection in `h = 0` of the half `h ≤ 0`. -/
def fold (x : E4) : E4 :=
  x + max 0 (-slope x) • !₂[-1, 0, -1, 0]

theorem continuous_capField : Continuous capField := by
  have := contDiff_V.continuous
  have := (smoothTransition.continuous : Continuous smoothTransition)
  have h : Continuous rotation := by unfold rotation; fun_prop
  unfold capField slope
  fun_prop

theorem continuous_fold : Continuous fold := by
  unfold fold slope; fun_prop

theorem sum_sq_fold (q : S3) :
    fold q 0 ^ 2 + fold q 1 ^ 2 + fold q 2 ^ 2 + fold q 3 ^ 2 = 1 := by
  have h := sum_sq_of_mem_sphere_fin_four q
  rcases le_total (slope q) 0 with hs | hs
  · simp [fold, max_eq_right (neg_nonneg.2 hs)]
    rw [slope]
    linear_combination h
  · simpa [fold, max_eq_left (neg_nonpos.2 hs)] using h

theorem slope_fold_nonneg (x : E4) : 0 ≤ slope (fold x) := by
  simp only [slope, fold, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val]
  rcases le_total (slope x) 0 with hs | hs <;>
    [rw [slope] at hs; rw [slope] at hs] <;>
    [rw [max_eq_right (by linarith)]; rw [max_eq_left (by linarith)]] <;> linarith

theorem fold_eq_self {x : E4} (h : 0 ≤ slope x) : fold x = x := by
  simp [fold, max_eq_left (neg_nonpos.2 h)]

/-- The turned field is tangent to the sphere. -/
theorem inner_capField (q : S3) : (q : E4) 0 * capField q 0 + (q : E4) 1 * capField q 1 +
    (q : E4) 2 * capField q 2 + (q : E4) 3 * capField q 3 = 0 := by
  have h := inner_V q
  simp [capField, rotation]
  linear_combination h

/-- The turned field has no zero on the half `h ≥ 0`. -/
theorem capField_ne_zero {q : S3} (hq : 0 ≤ slope q) : capField q ≠ 0 := by
  intro h
  set r := smoothTransition ((slope q - 4 / 5) * 10) with hr
  have h0 : V q 0 - r * (q : E4) 2 = 0 := by
    have := congrArg (fun v : E4 => v 0) h
    simp [capField, rotation] at this
    rw [hr]
    linarith
  have h1 : V q 1 = 0 := by
    simpa [capField, rotation] using congrArg (fun v : E4 => v 1) h
  have h2 : V q 2 + r * (q : E4) 0 = 0 := by
    simpa [capField, rotation, ← hr] using congrArg (fun v : E4 => v 2) h
  have h3 : V q 3 = 0 := by
    simpa [capField, rotation] using congrArg (fun v : E4 => v 3) h
  have hs := normFst_add_normSnd q
  have hsum := sum_sq_of_mem_sphere_fin_four q
  have hsl : slope q = -((q : E4) 0 + (q : E4) 2) := rfl
  by_cases hh : slope q ≤ 4 / 5
  · rw [show r = 0 from smoothTransition.zero_of_nonpos (by linarith)] at h0 h2
    have hV : V q = 0 := by
      ext i; fin_cases i <;> simp <;> linarith
    rcases (V_eq_zero_iff q).1 hV with ⟨e1, e2, e3⟩ | ⟨e0, e1, e3⟩
    · rcases sq_eq_one_iff.1 (show (q : E4) 0 ^ 2 = 1 by rw [e1, e2, e3] at hsum; linarith)
        with e | e <;> rw [hsl, e, e2] at hh hq <;> linarith
    · rcases sq_eq_one_iff.1 (show (q : E4) 2 ^ 2 = 1 by rw [e0, e1, e3] at hsum; linarith)
        with e | e <;> rw [hsl, e, e0] at hh hq <;> linarith
  rw [not_le] at hh
  have hP0 : 0 ≤ normFst (q : E4) := by rw [normFst]; positivity
  have hQ0 : 0 ≤ normSnd (q : E4) := by rw [normSnd]; positivity
  have hx1 : (q : E4) 1 = 0 := by
    rw [V_apply_one] at h1
    rcases mul_eq_zero.1 (show (normSnd q - speed (normFst q) * (q : E4) 0) * (q : E4) 1 = 0 by
      linarith) with e | e
    · exfalso
      rcases le_or_gt (normFst q) (11 / 20) with hp | hp
      · rw [speed_eq_zero hp] at e; linarith
      · have hx2 : -(17 / 25) ≤ (q : E4) 2 := by
          rw [normSnd] at hQ0 hs
          nlinarith [sq_nonneg ((q : E4) 3)]
        have hx0 : (q : E4) 0 ≤ -(3 / 25) := by rw [hsl] at hh; linarith
        have hn := mul_nonpos_of_nonneg_of_nonpos (speed_nonneg (normFst q))
          (show (q : E4) 0 ≤ 0 by linarith)
        have hQ : normSnd (q : E4) = 0 := by linarith
        rw [hQ, speed_eq_inv_sqrt (by linarith), zero_sub, neg_eq_zero] at e
        rcases mul_eq_zero.1 e with e | e
        · exact inv_ne_zero (sqrt_ne_zero'.2 (by linarith)) e
        · linarith
    · exact e
  have hx3 : (q : E4) 3 = 0 := by
    rw [V_apply_three] at h3
    rcases mul_eq_zero.1 (show (-normFst q + speed (normSnd q) * (q : E4) 2) * (q : E4) 3 = 0 by
      linarith) with e | e
    · exfalso
      rcases le_or_gt (normSnd q) (11 / 20) with hp | hp
      · rw [speed_eq_zero hp] at e; linarith
      · have hx0 : -(17 / 25) ≤ (q : E4) 0 := by
          rw [normFst] at hP0 hs
          nlinarith [sq_nonneg ((q : E4) 1)]
        have hx2 : (q : E4) 2 ≤ -(3 / 25) := by rw [hsl] at hh; linarith
        have hn := mul_nonpos_of_nonneg_of_nonpos (speed_nonneg (normSnd q))
          (show (q : E4) 2 ≤ 0 by linarith)
        have hP : normFst (q : E4) = 0 := by linarith
        rw [hP, speed_eq_inv_sqrt (by linarith), neg_zero, zero_add] at e
        rcases mul_eq_zero.1 e with e | e
        · exact inv_ne_zero (sqrt_ne_zero'.2 (by linarith)) e
        · linarith
    · exact e
  rw [V_apply_zero, hx1, normSnd, hx3] at h0
  rw [V_apply_two, hx3, normFst, hx1] at h2
  rw [hx1, hx3] at hsum
  have hcirc : r = (q : E4) 0 * (q : E4) 2 := by
    linear_combination ((q : E4) 0) * h2 - ((q : E4) 2) * h0 - (r - (q : E4) 0 * (q : E4) 2) * hsum
  have hpos : 0 < r := smoothTransition.pos_of_pos (by linarith)
  rcases le_or_gt (9 / 10) (slope q) with h9 | h9
  · rw [show r = 1 from smoothTransition.one_of_one_le (by linarith)] at hcirc
    nlinarith [sq_nonneg ((q : E4) 0 - (q : E4) 2)]
  · rw [hsl] at h9 hh
    nlinarith

/-- The point of the sphere under the fold. -/
def foldPoint (q : S3) : S3 :=
  ⟨fold q, by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
    simp only [norm_eq_abs, sq_abs, Fin.sum_univ_four]
    exact sum_sq_fold q⟩

/-- The field without zeros equal to the gradient-like field between the two caps. -/
def turnedField (q : S3) : TangentSpace (𝓡 3) q :=
  quatFrame q (SphereVectorField.coeff (fold q) (capField (fold q)))

theorem isRelativeVectorField_turnedField :
    SmoothEulerStructure.IsRelativeVectorField (𝓡 3) turnedField := by
  have hf : Continuous fun q : S3 => fold (q : E4) := continuous_fold.comp continuous_subtype_val
  have hcoeff : ∀ f g : S3 → E4, Continuous f → Continuous g →
      Continuous fun q => SphereVectorField.coeff (f q) (g q) := fun f g hf hg =>
    (SphereVectorField.continuous_coeff.comp (hf.prodMk hg) :)
  have hc := hcoeff _ _ hf (continuous_capField.comp hf)
  refine ⟨continuous_quatFrame.comp (continuous_id.prodMk hc), fun q h => ?_, fun q hq => ?_⟩
  · have h' : SphereVectorField.field capField (foldPoint q) = 0 :=
      (quatFrame (foldPoint q)).map_eq_zero_iff.2 ((quatFrame q).map_eq_zero_iff.1 h)
    exact capField_ne_zero (q := foldPoint q) (slope_fold_nonneg _)
      ((SphereVectorField.field_eq_zero_iff (inner_capField _)).1 h')
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hq
    exact absurd hq (notMem_empty q)

theorem turnedField_eq {q : S3} (h0 : 0 ≤ slope q) (h : slope q ≤ 4 / 5) :
    turnedField q = SphereVectorField.field V q := by
  rw [turnedField, SphereVectorField.field, fold_eq_self h0, capField,
    smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]

/-- The point `(-1, 0, -1, 0) / √2`. -/
def centre : S3 :=
  point (-(1 / √2)) 0 (-(1 / √2)) 0 (by
    rw [neg_sq, div_pow, one_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)

theorem inner_centre (q : S3) :
    ⟪(centre : E4), (q : E4)⟫_ℝ = slope q / √2 := by
  simp [centre, coe_point, slope, PiLp.inner_apply, Fin.sum_univ_four]
  ring

/-- The cap about the trajectory of the crossing. -/
theorem isChartBall_crossingCap :
    HeegaardFloer.IsGeneratorSpinClass.IsChartBall {q : S3 | 7 / 10 ≤ slope q} := by
  have h2 : (1 : ℝ) < √2 := lt_sqrt_of_sq_lt (by norm_num)
  have : {q : S3 | 7 / 10 ≤ slope q} =
      {q : S3 | ⟪((-centre : S3) : E4), (q : E4)⟫_ℝ ≤ -(7 / 10) / √2} := by
    ext q
    simp only [mem_ofPred_eq]
    rw [show ((-centre : S3) : E4) = -(centre : E4) from rfl, inner_neg_left, inner_centre,
      neg_div, neg_le_neg_iff, div_le_div_iff_of_pos_right (by linarith)]
  rw [this]
  refine SphereVectorField.isChartBall_cap _ ?_ ?_
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_lt_one (by linarith)]; linarith

/-- The cap about the trajectory of the basepoint. -/
theorem isChartBall_basepointCap :
    HeegaardFloer.IsGeneratorSpinClass.IsChartBall {q : S3 | slope q ≤ 0} := by
  have : {q : S3 | slope q ≤ 0} = {q : S3 | ⟪(centre : E4), (q : E4)⟫_ℝ ≤ 0} := by
    ext q
    simp only [mem_ofPred_eq]
    rw [inner_centre, div_le_iff₀ (by positivity), zero_mul]
  rw [this]
  exact SphereVectorField.isChartBall_cap _ (by norm_num) (by norm_num)

variable {γ : ℝ → S3} (hγ : IsMIntegralCurve γ (SphereVectorField.field V))
  (h0 : normFst (γ 0) = normSnd (γ 0))

include hγ h0

omit h0 in
/-- The trajectory of a crossing stays in `h ≥ 1`. -/
theorem one_le_slope (hl : γ 0 ∈ lowerPoints) (hu : γ 0 ∈ upperPoints) (t : ℝ) :
    1 ≤ slope (γ t) := by
  obtain ⟨h3, h2⟩ := coord_two_neg hγ hl.2.1 hl.2.2 t
  obtain ⟨h1, h0'⟩ := coord_zero_neg hγ hu.2.1 hu.2.2 t
  have hs := sum_sq_of_mem_sphere_fin_four (γ t)
  rw [h1, h3] at hs
  rw [slope]
  nlinarith [mul_pos_of_neg_of_neg h0' h2]

/-- The trajectory through `x₁ = x₂ = 0 < x₀` of the torus keeps away from `h = 0`. -/
theorem exists_slope_le (h1 : (γ 0 : E4) 1 = 0) (h2 : (γ 0 : E4) 2 = 0) (h00 : 0 < (γ 0 : E4) 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, slope (γ t) ≤ -δ := by
  have hP := normFst_eq hγ h0
  have hQ := normSnd_eq hγ h0
  have hx1 := fun t => LinearEquation.eq_zero (continuous_coeff_one hγ) (hasDerivAt_coord_one hγ)
    h1 t
  have hx0 : ∀ t, 0 < (γ t : E4) 0 := fun t => by
    have h := LinearEquation.neg_of_neg (x := fun t => -(γ t : E4) 0) (continuous_normSnd hγ)
      (fun t => (hasDerivAt_coord_zero hγ hx1 t).neg.congr_deriv (by ring))
      (t₀ := 0) (neg_lt_zero.2 h00) t
    linarith
  have hx0' : ∀ t, (γ t : E4) 0 = √(profile t) := fun t => by
    rw [← hP t, normFst, hx1 t]
    simp [sqrt_sq_eq_abs, abs_of_pos (hx0 t)]
  have hx3 : ∀ t, (γ t : E4) 3 ≠ 0 := fun t h => by
    have h3 := LinearEquation.eq_zero (continuous_coeff_three hγ) (hasDerivAt_coord_three hγ) h 0
    have := hQ 0
    rw [normSnd, h2, h3, profile_zero] at this
    norm_num at this
  -- the coordinate `x₂` times the inverse length of `(x₂, x₃)` decreases
  let E : ℝ → ℝ := fun t => √(1 + exp (2 * t))
  let y : ℝ → ℝ := fun t => (γ t : E4) 2 * E t
  have hE0 : ∀ t, 0 < E t := fun t => sqrt_pos.2 (by positivity)
  have hE : ∀ t, HasDerivAt E (profile t * E t) t := fun t => by
    have h : HasDerivAt (fun t => 1 + exp (2 * t)) (exp (2 * t) * 2) t :=
      (((hasDerivAt_id t).const_mul 2).exp.const_add 1).congr_deriv (by simp)
    refine (h.sqrt (by positivity)).congr_deriv ?_
    have hs := sq_sqrt (show (0 : ℝ) ≤ 1 + exp (2 * t) by positivity)
    have hne := (hE0 t).ne'
    simp only [E, profile_eq] at hne ⊢
    field_simp
    linear_combination -hs
  have hy : ∀ t, HasDerivAt y (-(speed (normSnd (γ t)) * (γ t : E4) 3 ^ 2) * E t) t := fun t => by
    refine ((hasDerivAt_coord hγ 2 t).mul (hE t)).congr_deriv ?_
    rw [V_apply_two, hP t]
    ring
  have hanti : Antitone y := by
    refine antitone_of_hasDerivAt_nonpos hy fun t => ?_
    have := mul_nonneg (mul_nonneg (speed_nonneg (normSnd (γ t))) (sq_nonneg ((γ t : E4) 3)))
      (hE0 t).le
    simp only [Pi.zero_apply]
    linarith
  have hy0 : y 0 = 0 := by simp [y, h2]
  have hconst : ∀ t, 0 ≤ t → y t = 0 := fun t ht => by
    rcases ht.eq_or_lt with rfl | ht
    · exact hy0
    obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope y
      (fun t => -(speed (normSnd (γ t)) * (γ t : E4) 3 ^ 2) * E t) ht
      (fun s _ => (hy s).continuousAt.continuousWithinAt) fun s _ => hy s
    rw [speed_eq_zero (by rw [hQ]; linarith [half_le_profile hs.1.le]), hy0] at he
    simp only [zero_mul, neg_zero, sub_zero] at he
    rcases div_eq_zero_iff.1 he.symm with h | h <;> linarith
  have hpos : 0 < y (-1) := by
    refine lt_of_le_of_ne (hy0 ▸ hanti (by norm_num : (-1 : ℝ) ≤ 0)) fun he => ?_
    have hz : ∀ s ∈ Ioo (-1 : ℝ) 0, y s = 0 := fun s hs =>
      le_antisymm (he ▸ hanti hs.1.le) (hy0 ▸ hanti hs.2.le)
    have hd : HasDerivAt y 0 (-(3 / 4)) :=
      (hasDerivAt_const _ (0 : ℝ)).congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) hz)
    have hzero := (hy (-(3 / 4))).unique hd
    have hbig : 3 / 4 ≤ normSnd (γ (-(3 / 4))) := by
      rw [hQ, profile]
      have h1 : exp (2 * -(3 / 4)) ≤ 1 / 3 := by
        rw [show (2 : ℝ) * -(3 / 4) = -(3 / 2) by norm_num, exp_neg, one_div]
        refine inv_anti₀ (by norm_num) ?_
        linarith [quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num)]
      have := exp_pos (2 * -(3 / 4 : ℝ))
      rw [sub_sub_cancel, inv_eq_one_div, le_div_iff₀ (by positivity)]
      linarith
    rcases mul_eq_zero.1 hzero with h | h
    · rcases mul_eq_zero.1 (neg_eq_zero.1 h) with h | h
      · rw [speed_eq_inv_sqrt hbig] at h
        exact inv_ne_zero (sqrt_ne_zero'.2 (by linarith)) h
      · exact hx3 _ (pow_eq_zero_iff two_ne_zero |>.1 h)
    · exact (hE0 _).ne' h
  refine ⟨min (√(profile (-1))) (y (-1) / √2),
    lt_min (sqrt_pos.2 (profile_pos _)) (by positivity), fun t => ?_⟩
  have h2' : 0 ≤ (γ t : E4) 2 := by
    have hyt : 0 ≤ y t := by
      rcases le_or_gt t 0 with ht | ht
      · exact hy0 ▸ hanti ht
      · rw [hconst t ht.le]
    exact (mul_nonneg_iff_of_pos_right (hE0 t)).1 hyt
  rw [slope, neg_le_neg_iff]
  rcases le_or_gt t (-1) with ht | ht
  · refine (min_le_right _ _).trans ?_
    have hE2 : E t ≤ √2 := sqrt_le_sqrt (by
      linarith [exp_le_one_iff.2 (show 2 * t ≤ 0 by linarith)])
    have : y (-1) ≤ (γ t : E4) 2 * √2 :=
      (hanti ht).trans (mul_le_mul_of_nonneg_left hE2 h2')
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos (hx0 t) (show (0 : ℝ) < √2 by positivity)]
  · refine (min_le_left _ _).trans ?_
    have hmono : profile (-1) ≤ profile t := by
      rw [profile, profile]
      have := exp_le_exp.2 (show 2 * (-1 : ℝ) ≤ 2 * t by linarith)
      have h4 := exp_pos (2 * (-1 : ℝ))
      linarith [inv_anti₀ (by linarith) (show 1 + exp (2 * (-1 : ℝ)) ≤ 1 + exp (2 * t) by linarith)]
    linarith [sqrt_le_sqrt hmono, hx0' t]

omit hγ h0

/-- Every class of the sphere is the class of the crossing of two circles as in
`FloerAnalysis.CliffordGradient.isCompatibleField`, for a basepoint with `x₁ = x₂ = 0 < x₀` on
the torus. -/
theorem isGeneratorSpinClass {α β : Fin 1 → Circle → S3} (hα : range (α 0) = lowerPoints)
    (hβ : range (β 0) = upperPoints) {z : S3} (hz : normFst z = normSnd z)
    (hz1 : (z : E4) 1 = 0) (hz2 : (z : E4) 2 = 0) (hz0 : 0 < (z : E4) 0) {x : Fin 1 → S3}
    (hxl : x 0 ∈ lowerPoints) (hxu : x 0 ∈ upperPoints)
    (s : Manifold.VectorFieldClass (𝓡 3) S3) :
    HeegaardFloer.IsGeneratorSpinClass {q : S3 | normFst q ≤ normSnd q}
      {q : S3 | normSnd q ≤ normFst q} α β z x s := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : CompactSpace S3 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have hw := (SphereVectorField.contMDiff_field inner_V contDiff_V).of_le (m := 1) (by simp)
  obtain ⟨γ₀, rfl, hγ₀⟩ := exists_isMIntegralCurve_of_compactSpace hw z
  obtain ⟨γ, hx, hγ⟩ := exists_isMIntegralCurve_of_compactSpace hw (x 0)
  obtain ⟨δ, hδ, hle⟩ := exists_slope_le hγ₀ hz hz1 hz2 hz0
  have hcont : Continuous fun q : S3 => slope q := by unfold slope; fun_prop
  refine ⟨SphereVectorField.field V, isCompatibleField hα hβ, {q : S3 | slope q ≤ 0},
    fun _ => {q : S3 | 7 / 10 ≤ slope q}, γ₀, fun _ => γ, isChartBall_basepointCap,
    fun _ => isChartBall_crossingCap, fun _ => ?_, fun i j h => absurd (Subsingleton.elim i j) h,
    ⟨hγ₀, rfl, ?_⟩, fun k => ⟨hγ, by rw [Subsingleton.elim k 0]; exact hx, ?_⟩, turnedField,
    isRelativeVectorField_turnedField, fun q hq => ?_, ?_⟩
  · refine disjoint_left.2 fun q (h : slope q ≤ 0) (h' : 7 / 10 ≤ slope q) => ?_
    linarith
  · refine (closure_minimal (t := {q : S3 | slope q ≤ -δ}) (range_subset_iff.2 hle)
      (isClosed_le hcont continuous_const)).trans (Subset.trans (fun q (hq : slope q ≤ -δ) => ?_)
        (interior_maximal (t := {q : S3 | slope q < 0}) (fun q (hq : slope q < 0) => hq.le)
          (isOpen_lt hcont continuous_const)))
    exact lt_of_le_of_lt hq (by linarith)
  · refine (closure_minimal (t := {q : S3 | 1 ≤ slope q}) (range_subset_iff.2 ?_)
      (isClosed_le continuous_const hcont)).trans (Subset.trans (fun q (hq : 1 ≤ slope q) => ?_)
        (interior_maximal (t := {q : S3 | 7 / 10 < slope q})
          (fun q (hq : 7 / 10 < slope q) => hq.le) (isOpen_lt continuous_const hcont)))
    · exact fun t => one_le_slope hγ (by rw [hx]; exact hxl)
        (by rw [hx]; exact hxu) t
    · exact lt_of_lt_of_le (by norm_num) hq
  · simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_le] at hq
    exact turnedField_eq hq.1.le (by linarith [hq.2 0])
  · exact SphereVectorField.subsingleton_vectorFieldClass.elim _ _

theorem exists_circle {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1 / 2) :
    ∃ u : Circle, (u : ℂ).re / √2 = a ∧ (u : ℂ).im / √2 = b := by
  refine ⟨⟨⟨√2 * a, √2 * b⟩, mem_sphere_zero_iff_norm.2 ?_⟩, by simp, by simp⟩
  rw [Complex.norm_def, Complex.normSq_mk, sqrt_eq_one]
  linear_combination 2 * h + (a ^ 2 + b ^ 2) * sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)

theorem lowerPoints_coord_iff (q : S3) :
    q ∈ lowerPoints ↔ (q : E4) 2 = -(1 / √2) ∧ (q : E4) 3 = 0 := by
  have h := sum_sq_of_mem_sphere_fin_four q
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : 0 < 1 / √2 := by positivity
  simp only [lowerPoints, mem_ofPred_eq, normFst, normSnd]
  refine ⟨fun ⟨e, h3, hn⟩ => ⟨?_, h3⟩, fun ⟨e, h3⟩ => ⟨?_, h3, by linarith⟩⟩
  · rw [h3] at e h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (q : E4) 2 ^ 2 = (1 / √2) ^ 2 by linarith) with
      h' | h'
    · linarith
    · exact h'
  · rw [e, h3, neg_sq] at h
    rw [e, h3, neg_sq]
    linarith

theorem upperPoints_coord_iff (q : S3) :
    q ∈ upperPoints ↔ (q : E4) 0 = -(1 / √2) ∧ (q : E4) 1 = 0 := by
  have h := sum_sq_of_mem_sphere_fin_four q
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hs : 0 < 1 / √2 := by positivity
  simp only [upperPoints, mem_ofPred_eq, normFst, normSnd]
  refine ⟨fun ⟨e, h1, hn⟩ => ⟨?_, h1⟩, fun ⟨e, h1⟩ => ⟨?_, h1, by linarith⟩⟩
  · rw [h1] at e h
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (q : E4) 0 ^ 2 = (1 / √2) ^ 2 by linarith) with
      h' | h'
    · linarith
    · exact h'
  · rw [e, h1, neg_sq] at h
    rw [e, h1, neg_sq]
    linarith

/-- On the torus `x₀² + x₁² = x₂² + x₃²` let `α` be the circle where `(x₂, x₃) = (-1, 0) / √2`,
`β` the circle where `(x₀, x₁) = (-1, 0) / √2`, `x` their crossing and `z` the point
`(1, 0, 0, -1) / √2`: every class of the sphere is `s_z(x)`. -/
theorem isGeneratorSpinClass_of_coe {α β : Fin 1 → Circle → S3}
    (hα : ∀ u : Circle, (α 0 u : E4) = !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -(1 / √2), 0])
    (hβ : ∀ u : Circle, (β 0 u : E4) = !₂[-(1 / √2), 0, (u : ℂ).re / √2, (u : ℂ).im / √2])
    {z : S3} (hz : (z : E4) = !₂[1 / √2, 0, 0, -(1 / √2)]) {x : Fin 1 → S3}
    (hx : (x 0 : E4) = !₂[-(1 / √2), 0, -(1 / √2), 0])
    (s : Manifold.VectorFieldClass (𝓡 3) S3) :
    HeegaardFloer.IsGeneratorSpinClass {q : S3 | normFst q ≤ normSnd q}
      {q : S3 | normSnd q ≤ normFst q} α β z x s := by
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine isGeneratorSpinClass ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · refine subset_antisymm (range_subset_iff.2 fun u => ?_) fun q hq => ?_
    · rw [lowerPoints_coord_iff, hα]; simp
    · obtain ⟨e2, e3⟩ := (lowerPoints_coord_iff q).1 hq
      have h := sum_sq_of_mem_sphere_fin_four q
      rw [e2, e3] at h
      obtain ⟨u, hu, hu'⟩ := exists_circle (a := (q : E4) 0) (b := (q : E4) 1) (by
        rw [neg_sq, h2] at h; linarith)
      exact ⟨u, Subtype.ext (by rw [hα]; ext i; fin_cases i <;> simp [hu, hu', e2, e3])⟩
  · refine subset_antisymm (range_subset_iff.2 fun u => ?_) fun q hq => ?_
    · rw [upperPoints_coord_iff, hβ]; simp
    · obtain ⟨e0, e1⟩ := (upperPoints_coord_iff q).1 hq
      have h := sum_sq_of_mem_sphere_fin_four q
      rw [e0, e1] at h
      obtain ⟨u, hu, hu'⟩ := exists_circle (a := (q : E4) 2) (b := (q : E4) 3) (by
        rw [neg_sq, h2] at h; linarith)
      exact ⟨u, Subtype.ext (by rw [hβ]; ext i; fin_cases i <;> simp [hu, hu', e0, e1])⟩
  · simp [hz, normFst, normSnd]
  · simp [hz]
  · simp [hz]
  · simp [hz]
  · rw [lowerPoints_coord_iff, hx]; simp
  · rw [upperPoints_coord_iff, hx]; simp

end FloerAnalysis.CliffordGradient
