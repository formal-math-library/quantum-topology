/-
The trajectories of the Clifford gradient-like field and its compatibility with the diagram.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereCurve
import Canon.Lemmas.Manifold.IntegralCurve.Compact
import Canon.Models.FloerAnalysis.CliffordGradientZeros

/-!
# The trajectories of the Clifford gradient-like field

A trajectory through the torus has `P = e^{2t} / (1 + e^{2t})`.  It tends backwards to
`(0, 0, -1, 0)` exactly from the circle `x₃ = 0 > x₂` of the torus, and forwards to `(-1, 0, 0, 0)`
exactly from the circle `x₁ = 0 > x₀`.

## Main results

* `FloerAnalysis.CliffordGradient.isCompatibleField`: the field is compatible with the diagram.
-/

open scoped Manifold ContDiff Topology
open Set Metric Real Filter Manifold

noncomputable section

namespace FloerAnalysis.CliffordGradient

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A point of the sphere from its coordinates. -/
def point (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) : S3 :=
  ⟨!₂[a, b, c, d], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, sqrt_eq_one]
    simp [Fin.sum_univ_four]
    linarith⟩

theorem coe_point (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    (point a b c d h : E4) = !₂[a, b, c, d] := rfl

/-- The circle of the torus whose points flow from the lower saddle. -/
def lowerPoints : Set S3 :=
  {q | normFst q = normSnd q ∧ (q : E4) 3 = 0 ∧ (q : E4) 2 < 0}

/-- The circle of the torus whose points flow to the upper saddle. -/
def upperPoints : Set S3 :=
  {q | normFst q = normSnd q ∧ (q : E4) 1 = 0 ∧ (q : E4) 0 < 0}

/-- The value of `P` along a trajectory that is on the torus at time `0`. -/
def profile (t : ℝ) : ℝ := 1 - (1 + exp (2 * t))⁻¹

theorem profile_eq (t : ℝ) : profile t = exp (2 * t) / (1 + exp (2 * t)) := by
  have := exp_pos (2 * t)
  rw [profile]
  field_simp
  ring

theorem profile_pos (t : ℝ) : 0 < profile t := by
  rw [profile_eq]; positivity

theorem profile_lt_one (t : ℝ) : profile t < 1 := by
  have := exp_pos (2 * t)
  rw [profile]
  linarith [inv_pos.2 (show (0 : ℝ) < 1 + exp (2 * t) by linarith)]

theorem hasDerivAt_profile (t : ℝ) :
    HasDerivAt profile (2 * profile t * (1 - profile t)) t := by
  have he := exp_pos (2 * t)
  have h : HasDerivAt (fun t => 1 + exp (2 * t)) (exp (2 * t) * 2) t :=
    (((hasDerivAt_id t).const_mul 2).exp.const_add 1).congr_deriv (by simp)
  refine ((h.inv (by linarith)).const_sub 1).congr_deriv ?_
  rw [profile]
  field_simp
  ring

theorem profile_zero : profile 0 = 1 / 2 := by
  norm_num [profile]

theorem profile_le_half {t : ℝ} (ht : t ≤ 0) : profile t ≤ 1 / 2 := by
  have h := exp_le_one_iff.2 (show 2 * t ≤ 0 by linarith)
  rw [profile_eq, div_le_iff₀ (by positivity)]
  linarith

theorem half_le_profile {t : ℝ} (ht : 0 ≤ t) : 1 / 2 ≤ profile t := by
  have h := one_le_exp (show 0 ≤ 2 * t by linarith)
  rw [profile_eq, le_div_iff₀ (by positivity)]
  linarith

theorem tendsto_profile_atBot : Tendsto profile atBot (𝓝 0) := by
  have h : Tendsto (fun t => 1 + exp (2 * t)) atBot (𝓝 (1 + 0)) :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2))).const_add 1
  exact (show Tendsto (fun t => 1 - (1 + exp (2 * t))⁻¹) atBot (𝓝 0) by
    simpa using (h.inv₀ (by norm_num)).const_sub 1)

theorem tendsto_profile_atTop : Tendsto profile atTop (𝓝 1) := by
  have h : Tendsto (fun t => 1 + exp (2 * t)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
  exact (show Tendsto (fun t => 1 - (1 + exp (2 * t))⁻¹) atTop (𝓝 1) by
    simpa using h.inv_tendsto_atTop.const_sub 1)

variable {γ : ℝ → S3} (hγ : IsMIntegralCurve γ (SphereVectorField.field V))

include hγ

theorem continuous_coord (i : Fin 4) : Continuous fun t => (γ t : E4) i :=
  continuous_iff_continuousAt.2 fun t =>
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t
      (SphereVectorField.hasDerivAt_coe inner_V hγ t)).continuousAt

/-- The velocity of a coordinate. -/
theorem hasDerivAt_coord (i : Fin 4) (t : ℝ) :
    HasDerivAt (fun t => (γ t : E4) i) (V (γ t) i) t :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt t
    (SphereVectorField.hasDerivAt_coe inner_V hγ t)

theorem continuous_normFst : Continuous fun t => normFst (γ t) :=
  contDiff_normFst.continuous.comp (continuous_iff_continuousAt.2 fun t =>
    (SphereVectorField.hasDerivAt_coe inner_V hγ t).continuousAt)

theorem continuous_normSnd : Continuous fun t => normSnd (γ t) :=
  contDiff_normSnd.continuous.comp (continuous_iff_continuousAt.2 fun t =>
    (SphereVectorField.hasDerivAt_coe inner_V hγ t).continuousAt)

/-- On a trajectory through the torus `P` is the profile. -/
theorem normFst_eq (h0 : normFst (γ 0) = normSnd (γ 0)) (t : ℝ) :
    normFst (γ t) = profile t := by
  have hP : ∀ t, HasDerivAt (fun t => normFst (γ t))
      (2 * normFst (γ t) * (1 - normFst (γ t))) t := fun t => by
    refine (((hasDerivAt_coord hγ 0 t).pow 2).add ((hasDerivAt_coord hγ 1 t).pow 2)).congr_deriv ?_
    have hs := normFst_add_normSnd (γ t)
    have hf := sum_fst (γ t : E4)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    linear_combination 2 * hf + (2 * normFst (γ t)) * hs
  have hd : ∀ t, HasDerivAt (fun t => normFst (γ t) - profile t)
      (2 * (1 - normFst (γ t) - profile t) * (normFst (γ t) - profile t)) t := fun t =>
    ((hP t).sub (hasDerivAt_profile t)).congr_deriv (by ring)
  have hk : Continuous fun t => 2 * (1 - normFst (γ t) - profile t) := by
    have := continuous_normFst hγ
    have : Continuous profile :=
      continuous_iff_continuousAt.2 fun t => (hasDerivAt_profile t).continuousAt
    fun_prop
  have h := LinearEquation.eq_zero hk hd (t₀ := 0)
    (by rw [profile_zero]; linarith [normFst_add_normSnd (γ 0)]) t
  linarith

theorem normSnd_eq (h0 : normFst (γ 0) = normSnd (γ 0)) (t : ℝ) :
    normSnd (γ t) = 1 - profile t := by
  rw [← normFst_eq hγ h0 t]
  linarith [normFst_add_normSnd (γ t)]

/-- The equation of the last coordinate. -/
theorem hasDerivAt_coord_three (t : ℝ) : HasDerivAt (fun t => (γ t : E4) 3)
    ((-normFst (γ t) + speed (normSnd (γ t)) * (γ t : E4) 2) * (γ t : E4) 3) t :=
  (hasDerivAt_coord hγ 3 t).congr_deriv (by rw [V_apply_three]; ring)

theorem continuous_coeff_three :
    Continuous fun t => -normFst (γ t) + speed (normSnd (γ t)) * (γ t : E4) 2 :=
  (continuous_normFst hγ).neg.add
    ((continuous_speed.comp (continuous_normSnd hγ)).mul (continuous_coord hγ 2))

/-- The equation of the second coordinate. -/
theorem hasDerivAt_coord_one (t : ℝ) : HasDerivAt (fun t => (γ t : E4) 1)
    ((normSnd (γ t) - speed (normFst (γ t)) * (γ t : E4) 0) * (γ t : E4) 1) t :=
  (hasDerivAt_coord hγ 1 t).congr_deriv (by rw [V_apply_one]; ring)

theorem continuous_coeff_one :
    Continuous fun t => normSnd (γ t) - speed (normFst (γ t)) * (γ t : E4) 0 :=
  (continuous_normSnd hγ).sub
    ((continuous_speed.comp (continuous_normFst hγ)).mul (continuous_coord hγ 0))

theorem hasDerivAt_coord_two (h : ∀ t, (γ t : E4) 3 = 0) (t : ℝ) :
    HasDerivAt (fun t => (γ t : E4) 2) ((-normFst (γ t)) * (γ t : E4) 2) t :=
  (hasDerivAt_coord hγ 2 t).congr_deriv (by rw [V_apply_two, h t]; ring)

theorem hasDerivAt_coord_zero (h : ∀ t, (γ t : E4) 1 = 0) (t : ℝ) :
    HasDerivAt (fun t => (γ t : E4) 0) (normSnd (γ t) * (γ t : E4) 0) t :=
  (hasDerivAt_coord hγ 0 t).congr_deriv (by rw [V_apply_zero, h t]; ring)

/-- A trajectory from `x₃ = 0 > x₂` stays there. -/
theorem coord_two_neg (h3 : (γ 0 : E4) 3 = 0) (h2 : (γ 0 : E4) 2 < 0) (t : ℝ) :
    (γ t : E4) 3 = 0 ∧ (γ t : E4) 2 < 0 := by
  have h := fun t => LinearEquation.eq_zero (continuous_coeff_three hγ) (hasDerivAt_coord_three hγ)
    h3 t
  exact ⟨h t, LinearEquation.neg_of_neg (continuous_normFst hγ).neg
    (hasDerivAt_coord_two hγ h) h2 t⟩

/-- A trajectory from `x₁ = 0 > x₀` stays there. -/
theorem coord_zero_neg (h1 : (γ 0 : E4) 1 = 0) (h0 : (γ 0 : E4) 0 < 0) (t : ℝ) :
    (γ t : E4) 1 = 0 ∧ (γ t : E4) 0 < 0 := by
  have h := fun t => LinearEquation.eq_zero (continuous_coeff_one hγ) (hasDerivAt_coord_one hγ)
    h1 t
  exact ⟨h t, LinearEquation.neg_of_neg (continuous_normSnd hγ) (hasDerivAt_coord_zero hγ h) h0 t⟩

omit hγ

/-- The limits of the coordinates give that of the points. -/
theorem tendsto_point {l : Filter ℝ} {a b c d : ℝ} {h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1}
    (h0 : Tendsto (fun t => (γ t : E4) 0) l (𝓝 a)) (h1 : Tendsto (fun t => (γ t : E4) 1) l (𝓝 b))
    (h2 : Tendsto (fun t => (γ t : E4) 2) l (𝓝 c)) (h3 : Tendsto (fun t => (γ t : E4) 3) l (𝓝 d)) :
    Tendsto γ l (𝓝 (point a b c d h)) := by
  rw [tendsto_subtype_rng, coe_point]
  have hp : Tendsto (fun t => fun i => (γ t : E4) i) l (𝓝 ![a, b, c, d]) :=
    tendsto_pi_nhds.2 fun i => by fin_cases i <;> assumption
  exact ((PiLp.continuous_toLp 2 _).tendsto _).comp hp

/-- The coordinates of a limit. -/
theorem tendsto_coord {l : Filter ℝ} {p : S3} (h : Tendsto γ l (𝓝 p)) (i : Fin 4) :
    Tendsto (fun t => (γ t : E4) i) l (𝓝 ((p : E4) i)) :=
  ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) i).continuous.tendsto _).comp
    ((continuous_subtype_val.tendsto p).comp h)

theorem abs_le_sqrt {a b p : ℝ} (h : a ^ 2 + b ^ 2 = p) : |a| ≤ √p := by
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (by nlinarith)

/-- The lower circle is the set of points of the torus that flow from the lower saddle. -/
theorem mem_lowerPoints_iff {q : S3} (hq : normFst q = normSnd q) :
    q ∈ lowerPoints ↔ ∃ γ : ℝ → S3, IsMIntegralCurve γ (SphereVectorField.field V) ∧ γ 0 = q ∧
      Tendsto γ atBot (𝓝 (point 0 0 (-1) 0 (by norm_num))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  constructor
  · rintro ⟨-, h3, h2⟩
    have : CompactSpace S3 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    obtain ⟨γ, rfl, hγ⟩ := exists_isMIntegralCurve_of_compactSpace
      ((SphereVectorField.contMDiff_field inner_V contDiff_V).of_le (by simp)) q
    refine ⟨γ, hγ, rfl, ?_⟩
    have hP := normFst_eq hγ hq
    have hb := fun t => coord_two_neg hγ h3 h2 t
    have hsqrt : Tendsto (fun t => √(profile t)) atBot (𝓝 0) := by
      simpa using tendsto_profile_atBot.sqrt
    refine tendsto_point ?_ ?_ ?_ ?_
    · exact squeeze_zero_norm (fun t => (abs_le_sqrt (hP t)).trans_eq rfl) hsqrt
    · exact squeeze_zero_norm (fun t => (abs_le_sqrt
        (show (γ t : E4) 1 ^ 2 + (γ t : E4) 0 ^ 2 = profile t by
          rw [← hP t, normFst]; ring)).trans_eq rfl) hsqrt
    · have : (fun t => (γ t : E4) 2) = fun t => -√(1 - profile t) := funext fun t => by
        rw [← normSnd_eq hγ hq t, normSnd, (hb t).1, eq_neg_iff_add_eq_zero]
        simp [sqrt_sq_eq_abs, abs_of_neg (hb t).2]
      rw [this]
      simpa using (tendsto_profile_atBot.const_sub 1).sqrt.neg
    · simp [fun t => (hb t).1]
  · rintro ⟨γ, hγ, rfl, hlim⟩
    have h2 : Tendsto (fun t => (γ t : E4) 2) atBot (𝓝 (-1)) := by
      simpa [coe_point] using tendsto_coord hlim 2
    have hneg : ∀ᶠ t in atBot, (γ t : E4) 2 < 0 := h2.eventually (Iio_mem_nhds (by norm_num))
    have h3 := LinearEquation.eq_zero_of_tendsto_atBot (continuous_coeff_three hγ)
      (hasDerivAt_coord_three hγ) (by simpa [coe_point] using tendsto_coord hlim 3)
      (hneg.mono fun t ht => by
        have h1 := speed_nonneg (normSnd (γ t))
        have h4 : 0 ≤ normFst (γ t) := by rw [normFst]; positivity
        nlinarith)
    obtain ⟨t, ht⟩ := hneg.exists
    exact ⟨hq, h3 0, LinearEquation.neg_of_neg (continuous_normFst hγ).neg
      (hasDerivAt_coord_two hγ h3) ht 0⟩

/-- The upper circle is the set of points of the torus that flow to the upper saddle. -/
theorem mem_upperPoints_iff {q : S3} (hq : normFst q = normSnd q) :
    q ∈ upperPoints ↔ ∃ γ : ℝ → S3, IsMIntegralCurve γ (SphereVectorField.field V) ∧ γ 0 = q ∧
      Tendsto γ atTop (𝓝 (point (-1) 0 0 0 (by norm_num))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  constructor
  · rintro ⟨-, h1, h0⟩
    have : CompactSpace S3 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
    obtain ⟨γ, rfl, hγ⟩ := exists_isMIntegralCurve_of_compactSpace
      ((SphereVectorField.contMDiff_field inner_V contDiff_V).of_le (by simp)) q
    refine ⟨γ, hγ, rfl, ?_⟩
    have hP := normFst_eq hγ hq
    have hQ := normSnd_eq hγ hq
    have hb := fun t => coord_zero_neg hγ h1 h0 t
    have hsqrt : Tendsto (fun t => √(1 - profile t)) atTop (𝓝 0) := by
      simpa using (tendsto_profile_atTop.const_sub 1).sqrt
    refine tendsto_point ?_ ?_ ?_ ?_
    · have : (fun t => (γ t : E4) 0) = fun t => -√(profile t) := funext fun t => by
        rw [← hP t, normFst, (hb t).1, eq_neg_iff_add_eq_zero]
        simp [sqrt_sq_eq_abs, abs_of_neg (hb t).2]
      rw [this]
      simpa using tendsto_profile_atTop.sqrt.neg
    · simp [fun t => (hb t).1]
    · exact squeeze_zero_norm (fun t => (abs_le_sqrt (hQ t)).trans_eq rfl) hsqrt
    · exact squeeze_zero_norm (fun t => (abs_le_sqrt
        (show (γ t : E4) 3 ^ 2 + (γ t : E4) 2 ^ 2 = 1 - profile t by
          rw [← hQ t, normSnd]; ring)).trans_eq rfl) hsqrt
  · rintro ⟨γ, hγ, rfl, hlim⟩
    have h0 : Tendsto (fun t => (γ t : E4) 0) atTop (𝓝 (-1)) := by
      simpa [coe_point] using tendsto_coord hlim 0
    have hneg : ∀ᶠ t in atTop, (γ t : E4) 0 < 0 := h0.eventually (Iio_mem_nhds (by norm_num))
    have h1 := LinearEquation.eq_zero_of_tendsto_atTop (continuous_coeff_one hγ)
      (hasDerivAt_coord_one hγ) (by simpa [coe_point] using tendsto_coord hlim 1)
      (hneg.mono fun t ht => by
        have h1 := speed_nonneg (normFst (γ t))
        have h4 : 0 ≤ normSnd (γ t) := by rw [normSnd]; positivity
        nlinarith)
    obtain ⟨t, ht⟩ := hneg.exists
    exact ⟨hq, h1 0, LinearEquation.neg_of_neg (continuous_normSnd hγ)
      (hasDerivAt_coord_zero hγ h1) ht 0⟩

/-- The four zeros. -/
theorem field_eq_zero_iff (q : S3) : SphereVectorField.field V q = 0 ↔
    (q = point 0 0 1 0 (by norm_num) ∨ q = point 0 0 (-1) 0 (by norm_num)) ∨
      q = point 1 0 0 0 (by norm_num) ∨ q = point (-1) 0 0 0 (by norm_num) := by
  rw [SphereVectorField.field_eq_zero_iff (inner_V q), V_eq_zero_iff]
  have hs := sum_sq_of_mem_sphere_fin_four q
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h0, h1, h3⟩)
    · rcases sq_eq_one_iff.1 (show (q : E4) 0 ^ 2 = 1 by rw [h1, h2, h3] at hs; linarith) with h | h
      · refine Or.inr (Or.inl (Subtype.ext ?_))
        ext i; fin_cases i <;> simp [coe_point, *]
      · refine Or.inr (Or.inr (Subtype.ext ?_))
        ext i; fin_cases i <;> simp [coe_point, *]
    · rcases sq_eq_one_iff.1 (show (q : E4) 2 ^ 2 = 1 by rw [h0, h1, h3] at hs; linarith) with h | h
      · refine Or.inl (Or.inl (Subtype.ext ?_))
        ext i; fin_cases i <;> simp [coe_point, *]
      · refine Or.inl (Or.inr (Subtype.ext ?_))
        ext i; fin_cases i <;> simp [coe_point, *]
  · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp [coe_point]

/-- The field is compatible with the two solid tori, a lower circle on `x₃ = 0 > x₂` and an upper
circle on `x₁ = 0 > x₀`. -/
theorem isCompatibleField {α β : Fin 1 → Circle → S3} (hα : range (α 0) = lowerPoints)
    (hβ : range (β 0) = upperPoints) :
    HeegaardFloer.IsGeneratorSpinClass.IsCompatibleField {q : S3 | normFst q ≤ normSnd q}
      {q : S3 | normSnd q ≤ normFst q} α β (SphereVectorField.field V) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  refine ⟨SphereVectorField.contMDiff_field inner_V contDiff_V, point 0 0 1 0 (by norm_num),
    point 1 0 0 0 (by norm_num), fun _ => point 0 0 (-1) 0 (by norm_num),
    fun _ => point (-1) 0 0 0 (by norm_num), fun q => height q, 0, ?_, ?_,
    fun i j _ => Subsingleton.elim i j, fun i j _ => Subsingleton.elim i j, ?_, ?_, fun q => ?_,
    ⟨?_, fun _ => ?_, fun _ => ?_, ?_⟩, ?_, fun q hq => ?_,
    ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩, fun i => ?_, fun i => ?_⟩
  · rintro q (rfl | ⟨i, rfl⟩) <;>
      simp [coe_point, normFst, normSnd]
  · rintro q (rfl | ⟨i, rfl⟩) <;>
      simp [coe_point, normFst, normSnd]
  · rintro ⟨i, h⟩
    have := congrArg (fun q : S3 => (q : E4) 2) h
    simp [coe_point] at this
    norm_num at this
  · rintro ⟨i, h⟩
    have := congrArg (fun q : S3 => (q : E4) 0) h
    simp [coe_point] at this
    norm_num at this
  · rw [field_eq_zero_iff]
    simp only [range_const, mem_union, mem_insert_iff, mem_singleton_iff]
  · exact hasStandardZero_snd (Or.inl rfl) (coe_point ..) (Or.inl ⟨rfl, rfl⟩)
  · exact hasStandardZero_snd (Or.inr rfl) (coe_point ..) (Or.inr ⟨rfl, rfl⟩)
  · exact hasStandardZero_fst (Or.inr rfl) (coe_point ..) (Or.inr ⟨rfl, rfl⟩)
  · exact hasStandardZero_fst (Or.inl rfl) (coe_point ..) (Or.inl ⟨rfl, rfl⟩)
  · exact contDiff_height.contMDiff.comp contMDiff_coe_sphere
  · have h := height_increases (q := q) fun h => hq
      ((SphereVectorField.field_eq_zero_iff (inner_V q)).2 h)
    rwa [← SphereVectorField.mfderiv_comp_field inner_V q
      (contDiff_height.differentiable (by simp) _)] at h
  · exact height_eq_zero (le_antisymm hq.1 hq.2)
  · exact height_neg (not_le.1 hq.2)
  · exact height_pos (not_le.1 hq.2)
  · obtain rfl := Subsingleton.elim i 0
    rw [hα]
    ext q
    exact ⟨fun h => ⟨⟨h.1.le, h.1.ge⟩, (mem_lowerPoints_iff h.1).1 h⟩,
      fun ⟨⟨h, h'⟩, e⟩ => (mem_lowerPoints_iff (le_antisymm h h')).2 e⟩
  · obtain rfl := Subsingleton.elim i 0
    rw [hβ]
    ext q
    exact ⟨fun h => ⟨⟨h.1.le, h.1.ge⟩, (mem_upperPoints_iff h.1).1 h⟩,
      fun ⟨⟨h, h'⟩, e⟩ => (mem_upperPoints_iff (le_antisymm h h')).2 e⟩

end FloerAnalysis.CliffordGradient
