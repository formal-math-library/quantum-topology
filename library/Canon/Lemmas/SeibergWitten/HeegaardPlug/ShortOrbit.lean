/-
The pages of a field of the plug near the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TubeWinding
import Canon.Lemmas.SeibergWitten.VortexLine.TubeFields
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.InjectiveDeriv

/-!
# The pages near the short orbit

Far away in the plane outside the plug the pages come near the short orbit. There the holomorphic
coordinates outside the plug and those of the tube about the orbit differ by the exponential of the
time and a holomorphic function of one variable with a simple zero at infinity.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.HasShortTime`: the time along the short orbit.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_backMap_eq_tubeMap`: the change of coordinates.
-/

open Complex EmbeddedContact Filter Metric SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

theorem norm_exp_time (x y : ℝ) : ‖exp (2 * π / T * (x + y * I))‖ = Real.exp (2 * π / T * x) := by
  have h1 : (2 * π / T * (x + y * I) : ℂ) =
      ((2 * π / T * x : ℝ) : ℂ) + ((2 * π / T * y : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [h1, norm_exp]
  simp

namespace PlugField

variable (F : PlugField o ι a b c thin T L)

/-- Points at which the exponential of the complex time is small lie near the short orbit. -/
theorem exists_forall_mem_short [CompactSpace M] {d : ℝ} (hd : 0 < d) (hdr : d ≤ F.short.radius) :
    ∃ ε > 0, ∀ x, ‖F.winding x‖ < ε → x ∈ F.short.image d := by
  have h1 := (F.short.isOpen_image F.isFrame hdr).isClosed_compl.isCompact
  obtain ⟨ε, hε, h2⟩ := h1.exists_forall_le' (F.contMDiff_winding.continuous.norm.continuousOn)
    (a := 0) fun x hx => norm_pos_iff.2 fun h => by
      obtain ⟨t, rfl⟩ := (F.winding_eq_zero_iff x).1 h
      exact hx ⟨(t, 0), by simpa using hd, rfl⟩
  exact ⟨ε, hε, fun x hx => by_contra fun h => absurd hx (not_lt.2 (h2 x h))⟩

theorem norm_winding_back {q : ℂ × ℝ} (hq : q ∈ F.back.source) :
    ‖F.winding (F.back q)‖ = Real.exp (2 * π / T * F.backHeight q.1) := by
  rw [F.winding_back q hq, norm_exp_time]

theorem mem_back_source {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {t : ℝ}
    (ht : t ∈ Ioo (1 / 2) (T + 1 / 2)) : (q⁻¹, t) ∈ F.back.source := by
  rw [F.back_source]
  refine ⟨ht, fun _ => ?_⟩
  change 1 < ‖q⁻¹‖
  rw [norm_inv]
  exact (one_lt_inv₀ (norm_pos_iff.2 hq0)).2 hq

/-- Near the basepoint the heights in the pages and outside the plug are the same. -/
theorem height_symm (hT : 6 < T) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {t : ℝ}
    (ht : (c.symm q, t) ∈ F.page.source) : F.height (c.symm q) = F.backHeight q⁻¹ := by
  have h1 : t ∈ Ioo (3 / 4) (9 / 4) := (F.page_source ▸ ht).2.1
  have h2 := F.norm_winding_back (F.mem_back_source hq0 hq (t := t)
    ⟨by linarith [h1.1], by linarith [h1.2]⟩)
  rw [← F.page_eq_back q hq0 hq t h1, F.winding_page _ ht, norm_exp_time, Real.exp_eq_exp] at h2
  exact mul_left_cancel₀ (by positivity) h2

/-- Outside the plug the height tends to minus infinity. -/
theorem tendsto_backHeight (hct : closedBall 0 2 ⊆ c.target) (hT : 6 < T) :
    Tendsto (fun q => F.backHeight q⁻¹) (𝓝[≠] 0) atBot := by
  have h0 : (0 : ℂ) ∈ c.target := hct (mem_closedBall_self zero_le_two)
  have h1 : Tendsto c.symm (𝓝[≠] 0) (𝓝[≠] c.symm 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(c.symm.continuousAt h0).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (c.open_target.mem_nhds h0)]
      with q hq hq' using fun h => hq (c.symm.injOn hq' h0 h)
  refine (F.tendsto_height.comp h1).congr' ?_
  filter_upwards [h1.eventually self_mem_nhdsWithin, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (ball_mem_nhds 0 one_pos)] with q hqc hq0 hq
  refine F.height_symm hT hq0 (mem_ball_zero_iff.1 hq) (t := 3 / 2) ?_
  rw [F.page_source]
  exact ⟨hqc, by norm_num, by norm_num, by norm_num⟩

theorem backMap_eq (σ w : ℂ) :
    F.backMap (2 + I * σ, w) = (σ.re - F.backHeight w, F.back (w, σ.im)) := by
  simp [backMap, discMap]

theorem tubeMap_eq (Z w : ℂ) : F.tubeMap (I * Z, w) =
    (Z.re, F.short (Z.im, exp (Z.im * F.short.rotation 0 * I) * w)) := by
  simp [tubeMap]

/-- The point outside the plug with the complex time `σ` over `q⁻¹` has the complex time `Z` along
the short orbit. -/
def HasShortTime (k σ q Z : ℂ) : Prop :=
  ‖k * exp (2 * π * (σ - Z) / T)‖ < F.short.radius / 2 ∧
    F.backMap (2 + I * σ, q⁻¹) = F.tubeMap (I * Z, k * exp (2 * π * (σ - Z) / T))

variable {F} {k σ q Z Z' : ℂ}

theorem HasShortTime.re_eq (h : F.HasShortTime k σ q Z) : Z.re = σ.re - F.backHeight q⁻¹ := by
  have h1 := congrArg Prod.fst h.2
  rw [backMap_eq, tubeMap_eq] at h1
  exact h1.symm

theorem norm_exp_rotation (t ν : ℝ) (w : ℂ) : ‖exp (t * ν * I) * w‖ = ‖w‖ := by
  have h1 := norm_exp_ofReal_mul_I (t * ν)
  push_cast at h1
  rw [norm_mul, h1, one_mul]

/-- The time along the short orbit is unique up to periods. -/
theorem HasShortTime.exp_eq (h : F.HasShortTime k σ q Z) (h' : F.HasShortTime k σ q Z') :
    exp (-(2 * π * Z)) = exp (-(2 * π * Z')) := by
  have hr := half_lt_self F.short.radius_pos
  have h1 := congrArg Prod.snd (h.2.symm.trans h'.2)
  rw [tubeMap_eq, tubeMap_eq] at h1
  obtain ⟨-, n, hn⟩ := (F.short.eq_iff _ _ (by
    change ‖exp _ * _‖ < _
    rw [norm_exp_rotation]
    exact h.1.trans hr) (by
    change ‖exp _ * _‖ < _
    rw [norm_exp_rotation]
    exact h'.1.trans hr)).1 h1
  have h2 : Z' = Z + n * I := by
    refine Complex.ext ?_ ?_
    · simp [h.re_eq, h'.re_eq]
    · simpa [F.short_period] using hn
  refine exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
  rw [h2]
  ring

/-- Periods may be added to the time along the short orbit. -/
theorem HasShortTime.congr (h : F.HasShortTime k σ q Z)
    (he : exp (-(2 * π * Z')) = exp (-(2 * π * Z))) : F.HasShortTime k σ q Z' := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 he
  obtain ⟨m, hm⟩ := F.short_rotation
  have h1 : Z' = Z - n * I := by
    have h2 : (2 * π : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
    exact mul_left_cancel₀ h2 (by linear_combination -hn)
  have h2 : k * exp (2 * π * (σ - Z') / T) =
      exp ((n * (2 * π / T) : ℝ) * I) * (k * exp (2 * π * (σ - Z) / T)) := by
    rw [mul_left_comm, ← exp_add, h1]
    congr 2
    push_cast
    ring
  have h3 : ‖k * exp (2 * π * (σ - Z') / T)‖ = ‖k * exp (2 * π * (σ - Z) / T)‖ := by
    rw [h2, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have hr := half_lt_self F.short.radius_pos
  refine ⟨h3 ▸ h.1, h.2.trans ?_⟩
  rw [tubeMap_eq, tubeMap_eq]
  refine Prod.ext (by simp [h1]) ((F.short.eq_iff _ _ (by
    change ‖exp _ * _‖ < _
    rw [norm_exp_rotation]
    exact h.1.trans hr) (by
    change ‖exp _ * _‖ < _
    rw [norm_exp_rotation, h3]
    exact h.1.trans hr)).2 ⟨?_, -n, by simp [h1, F.short_period, sub_eq_add_neg]⟩)
  change exp _ * _ = exp _ * _
  rw [h2, ← mul_assoc (exp _) (exp _), ← exp_add, hm]
  congr 1
  refine exp_eq_exp_iff_exists_int.2 ⟨n * m, ?_⟩
  rw [h1]
  simp
  ring

/-- The coordinate across the short orbit is determined by the complex times. -/
theorem hasShortTime_of_eq (hk : k ≠ 0) (hF : ∀ Z w, ‖w‖ < F.short.radius →
      exp (2 * π * Z.re / T) * F.winding (F.tubeMap (I * Z, w)).2 = exp (2 * π * Z / T) * w / k)
    (hq : (q⁻¹, σ.im) ∈ F.back.source) {w : ℂ} (hw : ‖w‖ < F.short.radius / 2)
    (h : F.backMap (2 + I * σ, q⁻¹) = F.tubeMap (I * Z, w)) : F.HasShortTime k σ q Z := by
  have h1 := hF Z w (hw.trans (half_lt_self F.short.radius_pos))
  have h2 : σ.re - F.backHeight q⁻¹ = Z.re := by
    have h3 := congrArg Prod.fst h
    rwa [backMap_eq, tubeMap_eq] at h3
  have h3 : exp (2 * π * σ / T) = exp (2 * π * Z / T) * w / k := by
    rw [← h1, ← h, backMap_eq, F.winding_back _ hq, ← exp_add, ← h2]
    congr 1
    nth_rw 1 [← re_add_im σ]
    push_cast
    ring
  have h4 : w = k * exp (2 * π * (σ - Z) / T) := by
    rw [mul_sub, sub_div, exp_sub, h3]
    field_simp
  exact ⟨h4 ▸ hw, h4 ▸ h⟩

/-- Near the short orbit the time along it exists. -/
theorem exists_hasShortTime (hk : k ≠ 0) (hF : ∀ Z w, ‖w‖ < F.short.radius →
      exp (2 * π * Z.re / T) * F.winding (F.tubeMap (I * Z, w)).2 = exp (2 * π * Z / T) * w / k)
    (hq : (q⁻¹, σ.im) ∈ F.back.source)
    (h : F.back (q⁻¹, σ.im) ∈ F.short.image (F.short.radius / 2)) :
    ∃ Z, F.HasShortTime k σ q Z := by
  obtain ⟨⟨t, w⟩, hw, h⟩ := h
  let Z : ℂ := ⟨σ.re - F.backHeight q⁻¹, t⟩
  refine ⟨Z, hasShortTime_of_eq hk hF hq
    (w := exp ((-t : ℝ) * F.short.rotation 0 * I) * w) ?_ ?_⟩
  · rwa [norm_exp_rotation]
  · rw [backMap_eq, tubeMap_eq, ← h, ← mul_assoc, ← exp_add]
    simp [Z]

variable (F) in
/-- Holomorphic coordinates outside the plug. -/
theorem isBox_backMap : IsBox (leftMul F.isFrame F.field)
    {x : ℂ × ℂ | (x.2, 2 - x.1.re) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} F.backMap
    fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  have h1 := F.isBox_discMap F.isSmoothChart_back (U := F.back.source ∩ F.back ⁻¹' F.handlesᶜ)
    inter_subset_left (fun p hp => F.isProductAt_back p hp.1) (fun p hp => F.dotProduct_self _ hp.2)
    (κ := .refl ℂ) (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ))
  convert h1 using 1
  · ext x
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  · rfl

variable (F) in
theorem isOpen_backBox :
    IsOpen {x : ℂ × ℂ | (x.2, 2 - x.1.re) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} :=
  (F.back.isOpen_inter_preimage F.isClosed_handles.isOpen_compl).preimage
    (continuous_snd.prodMk (continuous_const.sub (continuous_re.comp continuous_fst)))

/-- The time along the short orbit is holomorphic. -/
theorem HasShortTime.exists_differentiableAt (h : F.HasShortTime k σ q Z) (hk : k ≠ 0)
    (hF : ∀ Z w, ‖w‖ < F.short.radius →
      exp (2 * π * Z.re / T) * F.winding (F.tubeMap (I * Z, w)).2 = exp (2 * π * Z / T) * w / k)
    (hq0 : q ≠ 0) (hq : (q⁻¹, σ.im) ∈ F.back.source) (hh : F.back (q⁻¹, σ.im) ∉ F.handles) :
    ∃ ζ : ℂ × ℂ → ℂ, DifferentiableAt ℂ ζ (σ, q) ∧
      ∀ᶠ x in 𝓝 (σ, q), F.HasShortTime k x.1 x.2 (ζ x) := by
  have hr := F.short.radius_pos
  have hp : (2 + I * σ, q⁻¹) ∈
      {x : ℂ × ℂ | (x.2, 2 - x.1.re) ∈ F.back.source ∩ F.back ⁻¹' F.handlesᶜ} := by
    have h1 : (2 : ℝ) - (2 + I * σ).re = σ.im := by simp
    rw [mem_ofPred_eq, h1]
    exact ⟨hq, hh⟩
  obtain ⟨Θ, hΘ, hΘp, h1⟩ := F.isBox_backMap.exists_analyticAt F.isOpen_backBox
    (F.isBox_tubeMap (I * Z).re) (isOpen_tubeBox _ _ _) hp
    ⟨h.1.trans (half_lt_self hr), by simpa using half_pos F.short.period_pos⟩ h.2
  have hψ : DifferentiableAt ℂ (fun x : ℂ × ℂ => ((2 + I * x.1, x.2⁻¹) : ℂ × ℂ)) (σ, q) :=
    ((differentiableAt_fst.const_mul I).const_add 2).prodMk (differentiableAt_snd.inv hq0)
  refine ⟨fun x => -I * (Θ (2 + I * x.1, x.2⁻¹)).1, ?_, ?_⟩
  · exact ((hΘ.differentiableAt.comp (σ, q) hψ).fst).const_mul _
  · have h2 : ∀ᶠ y in 𝓝 (2 + I * σ, q⁻¹), ‖(Θ y).2‖ < F.short.radius / 2 :=
      hΘ.continuousAt.snd.norm.eventually_lt_const (by simpa [hΘp] using h.1)
    have h3 : ContinuousAt (fun x : ℂ × ℂ => (x.2⁻¹, x.1.im)) (σ, q) :=
      hψ.continuousAt.snd.prodMk (continuous_im.comp continuous_fst).continuousAt
    filter_upwards [hψ.continuousAt.eventually (h1.and h2),
      h3.eventually_mem (F.back.open_source.mem_nhds hq)] with x hx hx3
    refine hasShortTime_of_eq hk hF hx3 hx.2 (hx.1.2.1.symm.trans (congrArg F.tubeMap ?_))
    refine Prod.ext ?_ rfl
    change (Θ _).1 = I * (-I * (Θ _).1)
    linear_combination (Θ (2 + I * x.1, x.2⁻¹)).1 * I_mul_I

variable (F) in
/-- **The pages near the short orbit.** -/
theorem exists_backMap_eq_tubeMap [CompactSpace M] (hct : closedBall 0 2 ⊆ c.target) (hT : 6 < T)
    (hTi : Irrational T) :
    ∃ (η : ℂ → ℂ) (k : ℂ) (δ : ℝ), k ≠ 0 ∧ 0 < δ ∧ δ < 1 ∧ AnalyticOnNhd ℂ η (ball 0 δ) ∧ η 0 = 0 ∧
      deriv η 0 ≠ 0 ∧ (∀ Z w, ‖w‖ < F.short.radius →
        exp (2 * π * Z.re / T) * F.winding (F.tubeMap (I * Z, w)).2 = exp (2 * π * Z / T) * w / k) ∧
      ∀ σ Z q : ℂ, σ.im ∈ Ioo (1 / 2) (T + 1 / 2) → q ≠ 0 → ‖q‖ < δ →
        exp (-(2 * π * Z)) = exp (-(2 * π * σ)) * η q →
          ‖k * exp (2 * π * (σ - Z) / T)‖ < F.short.radius / 2 ∧
          F.backMap (2 + I * σ, q⁻¹) = F.tubeMap (I * Z, k * exp (2 * π * (σ - Z) / T)) := by
  have hr := F.short.radius_pos
  obtain ⟨k, hk, hF⟩ := F.exists_winding_tubeMap hT hTi
  obtain ⟨ε, hε, hsh⟩ := F.exists_forall_mem_short (half_pos hr) (half_le_self hr.le)
  have htend := F.tendsto_backHeight hct hT
  have h1 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), Real.exp (2 * π / T * F.backHeight q⁻¹) < min ε 1 :=
    (Real.tendsto_exp_atBot.comp (htend.const_mul_atBot (by positivity))).eventually_lt_const
      (lt_min hε one_pos)
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_nhdsWithin_iff.1 h1)
  set δ := min δ₀ (1 / 2)
  have hδ : 0 < δ := lt_min hδ₀ (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let V : Set (ℂ × ℂ) := {x | x.1.im ∈ Ioo (1 / 2) (T + 1 / 2) ∧ x.2 ≠ 0 ∧ ‖x.2‖ < δ}
  have hV : IsOpen V := (isOpen_Ioo.preimage (continuous_im.comp continuous_fst)).inter
    ((isOpen_ne.preimage continuous_snd).inter (isOpen_lt continuous_snd.norm continuous_const))
  have hb (x : ℂ × ℂ) (hx : x ∈ V) : (x.2⁻¹, x.1.im) ∈ F.back.source :=
    F.mem_back_source hx.2.1 (hx.2.2.trans hδ1) hx.1
  have hn (x : ℂ × ℂ) (hx : x ∈ V) : ‖F.winding (F.back (x.2⁻¹, x.1.im))‖ < min ε 1 := by
    rw [F.norm_winding_back (hb x hx)]
    exact hball x.2 (mem_ball_zero_iff.2 (hx.2.2.trans_le (min_le_left _ _))) hx.2.1
  have hh (x : ℂ × ℂ) (hx : x ∈ V) : F.back (x.2⁻¹, x.1.im) ∉ F.handles := fun h =>
    ((hn x hx).trans_le (min_le_right _ _)).ne (F.norm_winding_of_mem_handles h)
  have hex (x : ℂ × ℂ) (hx : x ∈ V) : ∃ Z, F.HasShortTime k x.1 x.2 Z :=
    exists_hasShortTime hk hF (hb x hx) (hsh _ ((hn x hx).trans_le (min_le_left _ _)))
  choose! ζ hζ using hex
  let E (x : ℂ × ℂ) : ℂ := exp (2 * π * (x.1 - ζ x))
  have hE (x : ℂ × ℂ) (hx : x ∈ V) : DifferentiableAt ℂ E x := by
    obtain ⟨ξ, hξ, h2⟩ := (hζ x hx).exists_differentiableAt hk hF hx.2.1 (hb x hx) (hh x hx)
    refine ((differentiableAt_fst.sub hξ).const_mul (2 * π : ℂ)).cexp.congr_of_eventuallyEq ?_
    filter_upwards [h2, hV.mem_nhds hx] with y hy hy'
    have h3 := (hζ y hy').exp_eq hy
    change exp (2 * π * (y.1 - ζ y)) = exp (2 * π * (y.1 - ξ y))
    rw [mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add, h3]
  have hEn (x : ℂ × ℂ) (hx : x ∈ V) : ‖E x‖ = Real.exp (2 * π * F.backHeight x.2⁻¹) := by
    have h2 : (2 * π * (x.1 - ζ x) : ℂ) = ((2 * π : ℝ) : ℂ) * (x.1 - ζ x) := by push_cast; rfl
    rw [norm_exp, h2, re_ofReal_mul, sub_re, (hζ x hx).re_eq, sub_sub_cancel]
  have h3 : (3 * I).im ∈ Ioo (1 / 2) (T + 1 / 2) := by
    simp only [mul_im, I_im, I_re]
    norm_num
    linarith
  have hV3 (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < δ) : (3 * I, q) ∈ V := ⟨h3, hq0, hq⟩
  -- the time does not matter
  have hEc (x : ℂ × ℂ) (hx : x ∈ V) : E x = E (3 * I, x.2) := by
    have h4 : IsOpen (im ⁻¹' Ioo (1 / 2) (T + 1 / 2)) := isOpen_Ioo.preimage continuous_im
    have h5 : IsPreconnected (im ⁻¹' Ioo (1 / 2) (T + 1 / 2)) :=
      ((convex_Ioo _ _).linear_preimage imLm).isPreconnected
    have h6 : DifferentiableOn ℂ (fun σ => E (σ, x.2)) (im ⁻¹' Ioo (1 / 2) (T + 1 / 2)) :=
      fun σ hσ => (DifferentiableAt.comp (g := E) (f := fun σ => (σ, x.2)) σ (hE _ ⟨hσ, hx.2⟩)
        (by fun_prop)).differentiableWithinAt
    refine eqOn_of_isPreconnected_of_isMaxOn_norm h5 h4 h6 h3 (fun σ hσ => ?_) hx.1
    change ‖E (σ, x.2)‖ ≤ ‖E (3 * I, x.2)‖
    rw [hEn (σ, x.2) ⟨hσ, hx.2⟩, hEn (3 * I, x.2) ⟨h3, hx.2⟩]
  let η : ℂ → ℂ := Function.update (fun q => E (3 * I, q)) 0 0
  have hη (q : ℂ) (hq : q ≠ 0) : η q = E (3 * I, q) := Function.update_of_ne hq _ _
  have hη0 : η 0 = 0 := Function.update_self ..
  have hηd : DifferentiableOn ℂ η (ball 0 δ) := by
    refine (differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds 0 hδ)).1 ⟨?_, ?_⟩
    · intro q hq
      have h4 : DifferentiableAt ℂ (fun q => E (3 * I, q)) q :=
        DifferentiableAt.comp (g := E) (f := fun q => (3 * I, q)) q
          (hE _ (hV3 q hq.2 (mem_ball_zero_iff.1 hq.1))) (by fun_prop)
      refine (h4.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [isOpen_ne.mem_nhds hq.2] with y hy using hη y hy
    · refine continuousAt_update_same.2 (tendsto_zero_iff_norm_tendsto_zero.2
        ((Real.tendsto_exp_atBot.comp (htend.const_mul_atBot Real.two_pi_pos)).congr' ?_))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds 0 hδ)] with q hq0 hq
        using (hEn _ (hV3 q hq0 (mem_ball_zero_iff.1 hq))).symm
  have hη1 (q : ℂ) (hq : q ≠ 0) : η q ≠ 0 := hη q hq ▸ exp_ne_zero _
  have hηi : InjOn η (ball 0 δ) := by
    intro q hq q' hq' h
    rw [mem_ball_zero_iff] at hq hq'
    obtain rfl | hq0 := eq_or_ne q 0
    · by_contra h4
      exact hη1 q' (Ne.symm h4) (h.symm.trans hη0)
    obtain rfl | hq0' := eq_or_ne q' 0
    · exact absurd (h.trans hη0) (hη1 q hq0)
    have hx := hV3 q hq0 hq
    have hx' := hV3 q' hq0' hq'
    have h4 : exp (-(2 * π * ζ (3 * I, q))) = exp (-(2 * π * ζ (3 * I, q'))) := by
      have h5 : exp (2 * π * (3 * I - ζ (3 * I, q))) = exp (2 * π * (3 * I - ζ (3 * I, q'))) := by
        rwa [hη q hq0, hη q' hq0'] at h
      rw [mul_sub, mul_sub, sub_eq_add_neg, sub_eq_add_neg, exp_add, exp_add] at h5
      exact mul_left_cancel₀ (exp_ne_zero _) h5
    have h5 := (hζ _ hx).2.trans ((hζ _ hx').congr h4).2.symm
    rw [backMap_eq, backMap_eq] at h5
    exact inv_injective (congrArg Prod.fst
      (F.back.injOn (hb _ hx) (hb _ hx') (congrArg Prod.snd h5)))
  refine ⟨η, k, δ, hk, hδ, hδ1, hηd.analyticOnNhd isOpen_ball, hη0,
    StableMappingClass.Moduli.deriv_ne_zero_of_injOn isOpen_ball hηd hηi (mem_ball_self hδ), hF,
    fun σ Z q hσ hq0 hq he => ?_⟩
  have hx : (σ, q) ∈ V := ⟨hσ, hq0, hq⟩
  refine (hζ (σ, q) hx).congr ?_
  rw [he, hη q hq0, ← hEc _ hx, ← exp_add]
  congr 1
  ring

end PlugField

end SeibergWitten.HeegaardPlug
