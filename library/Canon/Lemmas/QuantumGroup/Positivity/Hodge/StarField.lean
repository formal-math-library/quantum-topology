/-
Pointwise star operators on an atlas and the square means of their norms.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Extend
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.L2

/-!
# Pointwise star operators

A star field gives at every point of every chart a linear star, smooth, compatible with the
transitions, of square `(-1) ^ d` and such that `ε_k u ∧ (star u)` is positive definite in degree
`k`.  It defines a star operator on the global forms; its norm is equivalent on compact sets of a
chart to the square mean of the coefficients, and pointwise operators are bounded for it.

* `HodgeRiemann.ChartAtlas.setIntegral_top_le_integral`: a part of the integral of a positive form.
* `HodgeRiemann.StarField`, `HodgeRiemann.StarField.toHodgeStar`: the operator.
* `HodgeRiemann.StarField.exists_setIntegral_norm_sq_le`: the norm controls the coefficients.
* `HodgeRiemann.StarField.exists_norm_sq_extend_le`: the coefficients control the norm.
* `HodgeRiemann.StarField.exists_norm_apply_le`: pointwise operators are bounded.
* `HodgeRiemann.StarField.inner_extend`: fields with compact support represent functionals.
-/

open MeasureTheory Filter Set
open scoped ContDiff Topology InnerProductSpace

noncomputable section

namespace HodgeRiemann

theorem ChartAtlas.setIntegral_top_le_integral {ι : Type} [Fintype ι] {d : ℕ}
    (X : ChartAtlas ι d) {g : ι → (Fin d → ℂ) → Form d} (hg : X.IsGlobal g)
    (h0 : ∀ σ z, 0 ≤ Form.top d (g σ z)) (σ : ι) {K : Set (Fin d → ℂ)} (hK : IsCompact K) :
    ∫ z in K, Form.top d (g σ z) ≤ X.integral g := by
  have hcont : ∀ τ, Continuous fun z => X.bump τ σ z * Form.top d (g σ z) := fun τ =>
    (X.bump_smooth τ σ).continuous.mul (X.continuous_top_apply hg σ)
  have hsum : ∫ z in K, Form.top d (g σ z) =
      ∑ τ, ∫ z in K, X.bump τ σ z * Form.top d (g σ z) := by
    rw [← integral_finsetSum _ fun τ _ => (hcont τ).continuousOn.integrableOn_compact hK]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    change _ = ∑ τ, _
    rw [← Finset.sum_mul, X.sum_bump σ z, one_mul]
  rw [hsum]
  refine Finset.sum_le_sum fun τ _ => ?_
  set S := X.dom τ σ ∩ X.trans τ σ ⁻¹' K with hS
  have hSm : MeasurableSet S := (X.isClosed_preimage_trans τ σ hK).measurableSet
  have hin : ∫ z in K, X.bump τ σ z * Form.top d (g σ z) =
      ∫ z in X.dom σ τ, K.indicator (X.bump τ σ) z * Form.top d (g σ z) := by
    rw [← integral_indicator hK.measurableSet, setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ K <;> simp [hz]
    · intro z hz
      have : X.bump τ σ z = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hz (X.tsupport_bump τ σ h)
      simp [this]
  have hpull : ∫ z in X.dom τ σ, K.indicator (X.bump τ σ) (X.trans τ σ z) * Form.top d (g τ z) =
      ∫ z in S, X.bump τ τ z * Form.top d (g τ z) := by
    have h : EqOn (fun z => K.indicator (X.bump τ σ) (X.trans τ σ z) * Form.top d (g τ z))
        (S.indicator fun z => X.bump τ τ z * Form.top d (g τ z)) (X.dom τ σ) := fun z hz => by
      by_cases hzK : X.trans τ σ z ∈ K
      · simp only [indicator_of_mem hzK, indicator_of_mem (show z ∈ S from ⟨hz, hzK⟩),
          X.bump_trans τ τ σ z hz]
      · simp only [indicator_of_notMem hzK, indicator_of_notMem fun h : z ∈ S => hzK h.2,
          zero_mul]
    rw [setIntegral_congr_fun (X.isOpen_dom τ σ).measurableSet h, setIntegral_indicator hSm,
      inter_eq_right.2 (inter_subset_left : S ⊆ _)]
  rw [hin, ← X.setIntegral_dom hg _ τ σ, hpull]
  exact setIntegral_le_integral (X.integrable_bump_mul_top hg τ)
    (Eventually.of_forall fun z => mul_nonneg (X.bump_nonneg τ τ z) (h0 τ z))

/-- A star at every point, smooth, compatible with the transitions and positive. -/
structure StarField {ι : Type} [Fintype ι] {d : ℕ} (X : ChartAtlas ι d) where
  /-- The star. -/
  star : ι → (Fin d → ℂ) → Form d →L[ℝ] Form d
  contDiff : ∀ σ, ContDiff ℝ ∞ (star σ)
  natural : ∀ σ τ, ∀ z ∈ X.dom σ τ, ∀ u,
    Form.pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap (star τ (X.trans σ τ z) u) =
      star σ z (Form.pullback (fderiv ℝ (X.trans σ τ) z).toLinearMap u)
  mem_gr : ∀ σ z k, ∀ u ∈ Form.gr d k, star σ z u ∈ Form.gr d (2 * d - k)
  star_star : ∀ σ z u, star σ z (star σ z u) = (-1 : ℝ) ^ d • u
  pairing_comm : ∀ σ z k, ∀ a ∈ Form.gr d k, ∀ b ∈ Form.gr d k,
    Form.top d (a * star σ z b) = Form.top d (b * star σ z a)
  pairing_pos : ∀ σ z k, ∀ a ∈ Form.gr d k, a ≠ 0 →
    0 < hodgeSign k * Form.top d (a * star σ z a)

namespace StarField

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d} (P : StarField X)

/-- The star of a family of fields of forms. -/
def starMap : (ι → (Fin d → ℂ) → Form d) →ₗ[ℝ] (ι → (Fin d → ℂ) → Form d) where
  toFun f σ z := P.star σ z (f σ z)
  map_add' _ _ := funext fun _ => funext fun _ => map_add _ _ _
  map_smul' r f := funext fun σ => funext fun z => (P.star σ z).map_smul r (f σ z)

theorem starMap_apply (f : ι → (Fin d → ℂ) → Form d) (σ : ι) (z : Fin d → ℂ) :
    P.starMap f σ z = P.star σ z (f σ z) :=
  rfl

theorem isGlobal_starMap {f : ι → (Fin d → ℂ) → Form d} (hf : X.IsGlobal f) :
    X.IsGlobal (P.starMap f) := by
  refine ⟨fun σ => (P.contDiff σ).clm_apply (hf.1 σ), fun σ τ z hz => ?_⟩
  rw [starMap_apply, starMap_apply, P.natural σ τ z hz, hf.2 σ τ z hz]

/-- The square of the pointwise norm in degree `k`. -/
def density (σ : ι) (k : ℕ) (z : Fin d → ℂ) (u : Form d) : ℝ :=
  hodgeSign k * Form.top d (u * P.star σ z u)

theorem density_nonneg (σ : ι) {k : ℕ} (z : Fin d → ℂ) {u : Form d} (hu : u ∈ Form.gr d k) :
    0 ≤ P.density σ k z u := by
  rcases eq_or_ne u 0 with rfl | h
  · simp [density]
  · exact (P.pairing_pos σ z k u hu h).le

theorem density_smul (σ : ι) (k : ℕ) (z : Fin d → ℂ) (r : ℝ) (u : Form d) :
    P.density σ k z (r • u) = r ^ 2 * P.density σ k z u := by
  simp only [density, map_smul, smul_mul_assoc, mul_smul_comm, smul_eq_mul]
  ring

theorem continuous_density (σ : ι) (k : ℕ) :
    Continuous fun p : (Fin d → ℂ) × Form d => P.density σ k p.1 p.2 :=
  continuous_const.mul (Form.continuous_top.comp
    (((Form.mulCLM d).continuous.comp continuous_snd).clm_apply
      (((P.contDiff σ).continuous.comp continuous_fst).clm_apply continuous_snd)))

theorem continuous_density_comp (σ : ι) (k : ℕ) {f : (Fin d → ℂ) → Form d} (hf : Continuous f) :
    Continuous fun z => P.density σ k z (f z) := by
  have h : Continuous fun z => Form.mulCLM d (f z) (P.star σ z (f z)) :=
    ((Form.mulCLM d).continuous.comp hf).clm_apply ((P.contDiff σ).continuous.clm_apply hf)
  exact (Form.continuous_top.comp h).const_mul (hodgeSign k)

theorem exists_norm_sq_le_density (σ : ι) (k : ℕ) {K : Set (Fin d → ℂ)} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ u ∈ Form.gr d k, ‖u‖ ^ 2 ≤ C * P.density σ k z u := by
  set T : Set (Form d) := Metric.sphere 0 1 ∩ Form.gr d k
  have hunit : ∀ u ∈ Form.gr d k, u ≠ 0 → ‖u‖⁻¹ • u ∈ T := fun u hu h =>
    ⟨by simp [norm_smul, norm_ne_zero_iff.2 h], Submodule.smul_mem _ _ hu⟩
  have : ProperSpace (Form d) := FiniteDimensional.proper ℝ _
  have hT : IsCompact (K ×ˢ T) :=
    hK.prod ((isCompact_sphere 0 1).inter_right (Form.gr d k).closed_of_finiteDimensional)
  rcases (K ×ˢ T).eq_empty_or_nonempty with he | hne
  · refine ⟨0, le_rfl, fun z hz u hu => ?_⟩
    rcases eq_or_ne u 0 with rfl | h
    · simp
    · exact absurd (mk_mem_prod hz (hunit u hu h)) (he ▸ notMem_empty _)
  obtain ⟨⟨z₀, u₀⟩, h₀, hmin⟩ := hT.exists_isMinOn hne (P.continuous_density σ k).continuousOn
  have hm : 0 < P.density σ k z₀ u₀ :=
    P.pairing_pos σ z₀ k u₀ h₀.2.2 fun h => by simpa [h] using h₀.2.1
  refine ⟨(P.density σ k z₀ u₀)⁻¹, (inv_pos.2 hm).le, fun z hz u hu => ?_⟩
  rcases eq_or_ne u 0 with rfl | h
  · simp [density]
  have h1 : P.density σ k z₀ u₀ ≤ P.density σ k z (‖u‖⁻¹ • u) :=
    (isMinOn_iff.1 hmin) (z, ‖u‖⁻¹ • u) (mk_mem_prod hz (hunit u hu h))
  rw [P.density_smul, inv_pow, inv_mul_eq_div,
    le_div_iff₀ (pow_pos (norm_pos_iff.2 h) 2)] at h1
  rw [inv_mul_eq_div, le_div_iff₀ hm]
  linarith

theorem exists_density_le_norm_sq (σ : ι) (k : ℕ) {K : Set (Fin d → ℂ)} (hK : IsCompact K) :
    ∃ C, 0 ≤ C ∧ ∀ z ∈ K, ∀ u, P.density σ k z u ≤ C * ‖u‖ ^ 2 := by
  set L : Form d →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Form.top d)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (P.contDiff σ).continuous.continuousOn
  refine ⟨|hodgeSign k| * (‖L‖ * ‖Form.mulCLM d‖ * |M|), by positivity, fun z hz u => ?_⟩
  calc P.density σ k z u ≤ |hodgeSign k| * |L (Form.mulCLM d u (P.star σ z u))| :=
        (le_abs_self _).trans_eq (abs_mul _ _)
    _ ≤ |hodgeSign k| * (‖L‖ * (‖Form.mulCLM d‖ * ‖u‖ * (|M| * ‖u‖))) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine ((Real.norm_eq_abs _).symm.trans_le (L.le_opNorm _)).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        refine ((Form.mulCLM d).le_opNorm₂ u _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact ((P.star σ z).le_opNorm u).trans
          (mul_le_mul_of_nonneg_right ((hM z hz).trans (le_abs_self M)) (norm_nonneg u))
    _ = _ := by ring

theorem top_smul_starMap (f : ι → (Fin d → ℂ) → Form d) (σ : ι) (k : ℕ) (z : Fin d → ℂ) :
    Form.top d ((hodgeSign k • (f * P.starMap f)) σ z) = P.density σ k z (f σ z) := by
  simp only [Pi.smul_apply, Pi.mul_apply, starMap_apply, map_smul, smul_eq_mul, density]

/-- The star operator of a star field. -/
def toHodgeStar : HodgeStar X where
  star := P.starMap
  star_mem k a ha := ⟨P.isGlobal_starMap ha.1, fun σ z => P.mem_gr σ z k _ (ha.2 σ z)⟩
  pairing_comm k a ha b hb := Finset.sum_congr rfl fun σ _ =>
    integral_congr_ae <| Eventually.of_forall fun z => congrArg (X.bump σ σ z * ·)
      (P.pairing_comm σ z k _ (ha.2 σ z) _ (hb.2 σ z))
  pairing_nonneg k a ha := by
    rw [← X.integral_smul]
    refine Finset.sum_nonneg fun σ _ =>
      MeasureTheory.integral_nonneg fun z => mul_nonneg (X.bump_nonneg σ σ z) ?_
    rw [P.top_smul_starMap]
    exact P.density_nonneg σ z (ha.2 σ z)

theorem norm_sq_eq {k : ℕ} (a : P.toHodgeStar.Smooth k) :
    ‖a‖ ^ 2 = X.integral (hodgeSign k •
      (P.toHodgeStar.toForm k a * P.starMap (P.toHodgeStar.toForm k a))) := by
  rw [← real_inner_self_eq_norm_sq a, HodgeStar.inner_eq, X.integral_smul]
  rfl

/-- On a compact set of a chart the norm controls the square mean of the coefficients. -/
theorem exists_setIntegral_norm_sq_le (σ : ι) (k : ℕ) {K : Set (Fin d → ℂ)} (hK : IsCompact K) :
    ∃ C, ∀ a : P.toHodgeStar.Smooth k,
      ∫ z in K, ‖P.toHodgeStar.toForm k a σ z‖ ^ 2 ≤ C * ‖a‖ ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := P.exists_norm_sq_le_density σ k hK
  refine ⟨C, fun a => ?_⟩
  have ha := P.toHodgeStar.toForm_mem a
  set f := P.toHodgeStar.toForm k a with hf
  have hg : X.IsGlobal (hodgeSign k • (f * P.starMap f)) :=
    X.globalForms.smul_mem (X.globalForms.mul_mem ha.1 (P.isGlobal_starMap ha.1)) _
  have hd : Continuous fun z => P.density σ k z (f σ z) :=
    P.continuous_density_comp σ k (ha.1.1 σ).continuous
  have hc₁ : Continuous fun z => ‖f σ z‖ ^ 2 := (ha.1.1 σ).continuous.norm.pow 2
  have hc₂ : Continuous fun z => C * P.density σ k z (f σ z) := hd.const_mul C
  have hle : ∀ z ∈ K, ‖f σ z‖ ^ 2 ≤ C * P.density σ k z (f σ z) :=
    fun z hz => hC z hz (f σ z) (ha.2 σ z)
  calc ∫ z in K, ‖f σ z‖ ^ 2 ≤ ∫ z in K, C * P.density σ k z (f σ z) :=
        setIntegral_mono_on (hc₁.continuousOn.integrableOn_compact hK)
          (hc₂.continuousOn.integrableOn_compact hK) hK.measurableSet hle
    _ = C * ∫ z in K, Form.top d ((hodgeSign k • (f * P.starMap f)) σ z) := by
        simp only [P.top_smul_starMap, MeasureTheory.integral_const_mul]
    _ ≤ C * ‖a‖ ^ 2 := by
        rw [P.norm_sq_eq a, ← hf]
        refine mul_le_mul_of_nonneg_left
          (X.setIntegral_top_le_integral hg (fun τ z => ?_) σ hK) hC0
        rw [P.top_smul_starMap]
        exact P.density_nonneg τ z (ha.2 τ z)

/-- The star commutes with extension by zero. -/
theorem starMap_extend (σ : ι) (w : (Fin d → ℂ) → Form d) :
    P.starMap (X.extend σ w) = X.extend σ fun z => P.star σ z (w z) := by
  funext τ z
  rw [starMap_apply]
  by_cases hz : z ∈ X.dom τ σ
  · rw [X.extend_of_mem hz, X.extend_of_mem hz, Form.pullField, Form.pullField, P.natural τ σ z hz]
  · rw [X.extend_of_notMem hz, X.extend_of_notMem hz, map_zero]

/-- The square mean of the coefficients controls the norm of an extension by zero. -/
theorem exists_norm_sq_extend_le (σ : ι) (k : ℕ) {K : Set (Fin d → ℂ)} (hK : IsCompact K) :
    ∃ C, ∀ w : (Fin d → ℂ) → Form d, ContDiff ℝ ∞ w → (∀ z ∉ K, w z = 0) →
      ∀ a : P.toHodgeStar.Smooth k, P.toHodgeStar.toForm k a = X.extend σ w →
        ‖a‖ ^ 2 ≤ C * ∫ z, ‖w z‖ ^ 2 := by
  obtain ⟨C, -, hC⟩ := P.exists_density_le_norm_sq σ k hK
  refine ⟨C, fun w hw h0 a ha => ?_⟩
  have hc : HasCompactSupport w := .intro hK h0
  have hg : X.IsGlobal (hodgeSign k • P.starMap (X.extend σ w)) :=
    X.globalForms.smul_mem (P.isGlobal_starMap (X.isGlobal_extend hw hc)) _
  rw [P.norm_sq_eq a, ha, ← mul_smul_comm, X.integral_extend_mul hw hc hg]
  have hzero : ∀ z ∉ K, P.density σ k z (w z) = 0 := fun z hz => by simp [density, h0 z hz]
  have hd : Integrable fun z => P.density σ k z (w z) :=
    (P.continuous_density_comp σ k hw.continuous).integrable_of_hasCompactSupport
      (.intro hK hzero)
  have hn : Integrable fun z => C * ‖w z‖ ^ 2 :=
    ((hw.continuous.norm.pow 2).const_mul C).integrable_of_hasCompactSupport
      (.intro hK fun z hz => by simp [h0 z hz])
  rw [← MeasureTheory.integral_const_mul]
  refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun z => ?_))
    (integral_mono hd hn fun z => ?_)
  · simp only [Pi.smul_apply, starMap_apply, X.extend_self, mul_smul_comm, map_smul, smul_eq_mul,
      density]
  · by_cases hz : z ∈ K
    · exact hC z hz (w z)
    · simp [density, h0 z hz]

/-- A continuous field of linear maps from degree `k` to degree `l` is bounded. -/
theorem exists_norm_apply_le {k l : ℕ} (T : ι → (Fin d → ℂ) → Form d →L[ℝ] Form d)
    (hT : ∀ σ, Continuous (T σ))
    (F : P.toHodgeStar.Smooth k →ₗ[ℝ] P.toHodgeStar.Smooth l)
    (hF : ∀ a σ z, P.toHodgeStar.toForm l (F a) σ z = T σ z (P.toHodgeStar.toForm k a σ z)) :
    ∃ C, ∀ a, ‖F a‖ ≤ C * ‖a‖ := by
  have hpt : ∀ σ, ∃ C, 0 ≤ C ∧ ∀ z ∈ tsupport (X.bump σ σ), ∀ u ∈ Form.gr d k,
      P.density σ l z (T σ z u) ≤ C * P.density σ k z u := fun σ => by
    obtain ⟨A, hA0, hA⟩ := P.exists_norm_sq_le_density σ k (X.bump_compact σ)
    obtain ⟨B, hB0, hB⟩ := P.exists_density_le_norm_sq σ l (X.bump_compact σ)
    obtain ⟨M, hM⟩ := (X.bump_compact σ).exists_bound_of_continuousOn (hT σ).continuousOn
    refine ⟨B * (|M| ^ 2 * A), by positivity, fun z hz u hu => ?_⟩
    have h1 : ‖T σ z u‖ ≤ |M| * ‖u‖ := ((T σ z).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right ((hM z hz).trans (le_abs_self M)) (norm_nonneg u))
    calc P.density σ l z (T σ z u) ≤ B * ‖T σ z u‖ ^ 2 := hB z hz _
      _ ≤ B * (|M| ^ 2 * ‖u‖ ^ 2) := by
          rw [← mul_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hB0
      _ ≤ B * (|M| ^ 2 * (A * P.density σ k z u)) := by
          gcongr
          exact hA z hz u hu
      _ = _ := by ring
  choose C hC0 hC using hpt
  refine ⟨Real.sqrt (∑ σ, C σ), fun a => ?_⟩
  have ha := P.toHodgeStar.toForm_mem a
  have hga : ∀ m, ∀ b : P.toHodgeStar.Smooth m, X.IsGlobal
      (hodgeSign m • (P.toHodgeStar.toForm m b * P.starMap (P.toHodgeStar.toForm m b))) :=
    fun m b => X.globalForms.smul_mem (X.globalForms.mul_mem (P.toHodgeStar.toForm_mem b).1
      (P.isGlobal_starMap (P.toHodgeStar.toForm_mem b).1)) _
  have hsq : ‖F a‖ ^ 2 ≤ (∑ σ, C σ) * ‖a‖ ^ 2 := by
    rw [P.norm_sq_eq, P.norm_sq_eq]
    simp only [ChartAtlas.integral, Finset.mul_sum, ← MeasureTheory.integral_const_mul]
    refine Finset.sum_le_sum fun σ _ => integral_mono (X.integrable_bump_mul_top (hga l (F a)) σ)
      ((X.integrable_bump_mul_top (hga k a) σ).const_mul _) fun z => ?_
    simp only [P.top_smul_starMap, hF a σ z]
    have hnn := P.density_nonneg σ z (ha.2 σ z)
    by_cases hz : z ∈ tsupport (X.bump σ σ)
    · calc X.bump σ σ z * P.density σ l z (T σ z _)
          ≤ X.bump σ σ z * (C σ * P.density σ k z _) :=
            mul_le_mul_of_nonneg_left (hC σ z hz _ (ha.2 σ z)) (X.bump_nonneg σ σ z)
        _ ≤ X.bump σ σ z * ((∑ τ, C τ) * P.density σ k z _) := by
            gcongr
            · exact X.bump_nonneg σ σ z
            · exact Finset.single_le_sum (fun τ _ => hC0 τ) (Finset.mem_univ σ)
        _ = _ := by ring
    · simp [image_eq_zero_of_notMem_tsupport hz]
  calc ‖F a‖ = Real.sqrt (‖F a‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((∑ σ, C σ) * ‖a‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (∑ σ, C σ) * ‖a‖ := by
        rw [Real.sqrt_mul (Finset.sum_nonneg fun σ _ => hC0 σ), Real.sqrt_sq (norm_nonneg a)]

/-- A field with compact support represents the functional of pairing with it in its chart. -/
theorem inner_extend {k : ℕ} (σ : ι) {w : (Fin d → ℂ) → Form d}
    (hc : HasCompactSupport w) (a q : P.toHodgeStar.Smooth k)
    (hq : P.toHodgeStar.toForm k q = X.extend σ fun z => P.star σ z (w z)) :
    ⟪a, q⟫_ℝ = hodgeSign k * (-1) ^ d *
      ∫ z, Form.top d (P.toHodgeStar.toForm k a σ z * w z) := by
  have hfix : P.toHodgeStar.toForm k q σ = fun z => P.star σ z (w z) := by
    rw [hq, X.extend_self]
  have hsw : P.starMap (P.toHodgeStar.toForm k q) = X.extend σ ((-1 : ℝ) ^ d • w) := by
    rw [hq, P.starMap_extend]
    simp only [P.star_star]
    rfl
  rw [HodgeStar.inner_eq]
  change hodgeSign k * X.integral (_ * P.starMap _) = _
  rw [X.integral_eq_of_support (X.globalForms.mul_mem (P.toHodgeStar.toForm_mem a).1
    (P.isGlobal_starMap (P.toHodgeStar.toForm_mem q).1)) σ hc fun τ z h => ?_, mul_assoc,
    ← MeasureTheory.integral_const_mul ((-1 : ℝ) ^ d)]
  · refine congrArg (hodgeSign k * ·) (integral_congr_ae (Eventually.of_forall fun z => ?_))
    simp only [Pi.mul_apply, hsw, X.extend_self, Pi.smul_apply, mul_smul_comm, map_smul,
      smul_eq_mul]
  · rw [hsw] at h
    obtain ⟨h1, h2⟩ := X.mem_of_extend_ne_zero (σ := σ) (u := (-1 : ℝ) ^ d • w) (τ := τ) (z := z)
      fun h0 => h (by simp only [Pi.mul_apply, h0, mul_zero])
    refine ⟨h1, ?_⟩
    rwa [show tsupport ((-1 : ℝ) ^ d • w) = tsupport w from ?_] at h2
    exact congrArg closure (Function.support_const_smul_of_ne_zero _ w (by simp))

end StarField

end HodgeRiemann
