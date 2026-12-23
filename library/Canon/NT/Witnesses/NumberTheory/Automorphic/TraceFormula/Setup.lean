import Canon.NumberTheory.Automorphic.TraceFormula.Setup
import Mathlib.Algebra.Ring.Subring.Units
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory Topology

noncomputable section

namespace NT.Witnesses.NumberTheory.Automorphic.TraceFormula.Setup

/-- `ℝˣ` is a Borel space: its σ-algebra is the comap along `val`, which is an embedding. -/
instance unitsReal_borelSpace : BorelSpace ℝˣ :=
  ⟨by rw [Units.isEmbedding_val₀.eq_induced, borel_comap]; rfl⟩

instance unitsReal_secondCountable : SecondCountableTopology ℝˣ :=
  Units.isEmbedding_val₀.isInducing.secondCountableTopology

/-- `K = M(ℝ)¹ = {±1} ⊆ ℝˣ`. -/
abbrev signs : Subgroup ℝˣ := rootsOfUnity 2 ℝ

/-- `A_G(ℝ)⁰ = ℝ_{>0} ⊆ ℝˣ`. -/
abbrev posReals : Subgroup ℝˣ := Units.posSubgroup ℝ

/-- A `ℝ`-parametrised group whose parametrisation adds to multiplies carries the Haar measure
`E_* dt`. -/
theorem isHaarMeasure_map_real {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [ContinuousMul H] (E : ℝ ≃ₜ H) (hE : ∀ s t, E (s + t) = E s * E t) :
    (Measure.map E volume).IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    rw [E.measurableEmbedding.map_apply]
    exact (E.isCompact_preimage.2 hK).measure_lt_top
  map_mul_left_eq_self g := by
    have h : (g * ·) ∘ E = E ∘ (E.symm g + ·) := funext fun t => by simp [hE]
    rw [Measure.map_map (measurable_const_mul g) E.measurable, h,
      ← Measure.map_map E.measurable (measurable_const_add _), map_add_left_eq_self]
  open_pos U hU hne := by
    rw [E.measurableEmbedding.map_apply]
    exact (hU.preimage E.continuous).measure_ne_zero volume (hne.preimage E.surjective)

/-- `exp : ℝ ≃ₜ ℝ_{>0}`. -/
def expPos : ℝ ≃ₜ posReals where
  toFun t := ⟨Units.mk0 (Real.exp t) (Real.exp_pos t).ne', (Units.mem_posSubgroup _).2
    (Real.exp_pos t)⟩
  invFun a := Real.log ((a : ℝˣ) : ℝ)
  left_inv t := Real.log_exp t
  right_inv a := Subtype.ext (Units.ext (Real.exp_log ((Units.mem_posSubgroup _).1 a.2)))
  continuous_toFun := by
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · exact Real.continuous_exp
    simp only [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact Real.continuous_exp.inv₀ fun t => (Real.exp_pos t).ne'
  continuous_invFun :=
    (Units.continuous_val.comp continuous_subtype_val).log fun a => (a : ℝˣ).ne_zero

theorem expPos_add (s t : ℝ) : expPos (s + t) = expPos s * expPos t :=
  Subtype.ext (Units.ext (Real.exp_add s t))

/-- `|x|` as a unit. -/
def absU (x : ℝˣ) : ℝˣ := Units.mk0 |(x : ℝ)| (abs_ne_zero.2 x.ne_zero)

theorem continuous_absU : Continuous absU := by
  refine Units.continuous_iff.2 ⟨continuous_abs.comp Units.continuous_val, ?_⟩
  simp only [absU, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact (continuous_abs.comp Units.continuous_val).inv₀ fun x => abs_ne_zero.2 x.ne_zero

theorem abs_signs (k : signs) : |((k : ℝˣ) : ℝ)| = 1 := by
  have h : ((k : ℝˣ) : ℝ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity 2 _).1 k.2, Units.val_one]
  rw [← sq_abs] at h
  exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).1 h

/-- `ℝˣ ≃ ℝˣ¹ × ℝ_{>0}`, `x ↦ (x / |x|, |x|)`, inverse to multiplication. -/
def signAbs : signs × posReals ≃ₜ* ℝˣ where
  toFun p := p.1 * p.2
  invFun x := (⟨x * (absU x)⁻¹, (mem_rootsOfUnity 2 _).2 (Units.ext (by
      have := x.ne_zero
      simp only [absU, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
        Units.val_mk0, Units.val_one, mul_pow, inv_pow, sq_abs]
      field_simp))⟩,
    ⟨absU x, (Units.mem_posSubgroup _).2 (abs_pos.2 x.ne_zero)⟩)
  left_inv p := by
    obtain ⟨k, a⟩ := p
    have hk := abs_signs k
    have ha : (0 : ℝ) < (a : ℝˣ) := (Units.mem_posSubgroup _).1 a.2
    have habs : absU (k * a) = a := Units.ext (by
      simp [absU, abs_mul, hk, abs_of_pos ha])
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext habs)
    simp only [habs, mul_inv_cancel_right]
  right_inv x := inv_mul_cancel_right x (absU x)
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
    exact mul_mul_mul_comm _ _ _ _
  continuous_toFun :=
    (continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  continuous_invFun :=
    (continuous_id.mul continuous_absU.inv).subtype_mk _ |>.prodMk
      (continuous_absU.subtype_mk _)

/-- `ℝˣ ≃ P = M = ⊤`. -/
def topC : ℝˣ ≃ₜ* (⊤ : Subgroup ℝˣ) :=
  { Subgroup.topEquiv.symm with
    continuous_toFun := continuous_id.subtype_mk _
    continuous_invFun := continuous_subtype_val }

theorem bot_eq_one (n : (⊥ : Subgroup ℝˣ)) : n = 1 := Subtype.ext (Subgroup.mem_bot.1 n.2)

/-- `da = exp₊ dt` on `ℝ_{>0}`. -/
def da : Measure posReals := Measure.map expPos volume

instance : da.IsHaarMeasure := isHaarMeasure_map_real expPos expPos_add

instance : SFinite da := by unfold da; infer_instance

instance : (Measure.count : Measure signs).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  open_pos _ _ hne := (Measure.count_ne_zero_iff).2 hne

instance : (Measure.count : Measure (⊥ : Subgroup ℝˣ)).IsHaarMeasure where
  lt_top_of_isCompact _ _ := measure_lt_top _ _
  open_pos _ _ hne := (Measure.count_ne_zero_iff).2 hne

/-- `dx = dm₁ da`, i.e. `dx / |x|` on `ℝˣ`. -/
def dx : Measure ℝˣ := Measure.map signAbs ((Measure.count : Measure signs).prod da)

instance : dx.IsHaarMeasure := by unfold dx; infer_instance

/-- `dp = dm = dx` on `P = M = G`. -/
def dTop : Measure (⊤ : Subgroup ℝˣ) := Measure.map topC dx

instance : dTop.IsHaarMeasure := by unfold dTop; infer_instance

/-- `dk`: counting measure on `{±1}`, normalised to total mass `1`. -/
def dk : Measure signs := ((Measure.count : Measure signs) Set.univ)⁻¹ • Measure.count

theorem count_univ_signs_ne_zero : (Measure.count : Measure signs) Set.univ ≠ 0 :=
  Measure.count_ne_zero_iff.2 Set.univ_nonempty

theorem dk_univ : dk Set.univ = 1 := by
  rw [dk, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel count_univ_signs_ne_zero (measure_ne_top _ _)

instance : IsProbabilityMeasure dk := ⟨dk_univ⟩

instance : dk.IsHaarMeasure :=
  Measure.IsHaarMeasure.smul Measure.count (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
    (ENNReal.inv_ne_top.2 count_univ_signs_ne_zero)

theorem integral_dx_mul_right (f : ℝˣ → ℂ) (k : ℝˣ) : ∫ x, f (x * k) ∂dx = ∫ x, f x ∂dx := by
  simp_rw [mul_comm _ k]
  exact integral_mul_left_eq_self f k

theorem integral_bot (g : (⊥ : Subgroup ℝˣ) → ℂ) : ∫ n, g n ∂Measure.count = g 1 := by
  have h : (Set.univ : Set (⊥ : Subgroup ℝˣ)) = {1} :=
    Set.eq_singleton_iff_unique_mem.2 ⟨trivial, fun n _ => bot_eq_one n⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall fun n => congrArg g (bot_eq_one n)),
    integral_const, measureReal_def, h, Measure.count_singleton]
  simp

theorem integral_top_mul (f : ℝˣ → ℂ) (k : ℝˣ) :
    ∫ p : (⊤ : Subgroup ℝˣ), f (p * k) ∂dTop = ∫ x, f x ∂dx := by
  have he : MeasurableEmbedding topC := topC.toHomeomorph.measurableEmbedding
  rw [dTop, he.integral_map (fun p : (⊤ : Subgroup ℝˣ) => f (p * k))]
  exact integral_dx_mul_right f k

theorem integral_bot_mul (f : ℝˣ → ℂ) (m k : ℝˣ) :
    ∫ n : (⊥ : Subgroup ℝˣ), f (m * n * k) ∂Measure.count = f (m * k) := by
  rw [integral_bot (fun n : (⊥ : Subgroup ℝˣ) => f (m * n * k))]
  simp

theorem integral_dk (c : ℂ) : ∫ _k, c ∂dk = c := by
  rw [integral_const, probReal_univ, one_smul]

theorem integral_signAbs (f : ℝˣ → ℂ) (hf : Continuous f) (hc : HasCompactSupport f) (k : ℝˣ) :
    ∫ m : signs, ∫ a : posReals, f (m * a * k) ∂da ∂Measure.count = ∫ x, f x ∂dx := by
  have he : MeasurableEmbedding signAbs := signAbs.toHomeomorph.measurableEmbedding
  rw [← integral_dx_mul_right f k, dx, he.integral_map (fun x => f (x * k))]
  refine (integral_prod (fun p : signs × posReals => f (signAbs p * k)) ?_).symm
  refine Continuous.integrable_of_hasCompactSupport
    (hf.comp (signAbs.continuous.mul continuous_const)) ?_
  exact (hc.comp_homeomorph (Homeomorph.mulRight k)).comp_homeomorph signAbs.toHomeomorph

/-- Arthur's compatible Haar measures for `GL₁(ℝ) = ℝˣ`: `K = M(ℝ)¹ = {±1}`, `P = M = G`,
`A = ℝ_{>0}`, `N = 1 = Γ`; `dk` has mass `1`, `dx = dm₁ da` (that is, `dt / |t|` on `ℝˣ`).
See more: Arthur, An Introduction to the Trace Formula, §7, p. 32. -/
def glOneReal : LeviHaarNormalisation ℝˣ signs ⊤ ⊤ signs posReals ⊥ ⊤ where
  dx := dx
  dk := dk
  dp := dTop
  dm := dTop
  dm₁ := Measure.count
  da := da
  dn := Measure.count
  isHaar := ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩
  dk_univ := dk_univ
  dn_quotient := ⟨Set.univ,
    { nullMeasurableSet := MeasurableSet.univ.nullMeasurableSet
      ae_covers := Filter.Eventually.of_forall fun _ => ⟨1, Set.mem_univ _⟩
      aedisjoint := fun g h hgh =>
        absurd (Subtype.ext ((bot_eq_one g.1).trans (bot_eq_one h.1).symm)) hgh },
    by
      have h : (Set.univ : Set (⊥ : Subgroup ℝˣ)) = {1} :=
        Set.eq_singleton_iff_unique_mem.2 ⟨trivial, fun n _ => bot_eq_one n⟩
      rw [h, Measure.count_singleton]⟩
  integral_pk f _ _ := by simp_rw [integral_top_mul, integral_dk]
  integral_mnk f _ _ := by simp_rw [integral_bot_mul, integral_top_mul, integral_dk]
  integral_mank f hf hc := by
    simp_rw [integral_bot_mul, integral_signAbs f hf hc, integral_dk]

end NT.Witnesses.NumberTheory.Automorphic.TraceFormula.Setup
