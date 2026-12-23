import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Order.IntermediateValue

open Bundle OnePoint Filter Topology Complex

namespace Canon.Models.TautologicalLineOnePoint

/-- The affine coordinate `[1 : z] ↦ z` of `ℂP¹`, extended by `1` at `∞`. -/
noncomputable def affineCoord : OnePoint ℂ → ℂ := fun x => OnePoint.elim x 1 id

/-- At a finite point `↑z` the affine coordinate is `z`. -/
theorem affineCoord_coe (z : ℂ) : affineCoord z = z := rfl

/-- The two chart domains: `U₀ = ℂ` and `U₁ = ℂP¹ ∖ {0}`. -/
def chart : Fin 2 → Set (OnePoint ℂ)
  | 0 => Set.range ((↑) : ℂ → OnePoint ℂ)
  | 1 => {x | x ≠ ((0 : ℂ) : OnePoint ℂ)}

/-- On the overlap `U₀ ∩ U₁ = ℂˣ` the affine coordinate does not vanish. -/
theorem affineCoord_ne_zero {x : OnePoint ℂ} (h₀ : x ∈ chart 0) (h₁ : x ∈ chart 1) :
    affineCoord x ≠ 0 := by
  obtain ⟨z, rfl⟩ := h₀
  rintro rfl
  exact h₁ rfl

/-- The affine coordinate is continuous on `U₀ = ℂ`. -/
theorem continuousOn_affineCoord : ContinuousOn affineCoord (chart 0) := by
  rintro _ ⟨z, rfl⟩
  exact (isOpenEmbedding_coe.continuousAt_iff (g := affineCoord).1
    continuous_id.continuousAt).continuousWithinAt

/-- The vector bundle core of the tautological line bundle `γ¹` over `ℂP¹`: fibre `ℂ`, two
charts, transition `g ^ (j - i)` with `g` the affine coordinate. -/
noncomputable def tautologicalCore : VectorBundleCore ℂ (OnePoint ℂ) ℂ (Fin 2) where
  baseSet := chart
  isOpen_baseSet
    | 0 => isOpen_range_coe
    | 1 => isOpen_ne_fun continuous_id continuous_const
  indexAt x := OnePoint.elim x 1 fun _ => 0
  mem_baseSet_at x := by
    induction x using OnePoint.rec with
    | infty => exact infty_ne_coe 0
    | coe z => exact ⟨z, rfl⟩
  coordChange i j x := (affineCoord x ^ ((j : ℤ) - i)) • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i x _ v := by simp
  continuousOn_coordChange i j := by
    refine ((continuous_id.smul continuous_const :
      Continuous fun c : ℂ => c • ContinuousLinearMap.id ℂ ℂ)).comp_continuousOn ?_
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Nat.cast_zero, Nat.cast_one, sub_self, zpow_zero]
    · exact continuousOn_const
    · simpa using continuousOn_affineCoord.mono Set.inter_subset_left
    · exact (continuousOn_affineCoord.mono Set.inter_subset_right).zpow₀ _ fun x hx =>
        Or.inl (affineCoord_ne_zero hx.2 hx.1)
    · exact continuousOn_const
  coordChange_comp i j k x hx v := by
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, smul_smul]
    congr 1
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hi hj hk ⊢ <;>
      first
      | rfl
      | field_simp [affineCoord_ne_zero hi hj]
      | field_simp [affineCoord_ne_zero hj hi]

/-- The clutching is not the identity: from chart `U₀` to chart `U₁` over `↑2` the transition
multiplies by `2`. -/
theorem coordChange_zero_one_two :
    tautologicalCore.coordChange 0 1 ((2 : ℂ) : OnePoint ℂ) 1 = 2 := by
  simp [tautologicalCore, affineCoord_coe]

/-- The second affine coordinate `[w : 1] ↦ w` of `ℂP¹` (so `↑z ↦ z⁻¹`, `∞ ↦ 0`). -/
noncomputable def invCoord : OnePoint ℂ → ℂ := fun x => OnePoint.elim x 0 fun z => z⁻¹

/-- The second affine coordinate is continuous on `U₁ = ℂP¹ ∖ {0}`. -/
theorem continuousOn_invCoord : ContinuousOn invCoord (chart 1) := by
  intro x hx
  refine (ContinuousAt.continuousWithinAt ?_)
  induction x using OnePoint.rec with
  | infty =>
    refine continuousAt_infty'.2 ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_inv₀_cobounded
  | coe z =>
    have hz : z ≠ 0 := fun h => hx (h ▸ rfl)
    exact isOpenEmbedding_coe.continuousAt_iff (g := invCoord).1
      (continuousAt_inv₀ hz)

/-- The point of `ℂ²` named by a point of the total space: over `↑z = [1 : z]` the coordinate `a`
names `a • (1, z)`; over `∞ = [0 : 1]` the coordinate `b` names `b • (0, 1)`. -/
noncomputable def toLine (p : TotalSpace ℂ tautologicalCore.Fiber) : ℂ × ℂ :=
  OnePoint.elim p.1 ((0 : ℂ), (show ℂ from p.2)) fun z => ((show ℂ from p.2), (show ℂ from p.2) * z)

/-- Over `↑z`, the coordinate `a` names the point `a • (1, z)` of the line `ℂ (1, z)`. -/
theorem toLine_coe (z : ℂ) (a : ℂ) :
    toLine ⟨(z : OnePoint ℂ), a⟩ = a • ((1 : ℂ), z) := by
  simp [toLine, Prod.smul_mk, mul_comm]

/-- Over `∞`, the coordinate `b` names the point `b • (0, 1)` of the line `ℂ (0, 1)`. -/
theorem toLine_infty (b : ℂ) : toLine ⟨(∞ : OnePoint ℂ), b⟩ = b • ((0 : ℂ), (1 : ℂ)) := by
  simp [toLine, Prod.smul_mk]

/-- The transition `coordChange i j x` multiplies by `affineCoord x ^ (j - i)`. -/
theorem coordChange_apply (i j : Fin 2) (x : OnePoint ℂ) (v : ℂ) :
    tautologicalCore.coordChange i j x v = affineCoord x ^ ((j : ℤ) - i) * v := by
  simp [tautologicalCore]

/-- `toLine` over `U₀`, through the chart `U₀`. -/
theorem toLine_chart_zero (w v : ℂ) : toLine ⟨(w : OnePoint ℂ), v⟩ =
    (tautologicalCore.coordChange 0 0 w v,
      tautologicalCore.coordChange 0 0 w v * affineCoord w) := by
  simp [toLine, coordChange_apply, affineCoord]

/-- `toLine` over `U₁ ∖ {∞}`, through the chart `U₁`. -/
theorem toLine_chart_one_coe {w : ℂ} (hw : w ≠ 0) (v : ℂ) : toLine ⟨(w : OnePoint ℂ), v⟩ =
    (tautologicalCore.coordChange 0 1 w v * invCoord w, tautologicalCore.coordChange 0 1 w v) := by
  simp only [toLine, coordChange_apply, affineCoord, invCoord]
  simp
  field_simp
  trivial

/-- `toLine` over `∞`, through the chart `U₁`. -/
theorem toLine_chart_one_infty (v : ℂ) : toLine ⟨(∞ : OnePoint ℂ), v⟩ =
    (tautologicalCore.coordChange 1 1 ∞ v * invCoord ∞, tautologicalCore.coordChange 1 1 ∞ v) := by
  simp [toLine, coordChange_apply, invCoord]

/-- The map `p ↦ (π p, toLine p)`, from the total space into `ℂP¹ × ℂ²`, is continuous. -/
theorem continuous_toLine :
    Continuous fun p : TotalSpace ℂ tautologicalCore.Fiber => (p.1, toLine p) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.1 ∈ chart 0
  · let e := tautologicalCore.localTriv 0
    have hs : e.source ∈ 𝓝 p := e.open_source.mem_nhds hp
    have g : ContinuousOn (fun q : OnePoint ℂ × ℂ => (q.1, (q.2, q.2 * affineCoord q.1)))
        (chart 0 ×ˢ Set.univ) :=
      continuousOn_fst.prodMk (continuousOn_snd.prodMk (continuousOn_snd.mul
        (continuousOn_affineCoord.comp continuousOn_fst fun q hq => hq.1)))
    refine ((g.comp e.continuousOn fun q hq => ?_).congr fun q hq => ?_).continuousAt hs
    · exact e.map_source hq
    · obtain ⟨w, hw⟩ : q.1 ∈ chart 0 := hq
      obtain ⟨x, v⟩ := q
      subst hw
      exact congrArg (Prod.mk _) (toLine_chart_zero w v)
  · have hp1 : p.1 ∈ chart 1 := by
      rintro h
      exact hp ⟨0, h.symm⟩
    let e := tautologicalCore.localTriv 1
    have hs : e.source ∈ 𝓝 p := e.open_source.mem_nhds hp1
    have g : ContinuousOn (fun q : OnePoint ℂ × ℂ => (q.1, (q.2 * invCoord q.1, q.2)))
        (chart 1 ×ˢ Set.univ) :=
      continuousOn_fst.prodMk ((continuousOn_snd.mul
        (continuousOn_invCoord.comp continuousOn_fst fun q hq => hq.1)).prodMk continuousOn_snd)
    refine ((g.comp e.continuousOn fun q hq => ?_).congr fun q hq => ?_).continuousAt hs
    · exact e.map_source hq
    · obtain ⟨x, v⟩ := q
      have hq1 : x ∈ chart 1 := hq
      induction x using OnePoint.rec with
      | infty => exact congrArg (Prod.mk _) (toLine_chart_one_infty v)
      | coe w =>
        exact congrArg (Prod.mk _) (toLine_chart_one_coe (fun h => hq1 (h ▸ rfl)) v)

/-- A continuous nowhere-vanishing function on `ℂ` has a continuous logarithm. -/
theorem exists_continuous_log {g : ℂ → ℂ} (hg : Continuous g) (h0 : ∀ z, g z ≠ 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ z, exp (L z) = g z := by
  obtain ⟨F, ⟨-, hF⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun z => (⟨g z, h0 z⟩ : {z : ℂ // z ≠ 0}), hg.subtype_mk _⟩) 0 (log (g 0))
    (Subtype.ext (exp_log (h0 0)))
  exact ⟨F, F.continuous, fun z => congrArg Subtype.val (congrFun hF z)⟩

/-- A continuous integer-valued function on `[0, 2π]` takes the same value at both ends. -/
theorem eq_of_continuous_int_valued {g : ℝ → ℝ} (hg : Continuous g)
    (hZ : ∀ t, ∃ n : ℤ, g t = n) : g (2 * Real.pi) = g 0 := by
  by_contra hne
  obtain ⟨m, hm⟩ := hZ 0
  obtain ⟨k, hk⟩ := hZ (2 * Real.pi)
  have h2 : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc' h2 hg.continuousOn
      (show g (2 * Real.pi) + 1 / 2 ∈ Set.Icc (g (2 * Real.pi)) (g 0) by
        rw [hm, hk] at hlt ⊢
        have h' : k + 1 ≤ m := by exact_mod_cast hlt
        have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h'
        constructor <;> linarith)
    obtain ⟨n, hn⟩ := hZ t
    rw [hn, hk] at ht
    have h1 : ((n - k : ℤ) : ℝ) = 1 / 2 := by push_cast; linarith
    have : (n - k : ℤ) * 2 = 1 := by exact_mod_cast (by linarith : ((n - k : ℤ) : ℝ) * 2 = 1)
    omega
  · obtain ⟨t, -, ht⟩ := intermediate_value_Icc h2 hg.continuousOn
      (show g 0 + 1 / 2 ∈ Set.Icc (g 0) (g (2 * Real.pi)) by
        rw [hm, hk] at hlt ⊢
        have h' : m + 1 ≤ k := by exact_mod_cast hlt
        have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h'
        constructor <;> linarith)
    obtain ⟨n, hn⟩ := hZ t
    rw [hn, hm] at ht
    have : (n - m : ℤ) * 2 = 1 := by
      exact_mod_cast (by push_cast; linarith : ((n - m : ℤ) : ℝ) * 2 = 1)
    omega

/-- There is no continuous logarithm of `z` on `ℂ ∖ {0}`. -/
theorem not_exists_log_punctured :
    ¬ ∃ f : ℂ → ℂ, ContinuousOn f {0}ᶜ ∧ ∀ z, z ≠ 0 → exp (f z) = z := by
  rintro ⟨f, hf, hexp⟩
  set φ : ℝ → ℂ := fun t => f (exp (t * I)) - t * I
  have hφ : Continuous φ := by
    refine (hf.comp_continuous (by fun_prop) fun t => exp_ne_zero _).sub (by fun_prop)
  have hZ : ∀ t, ∃ n : ℤ, (φ t).im / (2 * Real.pi) = n := fun t => by
    have h1 : exp (φ t) = 1 := by
      simp only [φ, exp_sub, hexp _ (exp_ne_zero _), div_self (exp_ne_zero _)]
    obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h1
    refine ⟨n, ?_⟩
    rw [hn]
    simp [Real.pi_ne_zero]
  have key := eq_of_continuous_int_valued (by fun_prop) hZ
  have e : exp ((2 * Real.pi : ℝ) * I) = exp ((0 : ℝ) * I) := by
    push_cast; rw [exp_two_pi_mul_I, zero_mul, exp_zero]
  simp only [φ, e, sub_im, mul_im, ofReal_re, I_im, ofReal_im, I_re, mul_zero, add_zero,
    mul_one] at key
  field_simp at key
  linarith [Real.pi_pos]

/-- The point `[w : 1]` of `ℂP¹ = OnePoint ℂ`: `∞` for `w = 0`, else `↑(w⁻¹)`. -/
noncomputable def secondChartPoint (w : ℂ) : OnePoint ℂ :=
  if w = 0 then (∞ : OnePoint ℂ) else ((w⁻¹ : ℂ) : OnePoint ℂ)

/-- `w ↦ [w : 1]` is continuous. -/
theorem continuous_secondChartPoint : Continuous secondChartPoint := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  by_cases hw : w = 0
  · subst hw
    show Tendsto secondChartPoint (𝓝 0) (𝓝 (secondChartPoint 0))
    rw [← nhdsNE_sup_pure, tendsto_sup]
    refine ⟨?_, tendsto_pure_nhds _ _⟩
    have h1 : Tendsto (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) (𝓝[≠] 0) (𝓝 ∞) := by
      refine tendsto_coe_infty.comp ?_
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_nhdsNE_zero
    simp only [secondChartPoint]
    refine h1.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    simp [secondChartPoint, show x ≠ 0 from hx]
  · have h1 : ContinuousAt (fun w : ℂ => ((w⁻¹ : ℂ) : OnePoint ℂ)) w :=
      continuous_coe.continuousAt.comp (continuousAt_inv₀ hw)
    refine h1.congr (Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds hw) fun x hx => ?_)
    simp [secondChartPoint, show x ≠ 0 from hx]

/-- The tautological line bundle over `ℂP¹` has no nowhere-vanishing section: there is no continuous
`F : ℂP¹ → ℂ²`, nowhere `0`, with `F [1 : z]` on the line `ℂ (1, z)` and `F ∞` on the line
`ℂ (0, 1)`. -/
theorem not_exists_nonvanishing_line_section :
    ¬ ∃ F : OnePoint ℂ → ℂ × ℂ, Continuous F ∧ (∀ x, F x ≠ 0) ∧
      (∀ z : ℂ, (F z).2 = (F z).1 * z) ∧ (F ∞).1 = 0 := by
  rintro ⟨F, hF, h0, hz, hinf⟩
  have ha0 : ∀ z : ℂ, (F z).1 ≠ 0 := fun z ha =>
    h0 z (Prod.ext ha (by rw [hz, ha, zero_mul]; rfl))
  have hb0 : ∀ w : ℂ, (F (secondChartPoint w)).2 ≠ 0 := fun w => by
    by_cases hw : w = 0
    · simp only [secondChartPoint, if_pos hw]
      exact fun hb => h0 ∞ (Prod.ext hinf hb)
    · simp only [secondChartPoint, if_neg hw]
      rw [hz]
      exact mul_ne_zero (ha0 _) (inv_ne_zero hw)
  obtain ⟨L, hL, hLe⟩ := exists_continuous_log (g := fun z : ℂ => (F z).1)
    (continuous_fst.comp (hF.comp continuous_coe)) ha0
  obtain ⟨M, hM, hMe⟩ := exists_continuous_log (g := fun w : ℂ => (F (secondChartPoint w)).2)
    (continuous_snd.comp (hF.comp continuous_secondChartPoint)) hb0
  refine not_exists_log_punctured ⟨fun z => M z⁻¹ - L z, ?_, fun z hz0 => ?_⟩
  · exact ((hM.comp_continuousOn (continuousOn_inv₀)).sub hL.continuousOn)
  · rw [exp_sub, hMe, hLe]
    simp only [secondChartPoint, inv_eq_zero, if_neg hz0, inv_inv]
    rw [hz]
    field_simp [ha0 z]

end Canon.Models.TautologicalLineOnePoint
