import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.Star
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Alternating.Curry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Poincaré lemma for forms of positive degree

A smooth closed form of positive degree on a star-shaped open set is the exterior derivative of a
smooth form, given by integration along the rays from the centre.

## Main results

* `Canon.contDiffOn_integral_zero_one`: an integral over the unit interval is smooth in a
  parameter that runs over an open set.
* `Canon.exists_extDeriv_eq`: the Poincaré lemma.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter MeasureTheory ContinuousAlternatingMap

namespace Canon

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The derivative under the integral sign. -/
theorem hasFDerivAt_integral_zero_one {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {U : Set P} (hU : IsOpen U) {V : Set (P × ℝ)} (hV : IsOpen V)
    (hUV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V) {F : P × ℝ → W} (hF : ContDiffOn ℝ ∞ F V) {p : P} (hp : p ∈ U) :
    HasFDerivAt (fun p => ∫ s in (0 : ℝ)..1, F (p, s))
      (∫ s in (0 : ℝ)..1, (fderiv ℝ F (p, s)).comp (.inl ℝ P ℝ)) p := by
  have hG : ContinuousOn (fun q => (fderiv ℝ F q).comp (.inl ℝ P ℝ)) V :=
    ((hF.fderiv_of_isOpen hV (m := ∞) (by simp)).continuousOn).clm_comp continuousOn_const
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp)
  have hsub : Metric.closedBall p ε ×ˢ uIcc (0 : ℝ) 1 ⊆ V := by
    rw [uIcc_of_le zero_le_one]
    exact (prod_mono hball Subset.rfl).trans hUV
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p ε).prod (isCompact_uIcc (a := (0 : ℝ))
    (b := 1))).exists_bound_of_continuousOn (hG.mono hsub)
  have hc : ∀ q ∈ Metric.closedBall p ε, ContinuousOn (fun s => F (q, s)) (uIcc 0 1) := fun q hq =>
    hF.continuousOn.comp (Continuous.prodMk_right q).continuousOn fun s hs => hsub ⟨hq, hs⟩
  refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (bound := fun _ => C) (Metric.closedBall_mem_nhds p hε)
    (Filter.mem_of_superset (Metric.closedBall_mem_nhds p hε) fun q hq =>
      ((hc q hq).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hc p (Metric.mem_closedBall_self hε.le)).intervalIntegrable
    (((hG.comp (Continuous.prodMk_right p).continuousOn fun s hs =>
      hsub ⟨Metric.mem_closedBall_self hε.le, hs⟩).mono uIoc_subset_uIcc).aestronglyMeasurable
      measurableSet_uIoc)
    (ae_of_all _ fun s hs q hq => hC (q, s) ⟨hq, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const (ae_of_all _ fun s hs q hq => ?_)
  exact ((hF.differentiableOn (by simp)).differentiableAt
    (hV.mem_nhds (hsub ⟨hq, uIoc_subset_uIcc hs⟩))).hasFDerivAt.comp q
      (hasFDerivAt_prodMk_left q s)

/-- The integral over the unit interval of an integrand that is smooth near `U × [0, 1]` is smooth
on `U`. -/
theorem contDiffOn_integral_zero_one {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [CompleteSpace W] {U : Set P} (hU : IsOpen U) {V : Set (P × ℝ)} (hV : IsOpen V)
    (hUV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V) {F : P × ℝ → W} (hF : ContDiffOn ℝ ∞ F V) :
    ContDiffOn ℝ ∞ (fun p => ∫ s in (0 : ℝ)..1, F (p, s)) U := by
  refine contDiffOn_infty.2 fun n => ?_
  induction n generalizing W with
  | zero =>
    exact contDiffOn_zero.2 fun p hp =>
      (hasFDerivAt_integral_zero_one hU hV hUV hF hp).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 by norm_cast,
      contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp => (hasFDerivAt_integral_zero_one hU hV hUV hF hp).differentiableAt
      |>.differentiableWithinAt, by simp, ?_⟩
    exact (ih ((hF.fderiv_of_isOpen hV (m := ∞) (by simp)).clm_comp contDiffOn_const)).congr
      fun p hp => (hasFDerivAt_integral_zero_one hU hV hUV hF hp).fderiv

-- for the norm on maps into alternating maps
set_option maxSynthPendingDepth 3

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {n : ℕ}

/-- **Poincaré lemma**: a smooth closed form of positive degree on a star-shaped open set is the
exterior derivative of a smooth form. -/
theorem exists_extDeriv_eq {U : Set E} (hU : IsOpen U) {a : E} (hstar : StarConvex ℝ a U)
    {α : E → E [⋀^Fin (n + 1)]→L[ℝ] F} (hω : ContDiffOn ℝ ∞ α U)
    (hclosed : ∀ v ∈ U, extDeriv α v = 0) :
    ∃ η : E → E [⋀^Fin n]→L[ℝ] F, ContDiffOn ℝ ∞ η U ∧ ∀ v ∈ U, extDeriv η v = α v := by
  let q : E × ℝ → E := fun z => a + z.2 • (z.1 - a)
  have hq : ContDiff ℝ ∞ q := by fun_prop
  let V : Set (E × ℝ) := q ⁻¹' U
  have hV : IsOpen V := hU.preimage hq.continuous
  have hUV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V := fun z hz => hstar.add_smul_sub_mem hz.1 hz.2.1 hz.2.2
  let curry := (curryLeftLI (𝕜 := ℝ) (E := E) (F := F) (n := n)).toContinuousLinearMap
  let G : E × ℝ → E [⋀^Fin n]→L[ℝ] F := fun z => z.2 ^ n • curry (α (q z)) (z.1 - a)
  have hG : ContDiffOn ℝ ∞ G V :=
    ((contDiff_snd.pow n).contDiffOn).smul <|
      (curry.contDiff.comp_contDiffOn (hω.comp hq.contDiffOn fun z hz => hz)).clm_apply
        (contDiff_fst.sub contDiff_const).contDiffOn
  refine ⟨fun v => ∫ t in (0 : ℝ)..1, G (v, t), contDiffOn_integral_zero_one hU hV hUV hG,
    fun v hv => ?_⟩
  have hd := (hasFDerivAt_integral_zero_one hU hV hUV hG hv).fderiv
  have hint : IntervalIntegrable (fun t : ℝ => (fderiv ℝ G (v, t)).comp (.inl ℝ E ℝ)) volume 0 1 :=
    by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    exact (((hG.fderiv_of_isOpen hV (m := ∞) (by simp)).continuousOn.comp
      (Continuous.prodMk_right v).continuousOn fun t ht => hUV ⟨hv, ht⟩)).clm_comp
      continuousOn_const
  set x := v - a with hx
  have hp : ∀ t ∈ Icc (0 : ℝ) 1, a + t • x ∈ U := fun t ht => hUV (mk_mem_prod hv ht)
  -- The alternated derivative of the integrand is a derivative along the ray.
  have key : ∀ t ∈ Icc (0 : ℝ) 1,
      alternatizeUncurryFinCLM ℝ E F ((fderiv ℝ G (v, t)).comp (.inl ℝ E ℝ)) =
        ((n + 1 : ℕ) * t ^ n) • α (a + t • x) +
          t ^ (n + 1) • fderiv ℝ α (a + t • x) x := by
    intro t ht
    set p := a + t • x
    have hωp : HasFDerivAt α (fderiv ℝ α p) p :=
      ((hω.differentiableOn (by simp)).differentiableAt (hU.mem_nhds (hp t ht))).hasFDerivAt
    have hGd : HasFDerivAt (fun w => G (w, t))
        (t ^ n • (curry (α p) + (ContinuousLinearMap.apply ℝ _ x).comp
          (curry.comp ((fderiv ℝ α p).comp (t • ContinuousLinearMap.id ℝ E))))) v := by
      have h1 : HasFDerivAt (fun w => a + t • (w - a)) (t • ContinuousLinearMap.id ℝ E) v :=
        (((hasFDerivAt_id v).sub_const a).const_smul t).const_add a
      have hc1 := hωp.comp v h1
      have hc2 : HasFDerivAt (fun w => curry (α (a + t • (w - a))))
          (curry.comp ((fderiv ℝ α p).comp (t • ContinuousLinearMap.id ℝ E))) v :=
        HasFDerivAt.comp (g := curry) v curry.hasFDerivAt hc1
      have h2 := ((hc2).clm_apply
        ((hasFDerivAt_id v).sub_const a)).const_smul (t ^ n)
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [x, p, curry]
    have hGt : (fderiv ℝ G (v, t)).comp (.inl ℝ E ℝ) =
        t ^ n • (curry (α p) + (ContinuousLinearMap.apply ℝ _ x).comp
          (curry.comp ((fderiv ℝ α p).comp (t • ContinuousLinearMap.id ℝ E)))) :=
      (((hG.differentiableOn (by simp)).differentiableAt
        (hV.mem_nhds (hUV ⟨hv, ht⟩))).hasFDerivAt.comp v (hasFDerivAt_prodMk_left v t)).unique hGd
    ext u
    have hrem : ∀ i : Fin (n + 1), i.succ.removeNth (Matrix.vecCons x u) =
        Matrix.vecCons x (i.removeNth u) := fun i => funext fun j => by
      induction j using Fin.cases <;> simp [Fin.removeNth, Fin.succ_succAbove_succ]
    have hc := congrArg (· (Matrix.vecCons x u)) (hclosed p (hp t ht))
    simp only [extDeriv, alternatizeUncurryFin_apply, Fin.sum_univ_succ (n := n + 1),
      Fin.val_zero, pow_zero, one_smul, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      hrem, pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply] at hc
    rw [show Fin.removeNth 0 (Matrix.vecCons x u) = u from funext fun j => by
      simp [Fin.removeNth], add_neg_eq_zero] at hc
    rw [hGt, map_smul, map_add, alternatizeUncurryFinCLM_apply, alternatizeUncurryFinCLM_apply,
      show curry (α p) = (α p).curryLeft from rfl, alternatizeUncurryFin_curryLeft]
    simp [alternatizeUncurryFin_apply, curry, hc, smul_comm _ t, smul_smul, Finset.smul_sum,
      pow_succ, mul_comm]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Nat.cast_add, Nat.cast_one]
  rw [extDeriv, hd, ← alternatizeUncurryFinCLM_apply,
    ← (alternatizeUncurryFinCLM ℝ E F).intervalIntegral_comp_comm hint]
  rw [intervalIntegral.integral_congr (g := fun t => ((n + 1 : ℕ) * t ^ n) • α (a + t • x) +
    t ^ (n + 1) • fderiv ℝ α (a + t • x) x) fun t ht => key t (by rwa [← uIcc_of_le zero_le_one])]
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t => t ^ (n + 1) • α (a + t • x))
      (((n + 1 : ℕ) * t ^ n) • α (a + t • x) + t ^ (n + 1) • fderiv ℝ α (a + t • x) x) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 := ((hω.differentiableOn (by simp)).differentiableAt
      (hU.mem_nhds (hp t ht))).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const x).const_add a)
    have h2 := (hasDerivAt_pow (n + 1) t).smul h1
    refine h2.congr_deriv ?_
    simp [add_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder]
  · simp [x]
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le zero_le_one]
    have hray : ContinuousOn (fun t : ℝ => a + t • x) (Icc 0 1) := by fun_prop
    exact ((by fun_prop : ContinuousOn (fun t : ℝ => ((n + 1 : ℕ) : ℝ) * t ^ n) (Icc 0 1)).smul
      (hω.continuousOn.comp hray hp)).add ((continuousOn_pow (n + 1)).smul
        (((hω.continuousOn_fderiv_of_isOpen hU (by simp)).comp hray hp).clm_apply
          continuousOn_const))

end Canon
