import Canon.Other.Proofs.Lemmas.Analysis.GlobalIntegralCurve
import Canon.Other.Proofs.Lemmas.Analysis.PostcompSmooth
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth dependence of flows on initial values and time

The flow of a bounded, Lipschitz, smooth vector field on a Banach space is smooth in time and
initial value together. For a short time `τ` the curve through `x` solves `α - ∫ V ∘ α = x` in the
continuous functions on `[0, τ]`, where the left side is a smooth homeomorphism with invertible
derivative; so `Φ τ` is smooth. Applying this to the field `(x, s) ↦ (sin s • V x, 0)` gives
smoothness in both variables near time zero, and the group law spreads it to all times.

## Main results

* `flow_add`: the group law;
* `contDiff_flow`: joint smoothness;
* `exists_smoothFlow`: existence of a smooth flow.
-/

open Set Metric Filter MeasureTheory
open scoped NNReal ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integration from `0` on the continuous functions on `[0, τ]`. -/
noncomputable def primitiveCLM (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ : ℝ} (hτ : 0 ≤ τ) : C(Icc (0 : ℝ) τ, E) →L[ℝ] C(Icc (0 : ℝ) τ, E) :=
  LinearMap.mkContinuous (E := C(Icc (0 : ℝ) τ, E)) (F := C(Icc (0 : ℝ) τ, E))
    { toFun := fun g => ⟨fun t => ∫ s in (0 : ℝ)..t, IccExtend hτ g s,
        (intervalIntegral.continuous_primitive
          (fun a b => (g.continuous.Icc_extend' (h := hτ)).intervalIntegrable a b) 0).comp
          continuous_subtype_val⟩
      map_add' := fun f g => by
        ext t
        exact intervalIntegral.integral_add
          ((f.continuous.Icc_extend' (h := hτ)).intervalIntegrable _ _)
          ((g.continuous.Icc_extend' (h := hτ)).intervalIntegrable _ _)
      map_smul' := fun c g => by
        ext t
        exact intervalIntegral.integral_smul c _ }
    τ fun g => by
      refine (ContinuousMap.norm_le _ (mul_nonneg hτ (norm_nonneg g))).2 fun t => ?_
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖g‖)
        fun s _ => g.norm_coe_le_norm _).trans ?_
      rw [sub_zero, abs_of_nonneg t.2.1, mul_comm]
      exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg g)

variable {V : E → E} {K L : ℝ≥0} {Φ : ℝ → E → E}

omit [CompleteSpace E] in
/-- The group law of a flow. -/
theorem flow_add (hV : LipschitzWith K V) (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun u => Φ u x) (V (Φ t x)) t) (s t : ℝ) (x : E) :
    Φ (s + t) x = Φ s (Φ t x) :=
  congrFun (integralCurve_unique hV (γ := fun u => Φ (u + t) x) (δ := fun u => Φ u (Φ t x))
    (fun u => (hΦ x _).comp_add_const u t) (hΦ _) (t₀ := 0) (by simp only [zero_add, h0])) s

omit [CompleteSpace E] in
/-- A curve with the field as velocity between two times around zero is an orbit there. -/
theorem eqOn_flow (hV : LipschitzWith K V) (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun u => Φ u x) (V (Φ t x)) t) {γ : ℝ → E} {a b : ℝ} (ha : a ≤ 0)
    (hb : 0 ≤ b) (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (V (γ t)) t) :
    EqOn (fun t => Φ t (γ 0)) γ (Icc a b) := by
  intro t ht
  rcases le_total 0 t with h | h
  · exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => V) (s := fun _ => univ)
      (fun u _ => hV.lipschitzOnWith) (fun u _ => (hΦ _ u).continuousAt.continuousWithinAt)
      (fun u _ => (hΦ _ u).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun u hu => (hγ u ⟨ha.trans hu.1, hu.2⟩).continuousAt.continuousWithinAt)
      (fun u hu => (hγ u ⟨ha.trans hu.1, hu.2.le⟩).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (h0 _) ⟨h, ht.2⟩
  · exact ODE_solution_unique_of_mem_Icc_left (v := fun _ => V) (s := fun _ => univ)
      (fun u _ => hV.lipschitzOnWith) (fun u _ => (hΦ _ u).continuousAt.continuousWithinAt)
      (fun u _ => (hΦ _ u).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun u hu => (hγ u ⟨hu.1, hu.2.trans hb⟩).continuousAt.continuousWithinAt)
      (fun u hu => (hγ u ⟨hu.1.le, hu.2.trans hb⟩).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (h0 _) ⟨ht.1, h⟩

/-- For a short time the flow is smooth in the initial value. -/
theorem contDiff_flow_time (hV : LipschitzWith K V) (hs : ContDiff ℝ ∞ V) (h0 : ∀ x, Φ 0 x = x)
    (hΦ : ∀ x t, HasDerivAt (fun u => Φ u x) (V (Φ t x)) t) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτK : τ * K < 1) : ContDiff ℝ ∞ (Φ τ) := by
  let X := C(Icc (0 : ℝ) τ, E)
  let Vc : C(E, E) := ⟨V, hs.continuous⟩
  let J : X →L[ℝ] X := primitiveCLM E hτ
  let G : X → X := fun a => a - J (Vc.comp a)
  have hJ : ‖J‖ ≤ τ := LinearMap.mkContinuous_norm_le _ hτ _
  have hτK' : (Real.toNNReal τ * K : ℝ≥0) < 1 := by
    rw [← NNReal.coe_lt_coe]
    simpa [hτ] using hτK
  have happ : ApproximatesLinearOn G ((ContinuousLinearEquiv.refl ℝ X : X ≃L[ℝ] X) : X →L[ℝ] X)
      univ (Real.toNNReal τ * K) := by
    intro a _ b _
    have hle : ‖Vc.comp b - Vc.comp a‖ ≤ K * ‖a - b‖ :=
      (ContinuousMap.norm_le _ (mul_nonneg K.coe_nonneg (norm_nonneg _))).2 fun t =>
        (hV.norm_sub_le (b t) (a t)).trans <| by
          rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left ((a - b).norm_coe_le_norm t) K.coe_nonneg
    have heq : G a - G b - (a - b) = J (Vc.comp b - Vc.comp a) := by
      simp only [G, map_sub]
      abel
    show ‖G a - G b - (a - b)‖ ≤ (Real.toNNReal τ * K : ℝ≥0) * ‖a - b‖
    rw [heq, NNReal.coe_mul, Real.coe_toNNReal τ hτ, mul_assoc]
    exact J.le_of_opNorm_le_of_le hJ hle
  have hc : Subsingleton X ∨
      Real.toNNReal τ * K < ‖((ContinuousLinearEquiv.refl ℝ X).symm : X →L[ℝ] X)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial X with h | h
    · exact .inl h
    · refine .inr ?_
      have : ‖((ContinuousLinearEquiv.refl ℝ X).symm : X →L[ℝ] X)‖₊ = 1 :=
        NNReal.eq ContinuousLinearMap.norm_id
      rwa [this, inv_one]
  let e : X ≃ₜ X := happ.toHomeomorph G hc
  obtain ⟨V', hV'c, hV'⟩ : ∃ V' : E → E →L[ℝ] E, Continuous V' ∧ ∀ y, HasFDerivAt V (V' y) y :=
    ⟨fderiv ℝ V, hs.continuous_fderiv (by simp),
      fun y => (hs.differentiable (by simp) y).hasFDerivAt⟩
  let P : X → X →L[ℝ] X := fun a =>
    J.comp (pointwiseApply ((⟨V', hV'c⟩ : C(E, E →L[ℝ] E)).comp a))
  have hP : ∀ a, ‖P a‖ < 1 := fun a => by
    refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hτ K.coe_nonneg)
      fun h => ?_)
      hτK
    rw [mul_assoc]
    refine J.le_of_opNorm_le_of_le hJ
      ((ContinuousMap.norm_le _ (mul_nonneg K.coe_nonneg (norm_nonneg h))).2 fun t => ?_)
    show ‖V' (a t) (h t)‖ ≤ _
    refine ((V' (a t)).le_of_opNorm_le ?_ _).trans
      (mul_le_mul_of_nonneg_left (h.norm_coe_le_norm t) K.coe_nonneg)
    rw [← (hV' (a t)).fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ hV
  have hG : ContDiff ℝ ∞ G :=
    contDiff_id.sub ((ContinuousLinearMap.contDiff J).comp (contDiff_postcomp (φ := Vc) hs))
  have hes : ContDiff ℝ ∞ e.symm :=
    e.contDiff_symm (f₀' := fun a =>
      ContinuousLinearEquiv.unitsEquiv ℝ X (Units.oneSub (P a) (hP a)))
      (fun a => (hasFDerivAt_id a).sub (J.hasFDerivAt.comp a (hasFDerivAt_postcomp hV' hV'c a))) hG
  let c : E →L[ℝ] X :=
    LinearMap.mkContinuous (E := E) (F := X)
      { toFun := fun x => ContinuousMap.const _ x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl } 1 fun x => by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun _ => le_rfl
  have hend : ContDiff ℝ ∞ fun x => (e.symm (c x)) ⟨τ, right_mem_Icc.2 hτ⟩ :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := X)
      (ContinuousMap.evalCLM ℝ (⟨τ, right_mem_Icc.2 hτ⟩ : Icc (0 : ℝ) τ))).comp
      (hes.comp c.contDiff)
  suffices hfun : ∀ x, Φ τ x = e.symm (c x) ⟨τ, right_mem_Icc.2 hτ⟩ by
    rwa [funext hfun]
  intro x
  have hcont : Continuous fun u => Φ u x :=
    continuous_iff_continuousAt.2 fun u => (hΦ x u).continuousAt
  let α : X := ⟨fun t => Φ t x, hcont.comp continuous_subtype_val⟩
  have hα : e α = c x := by
    ext t
    show Φ t x - ∫ s in (0 : ℝ)..t, IccExtend hτ (Vc.comp α) s = x
    have hint : ∫ s in (0 : ℝ)..t, IccExtend hτ (Vc.comp α) s =
        ∫ s in (0 : ℝ)..t, V (Φ s x) := intervalIntegral.integral_congr fun s hs' => by
      rw [uIcc_of_le t.2.1] at hs'
      exact IccExtend_of_mem hτ _ ⟨hs'.1, hs'.2.trans t.2.2⟩
    rw [hint, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hΦ x s)
      ((hs.continuous.comp hcont).intervalIntegrable _ _), h0, sub_sub_cancel]
  show Φ τ x = e.symm (c x) ⟨τ, _⟩
  rw [← hα, e.symm_apply_apply]
  rfl

/-- The flow of a bounded Lipschitz smooth field is smooth in time and initial value together. -/
theorem contDiff_flow (hV : LipschitzWith K V) (hL : ∀ x, ‖V x‖ ≤ L) (hs : ContDiff ℝ ∞ V)
    (h0 : ∀ x, Φ 0 x = x) (hΦ : ∀ x t, HasDerivAt (fun u => Φ u x) (V (Φ t x)) t) :
    ContDiff ℝ ∞ fun p : ℝ × E => Φ p.1 p.2 := by
  -- the rescaled field on `E × ℝ`
  have hW : LipschitzWith (K + L) fun p : E × ℝ => (Real.sin p.2 • V p.1, (0 : ℝ)) := by
    refine LipschitzWith.of_dist_le_mul fun p q => ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_add, add_mul, Prod.mk_sub_mk, sub_self,
      Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
    calc ‖Real.sin p.2 • V p.1 - Real.sin q.2 • V q.1‖
        = ‖Real.sin p.2 • (V p.1 - V q.1) + (Real.sin p.2 - Real.sin q.2) • V q.1‖ := by
          rw [smul_sub, sub_smul]; congr 1; abel
      _ ≤ ‖Real.sin p.2‖ * ‖V p.1 - V q.1‖ + ‖Real.sin p.2 - Real.sin q.2‖ * ‖V q.1‖ :=
          (norm_add_le _ _).trans (by rw [norm_smul, norm_smul])
      _ ≤ K * ‖p - q‖ + L * ‖p - q‖ := by
          gcongr ?_ + ?_
          · refine (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans ?_
            exact (hV.norm_sub_le _ _).trans
              (mul_le_mul_of_nonneg_left (norm_fst_le (p - q)) K.coe_nonneg)
          · rw [mul_comm (L : ℝ)]
            refine mul_le_mul ((Real.lipschitzWith_sin.norm_sub_le _ _).trans ?_) (hL _)
              (norm_nonneg _) (norm_nonneg _)
            rw [NNReal.coe_one, one_mul]
            exact norm_snd_le (p - q)
  obtain ⟨τ, hτ, hτK⟩ : ∃ τ : ℝ, 0 < τ ∧ τ * (K + L : ℝ≥0) < 1 := by
    refine ⟨1 / ((K + L : ℝ≥0) + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  have hF : ContDiff ℝ ∞ fun p : E × ℝ => (Φ (Real.sin p.2 * τ) p.1, p.2) := by
    refine contDiff_flow_time (Φ := fun u (p : E × ℝ) => (Φ (Real.sin p.2 * u) p.1, p.2)) hW
      (((Real.contDiff_sin.comp contDiff_snd).smul (hs.comp contDiff_fst)).prodMk contDiff_const)
      (fun p => by simp [h0]) (fun p t => ?_) hτ.le hτK
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const t p.2)
    simpa [Function.comp_def] using (hΦ p.1 _).scomp t ((hasDerivAt_id t).const_mul (Real.sin p.2))
  -- smoothness near time zero
  have hsmall : ∀ t : ℝ, |t| < τ → ∀ x, ContDiffAt ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) (t, x) := by
    intro t ht x
    have harc : ContDiffAt ℝ ∞ (fun p : ℝ × E => (p.2, Real.arcsin (p.1 / τ))) (t, x) := by
      refine contDiffAt_snd.prodMk ?_
      have h := abs_lt.1 ht
      refine (Real.contDiffAt_arcsin ?_ ?_).comp (t, x) (contDiffAt_fst.div_const τ)
      · exact (lt_div_iff₀ hτ |>.2 (by linarith)).ne'
      · exact ((div_lt_one hτ).2 h.2).ne
    refine (hF.fst.contDiffAt.comp (t, x) harc).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.preimage_mem_nhds
      (Ioo_mem_nhds (abs_lt.1 ht).1 (abs_lt.1 ht).2)] with p hp
    have hp' : -τ < p.1 ∧ p.1 < τ := hp
    show Φ p.1 p.2 = Φ (Real.sin (Real.arcsin (p.1 / τ)) * τ) p.2
    rw [Real.sin_arcsin (le_div_iff₀ hτ |>.2 (by linarith)) ((div_le_one hτ).2 hp'.2.le),
      div_mul_cancel₀ _ hτ.ne']
  -- every time map is smooth
  have htime : ∀ a, ContDiff ℝ ∞ (Φ a) := by
    intro a
    obtain ⟨n, hn⟩ := exists_nat_gt (|a| / τ)
    have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
    have hd : ContDiff ℝ ∞ (Φ (a / n)) := contDiff_iff_contDiffAt.2 fun x => by
      have hb : |a / n| < τ := by
        rwa [abs_div, abs_of_pos hn0, div_lt_iff₀ hn0, mul_comm, ← div_lt_iff₀ hτ]
      exact (hsmall _ hb x).comp x (contDiffAt_const.prodMk contDiffAt_id)
    have hk : ∀ k : ℕ, ContDiff ℝ ∞ (Φ (k * (a / n))) := by
      intro k
      induction k with
      | zero =>
        rw [Nat.cast_zero, zero_mul, funext h0]
        exact contDiff_id
      | succ k ih =>
        have : Φ ((k + 1 : ℕ) * (a / n)) = Φ (k * (a / n)) ∘ Φ (a / n) := funext fun x => by
          rw [Function.comp_apply, ← flow_add hV h0 hΦ]
          congr 1
          push_cast
          ring
        rw [this]
        exact ih.comp hd
    have h := hk n
    rwa [mul_div_cancel₀ _ hn0.ne'] at h
  refine contDiff_iff_contDiffAt.2 fun ⟨a, x⟩ => ?_
  have hsplit : (fun p : ℝ × E => Φ p.1 p.2) = fun p => Φ (p.1 - a) (Φ a p.2) := funext fun p => by
    rw [← flow_add hV h0 hΦ, sub_add_cancel]
  rw [hsplit]
  refine ContDiffAt.comp (a, x) (g := fun p : ℝ × E => Φ p.1 p.2)
    (f := fun p : ℝ × E => (p.1 - a, Φ a p.2)) ?_
    ((contDiffAt_fst.sub contDiffAt_const).prodMk ((htime a).contDiffAt.comp _ contDiffAt_snd))
  rw [sub_self]
  exact hsmall 0 (by rwa [abs_zero]) _

/-- A bounded Lipschitz smooth field has a smooth flow for all times. -/
theorem exists_smoothFlow (hV : LipschitzWith K V) (hL : ∀ x, ‖V x‖ ≤ L) (hs : ContDiff ℝ ∞ V) :
    ∃ Φ : ℝ → E → E, ContDiff ℝ ∞ (fun p : ℝ × E => Φ p.1 p.2) ∧ (∀ x, Φ 0 x = x) ∧
      (∀ s t x, Φ (s + t) x = Φ s (Φ t x)) ∧
      ∀ x t, HasDerivAt (fun u => Φ u x) (V (Φ t x)) t := by
  choose γ hγ0 hγ using exists_integralCurve hV hL
  exact ⟨fun t x => γ x t, contDiff_flow hV hL hs hγ0 hγ, hγ0, flow_add hV hγ0 hγ, hγ⟩

end Canon
