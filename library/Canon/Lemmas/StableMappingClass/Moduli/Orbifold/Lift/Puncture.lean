/-
Lifts off coordinate hyperplanes.
-/
import Canon.Lemmas.ComplementaryLemmas.CuspEnds.Punctured
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Lift.Limit
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Lifts off coordinate hyperplanes

The complement of the coordinate hyperplanes in a ball is covered by a convex set, by the
exponential map.  If a map of the ball lifts to an orbifold chart along this covering and the lift
is periodic, then the map lifts on the whole ball.

## Main definitions

* `StableMappingClass.Moduli.expFst`: the exponential map in the first coordinates.

## Main results

* `StableMappingClass.Moduli.OrbifoldChart.exists_isLiftOn_expFst`
* `StableMappingClass.Moduli.OrbifoldChart.IsLiftOn.exists_of_periodic`
-/

open Set Filter Topology Metric

noncomputable section

namespace StableMappingClass.Moduli

variable {κ : Type} {F : Type}

/-- The exponential map in the first coordinates. -/
def expFst (p : (κ → ℂ) × F) : (κ → ℂ) × F :=
  (fun k => Complex.exp (p.1 k), p.2)

section Convex

variable {d : ℕ} {X : Type*} [TopologicalSpace X] {c : OrbifoldChart d X} {E F κ : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {u : κ → E →L[ℂ] ℂ} {v : E →L[ℂ] F} {a ρ : ℝ}

omit [FiniteDimensional ℂ E] in
variable (u v a ρ) in
/-- Intersections of half spaces and tubes are convex. -/
theorem convex_setOf_re_lt : Convex ℝ {p | (∀ k, (u k p).re < a) ∧ ‖v p‖ < ρ} := by
  have : {p | (∀ k, (u k p).re < a) ∧ ‖v p‖ < ρ} =
      (⋂ k, {p | (u k p).re < a}) ∩ (v.restrictScalars ℝ) ⁻¹' ball 0 ρ := by
    ext p
    simp
  rw [this]
  exact (convex_iInter fun k => convex_halfSpace_lt ⟨fun _ _ => by simp, fun _ _ => by simp⟩
    _).inter ((convex_ball _ _).linear_preimage (v.restrictScalars ℝ).toLinearMap)

omit [FiniteDimensional ℂ E] in
variable (u v a ρ) in
theorem isPreconnected_setOf_re_lt : IsPreconnected {p | (∀ k, (u k p).re < a) ∧ ‖v p‖ < ρ} :=
  (convex_setOf_re_lt u v a ρ).isPreconnected

theorem OrbifoldChart.exists_isLiftOn_setOf_re_lt {f : E → X}
    (ho : IsOpen {p | (∀ k, (u k p).re < a) ∧ ‖v p‖ < ρ})
    (hloc : ∀ p ∈ {p | (∀ k, (u k p).re < a) ∧ ‖v p‖ < ρ}, ∃ V ∈ 𝓝 p, ∃ φ, c.IsLiftOn f V φ) :
    ∃ φ, c.IsLiftOn f {p | (∀ k, (u k p).re < a) ∧ ‖v p‖ < ρ} φ := by
  rcases {p | (∀ k, (u k p).re < a) ∧ ‖v p‖ < ρ}.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h]
    exact ⟨0, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim⟩
  · obtain ⟨V, hV, φ, hφ⟩ := hloc p hp
    obtain ⟨ψ, hψ, -⟩ := exists_isLiftOn_of_convex ho (convex_setOf_re_lt u v a ρ) hloc hp hV hφ
    exact ⟨ψ, hψ⟩

end Convex

variable [Fintype κ] [NormedAddCommGroup F]

theorem mem_ball_expFst {ρ : ℝ} (hρ : 0 < ρ) {p : (κ → ℂ) × F} :
    expFst p ∈ ball 0 ρ ↔ (∀ k, (p.1 k).re < Real.log ρ) ∧ ‖p.2‖ < ρ := by
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hρ]
  simp [expFst, Complex.norm_exp, Real.lt_log_iff_exp_lt hρ]

variable [NormedSpace ℂ F]

theorem differentiable_expFst : Differentiable ℂ (expFst : (κ → ℂ) × F → (κ → ℂ) × F) := by
  unfold expFst
  fun_prop

theorem preimage_ball_expFst {ρ : ℝ} (hρ : 0 < ρ) : expFst ⁻¹' ball (0 : (κ → ℂ) × F) ρ =
    {p | (∀ k, ((ContinuousLinearMap.proj k ∘L ContinuousLinearMap.fst ℂ _ _ :
      (κ → ℂ) × F →L[ℂ] ℂ) p).re < Real.log ρ) ∧ ‖ContinuousLinearMap.snd ℂ _ _ p‖ < ρ} := by
  ext p
  simp [mem_ball_expFst hρ]

theorem isPreconnected_preimage_ball_expFst {ρ : ℝ} (hρ : 0 < ρ) :
    IsPreconnected (expFst ⁻¹' ball (0 : (κ → ℂ) × F) ρ) := by
  rw [preimage_ball_expFst hρ]
  exact isPreconnected_setOf_re_lt (E := (κ → ℂ) × F)
    (fun k => ContinuousLinearMap.proj k ∘L ContinuousLinearMap.fst ℂ _ _)
    (ContinuousLinearMap.snd ℂ _ _) _ _

/-- Balls stay connected when the hyperplanes are removed. -/
theorem isPreconnected_ball_diff (x : (κ → ℂ) × F) {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected (ball x ε \ ⋃ k, {y | y.1 k = 0}) := by
  have : ball x ε \ ⋃ k, {y | y.1 k = 0} =
      (univ.pi fun k => ball (x.1 k) ε \ {0}) ×ˢ ball x.2 ε := by
    rw [← Prod.mk.eta (p := x), ← ball_prod_same, ball_pi _ hε]
    ext y
    simp [forall_and, and_right_comm]
  rw [this]
  refine (isPreconnected_univ_pi fun k => ?_).prod (convex_ball _ _).isPreconnected
  exact (ComplementaryLemmas.CuspEnds.isPathConnected_diff_singleton
    (Complex.finrank_real_complex ▸ one_lt_two) (convex_ball _ _) ⟨x.1 k, by
      rw [isOpen_ball.interior_eq]
      exact mem_ball_self hε⟩ _).isConnected.isPreconnected

variable {d : ℕ} {X : Type*} [TopologicalSpace X] {c : OrbifoldChart d X} [FiniteDimensional ℂ F]

/-- Local lifts along the exponential map fit together. -/
theorem OrbifoldChart.exists_isLiftOn_expFst {f : (κ → ℂ) × F → X} {ρ : ℝ} (hρ : 0 < ρ)
    (hloc : ∀ p ∈ expFst ⁻¹' ball (0 : (κ → ℂ) × F) ρ, ∃ V ∈ 𝓝 p, ∃ φ, c.IsLiftOn f V φ) :
    ∃ φ, c.IsLiftOn f (expFst ⁻¹' ball (0 : (κ → ℂ) × F) ρ) φ := by
  have ho : IsOpen (expFst ⁻¹' ball (0 : (κ → ℂ) × F) ρ) :=
    isOpen_ball.preimage differentiable_expFst.continuous
  rw [preimage_ball_expFst hρ] at hloc ho ⊢
  exact exists_isLiftOn_setOf_re_lt ho hloc

/-- **A periodic lift descends**: a map of a ball into the target of a chart lifts if it has a
periodic lift along the exponential map in the first coordinates. -/
theorem OrbifoldChart.IsLiftOn.exists_of_periodic [DecidableEq κ] {f : (κ → ℂ) × F → X} {ρ : ℝ}
    (hf : ContinuousOn f (ball 0 ρ)) (hft : MapsTo f (ball 0 ρ) c.target)
    {Φ : (κ → ℂ) × F → Fin d → ℂ} (h : c.IsLiftOn (f ∘ expFst) (expFst ⁻¹' ball 0 ρ) Φ)
    (hper : ∀ k p, expFst p ∈ ball (0 : (κ → ℂ) × F) ρ →
      Φ (p.1 + Pi.single k (2 * Real.pi * Complex.I), p.2) = Φ p) :
    ∃ φ, c.IsLiftOn f (ball 0 ρ) φ := by
  set H : Set ((κ → ℂ) × F) := expFst ⁻¹' ball 0 ρ with hH
  set Z : Set ((κ → ℂ) × F) := ⋃ k, {y | y.1 k = 0} with hZ
  have hHo : IsOpen H := isOpen_ball.preimage differentiable_expFst.continuous
  -- the lift off the hyperplanes
  set φ₀ : (κ → ℂ) × F → Fin d → ℂ := fun x => Φ (fun k => Complex.log (x.1 k), x.2)
  have hφ₀ : ∀ p ∈ H, φ₀ (expFst p) = Φ p := fun p hp => by
    set Ψ : (κ → ℂ) → Fin d → ℂ := fun s => H.indicator Φ (s, p.2)
    have hΨ : ∀ k, Function.Periodic Ψ (Pi.single k (2 * Real.pi * Complex.I)) := fun k s => by
      have hexp : expFst (s + Pi.single k (2 * Real.pi * Complex.I), p.2) = expFst (s, p.2) := by
        refine Prod.ext (funext fun j => ?_) rfl
        rcases eq_or_ne j k with rfl | hj
        · simp [expFst, Complex.exp_add]
        · simp [expFst, hj]
      by_cases hs : (s, p.2) ∈ H
      · have hs' : (s + Pi.single k (2 * Real.pi * Complex.I), p.2) ∈ H := by
          rwa [hH, mem_preimage, hexp]
        simp only [Ψ, indicator_of_mem hs, indicator_of_mem hs']
        exact hper k (s, p.2) hs
      · have hs' : (s + Pi.single k (2 * Real.pi * Complex.I), p.2) ∉ H := by
          rwa [hH, mem_preimage, hexp]
        simp only [Ψ, indicator_of_notMem hs, indicator_of_notMem hs']
    choose n hn using fun k => Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero (p.1 k)))
    have hsum : Function.Periodic Ψ (∑ k, n k • Pi.single k (2 * Real.pi * Complex.I)) :=
      Finset.sum_induction _ (Function.Periodic Ψ) (fun _ _ h h' => h.add_period h')
        (fun s => by rw [add_zero]) fun k _ => (hΨ k).zsmul (n k)
    have hlog : p.1 + ∑ k, n k • Pi.single k (2 * Real.pi * Complex.I) =
        fun k => Complex.log (Complex.exp (p.1 k)) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, hn j]
    have hmem : (fun k => Complex.log (Complex.exp (p.1 k)), p.2) ∈ H := by
      have : expFst (fun k => Complex.log (Complex.exp (p.1 k)), p.2) = expFst p :=
        Prod.ext (funext fun k => Complex.exp_log (Complex.exp_ne_zero _)) rfl
      rwa [hH, mem_preimage, this]
    have := hsum p.1
    simp only [hlog, Ψ, indicator_of_mem hmem, indicator_of_mem hp] at this
    exact this
  have hlift : c.IsLiftOn f (ball 0 ρ \ Z) φ₀ := by
    have hlog : ∀ x ∈ ball (0 : (κ → ℂ) × F) ρ \ Z,
        expFst (fun k => Complex.log (x.1 k), x.2) = x := fun x hx =>
      Prod.ext (funext fun k => Complex.exp_log fun h => hx.2 (mem_iUnion.2 ⟨k, h⟩)) rfl
    have hmem : ∀ x ∈ ball (0 : (κ → ℂ) × F) ρ \ Z,
        (fun k => Complex.log (x.1 k), x.2) ∈ H := fun x hx => by
      rw [hH, mem_preimage, hlog x hx]
      exact hx.1
    refine ⟨fun x hx => ?_, fun x hx => h.mapsTo (hmem x hx), fun x hx => ?_⟩
    · have hx0 : ∀ k, x.1 k ≠ 0 := fun k hk => hx.2 (mem_iUnion.2 ⟨k, hk⟩)
      set m : (κ → ℂ) × F → (κ → ℂ) × F :=
        fun y => (fun k => Complex.log (x.1 k) + Complex.log (y.1 k / x.1 k), y.2)
      have hm : DifferentiableAt ℂ m x := by
        refine DifferentiableAt.prodMk (differentiableAt_pi.2 fun k => ?_) differentiableAt_snd
        refine (DifferentiableAt.clog ?_ (by simp [hx0 k])).const_add _
        fun_prop
      have hmx : m x = (fun k => Complex.log (x.1 k), x.2) :=
        Prod.ext (funext fun k => by simp [m, hx0 k]) rfl
      have hΦ : DifferentiableAt ℂ Φ (m x) :=
        h.differentiableOn.differentiableAt (hHo.mem_nhds (hmx ▸ hmem x hx))
      refine ((hΦ.comp x hm).congr_of_eventuallyEq ?_).differentiableWithinAt
      have hev : ∀ᶠ y in 𝓝 x, ∀ k, y.1 k ≠ 0 := eventually_all.2 fun k =>
        ((continuous_apply k).comp continuous_fst).continuousAt.eventually_ne (hx0 k)
      filter_upwards [hev, isOpen_ball.mem_nhds hx.1] with y hy hyb
      have hmy : expFst (m y) = y := Prod.ext (funext fun k => by
        simp [expFst, m, Complex.exp_add, Complex.exp_log (hx0 k),
          Complex.exp_log (div_ne_zero (hy k) (hx0 k)), mul_div_cancel₀ _ (hx0 k)]) rfl
      exact (congrArg φ₀ hmy).symm.trans (hφ₀ _ (by rwa [hH, mem_preimage, hmy]))
    · exact (h.eqOn (hmem x hx)).trans (congrArg f (hlog x hx))
  -- its limits
  have hcl : ball (0 : (κ → ℂ) × F) ρ ⊆ closure (ball 0 ρ \ Z) := by
    have hd : Dense ((univ.pi fun _ : κ => ({0} : Set ℂ)ᶜ) ×ˢ (univ : Set F)) :=
      (dense_pi univ fun k _ => dense_compl_singleton 0).prod dense_univ
    refine (hd.open_subset_closure_inter isOpen_ball).trans (closure_mono fun y hy => ⟨hy.1, ?_⟩)
    simpa [hZ] using hy.2
  have hlim : ∀ x ∈ ball (0 : (κ → ℂ) × F) ρ, ∃ v ∈ c.source, c.toFun v = f x ∧
      Tendsto φ₀ (𝓝[ball 0 ρ \ Z] x) (𝓝 v) := fun x hx => by
    obtain ⟨w, hw, hwx⟩ := hft hx
    have := mem_closure_iff_nhdsWithin_neBot.1 (hcl hx)
    rw [← hwx]
    refine c.exists_tendsto (fun s hs => ?_) (eventually_mem_nhdsWithin.mono hlift.mapsTo) hw ?_
    · obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhdsWithin_iff.1 hs
      obtain ⟨δ, hδ, hδρ⟩ := Metric.isOpen_iff.1 isOpen_ball x hx
      have hsub : ball x (min ε δ) \ Z ⊆ ball 0 ρ \ Z :=
        sdiff_subset_sdiff_left ((ball_subset_ball (min_le_right _ _)).trans hδρ)
      refine ⟨ball x (min ε δ) \ Z, ?_, fun y hy =>
        hεs ⟨ball_subset_ball (min_le_left _ _) hy.1, hsub hy⟩,
        (isPreconnected_ball_diff x (lt_min hε hδ)).image _
          (hlift.differentiableOn.continuousOn.mono hsub)⟩
      exact mem_of_superset (inter_mem_nhdsWithin _ (ball_mem_nhds x (lt_min hε hδ)))
        fun y hy => ⟨hy.2, hy.1.2⟩
    · rw [hwx]
      exact ((hf x hx).mono sdiff_subset).tendsto.congr'
        (eventually_mem_nhdsWithin.mono fun y hy => (hlift.eqOn hy).symm)
  choose! v hv hvf hvlim using hlim
  have hφ : ∀ x ∈ ball (0 : (κ → ℂ) × F) ρ, extendFrom (ball 0 ρ \ Z) φ₀ x = v x := fun x hx =>
    extendFrom_eq (hcl hx) (hvlim x hx)
  refine ⟨extendFrom (ball 0 ρ \ Z) φ₀, ?_, fun x hx => hφ x hx ▸ hv x hx,
    fun x hx => (congrArg c.toFun (hφ x hx)).trans (hvf x hx)⟩
  have hZl : Z = ⋃ k, {y | (ContinuousLinearMap.proj k ∘L ContinuousLinearMap.fst ℂ _ _ :
      (κ → ℂ) × F →L[ℂ] ℂ) y = 0} := rfl
  refine differentiableOn_of_continuousOn_diff_hyperplanes _ (fun _ => 0) (fun k hk => ?_)
    isOpen_ball (continuousOn_extendFrom hcl fun x hx => ⟨v x, hvlim x hx⟩)
    (hZl ▸ hlift.differentiableOn.congr fun x hx => extendFrom_eq (subset_closure hx)
      (hlift.differentiableOn.continuousOn x hx))
  simpa using DFunLike.congr_fun hk (Pi.single k 1, 0)

end StableMappingClass.Moduli
