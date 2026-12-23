/-
Bounds on all derivatives of changes of chart between metrics with bounded coefficients.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Lemmas.Riemannian.Geometrisation.BoundedFamilies

/-!
# Changes of chart of bounded geometry

If metrics in coordinates `g i` and `g' i` have bounded derivatives and are uniformly elliptic on
compact sets, then maps pulling `g' i` back to `g i` with values in compact sets have all
derivatives bounded on compact sets: the first by ellipticity, the higher ones from the
transformation law of the Christoffel symbols.

## Main results

* `SmoothLimit.isBoundedUpTo_christoffelCLM`: the Christoffel symbols are bounded.
* `SmoothLimit.isBoundedUpTo_of_pullsBack`: the changes of chart are bounded.
-/

open Filter Set
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

namespace SmoothLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The metrics are uniformly elliptic on each compact subset of `O`. -/
def IsEllipticOn (g : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ) (O : Set E) : Prop :=
  ∀ K : Set E, K ⊆ O → IsCompact K →
    ∃ c > 0, ∀ᶠ i in atTop, ∀ y ∈ K, ∀ v, c * ‖v‖ ^ 2 ≤ g i y v v

/-- Ellipticity passes to smaller sets. -/
theorem IsEllipticOn.mono {g : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {O O' : Set E} (h : IsEllipticOn g O)
    (hO : O' ⊆ O) : IsEllipticOn g O' :=
  fun K hK => h K (hK.trans hO)

variable [FiniteDimensional ℝ E]

/-- The Christoffel symbols as a function of the value and the differential of the metric. -/
noncomputable def christoffelOfJet
    (p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ)) : E →L[ℝ] E →L[ℝ] E :=
  Riemannian.christoffelCLM (fun z => p.1 + p.2 z) 0

/-- The Christoffel symbols at a point depend on the metric through its first jet. -/
theorem christoffelOfJet_eq (m : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) :
    christoffelOfJet (m y, fderiv ℝ m y) = Riemannian.christoffelCLM m y := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  simp only [christoffelOfJet, Riemannian.christoffelCLM_apply, Riemannian.christoffel, map_zero,
    add_zero]
  congr 1
  ext w
  simp [Riemannian.christoffelLower_eq]

/-- They are smooth in the jet where the value is invertible. -/
theorem contDiffOn_christoffelOfJet :
    ContDiffOn ℝ ∞ (christoffelOfJet (E := E))
      ({a | a.IsInvertible} ×ˢ univ) := by
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
  have hl : ContDiff ℝ ∞ fun p : (E →L[ℝ] E →L[ℝ] ℝ) × (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) =>
      Riemannian.christoffelLower (fun z => p.1 + p.2 z) 0 u v := by
    refine contDiff_clm_apply_iff.2 fun w => ?_
    simp only [Riemannian.christoffelLower_eq, fderiv_const_add, ContinuousLinearMap.fderiv]
    fun_prop
  simp only [christoffelOfJet, Riemannian.christoffelCLM_apply, Riemannian.christoffel, map_zero,
    add_zero]
  exact ContDiffOn.clm_apply
    (fun p hp => (hp.1.contDiffAt_map_inverse.comp p contDiffAt_fst).contDiffWithinAt)
    hl.contDiffOn

variable {g g' : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ} {O O' : Set E}

/-- **The Christoffel symbols of elliptic metrics with bounded derivatives are bounded.** -/
theorem isBoundedUpTo_christoffelCLM (hO : IsOpen O)
    (hg : ∀ᶠ i in atTop, Riemannian.IsMetricOn (g i) O) (hb : ∀ n, IsBoundedUpTo n g O)
    (hell : IsEllipticOn g O) (n : ℕ) :
    (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (Riemannian.christoffelCLM (g i)) O) ∧
      IsBoundedUpTo n (fun i => Riemannian.christoffelCLM (g i)) O := by
  refine ⟨hg.mono fun i hi => hi.contDiffOn_christoffelCLM, ?_⟩
  have : ProperSpace (E →L[ℝ] E →L[ℝ] ℝ) := FiniteDimensional.proper_real _
  have : ProperSpace (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) := FiniteDimensional.proper_real _
  have hs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (g i) O := hg.mono fun i hi => hi.contDiffOn
  have hds : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fderiv ℝ (g i)) O :=
    hs.mono fun i hi => hi.fderiv_of_isOpen hO (by simp)
  have hd : IsBoundedUpTo n (fun i => fderiv ℝ (g i)) O := (isBoundedUpTo_succ_iff.1 (hb (n + 1))).2
  have hW : IsOpen ({a : E →L[ℝ] E →L[ℝ] ℝ | a.IsInvertible} ×ˢ
      (univ : Set (E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ))) := by
    refine IsOpen.prod ?_ isOpen_univ
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    exact ContinuousLinearEquiv.isOpen
  refine ((((hb n).prodMk hd hO hs hds).comp_fixed hO hW contDiffOn_christoffelOfJet
    (by filter_upwards [hg, hds] with i hi hi'
        exact ⟨hi.contDiffOn.prodMk hi', fun y hy => ⟨hi.isInvertible hy, mem_univ _⟩⟩) ?_).congr hO
    (Eventually.of_forall fun i y _ => (christoffelOfJet_eq (g i) y).symm))
  intro K hK hK'
  obtain ⟨c, hc, hci⟩ := hell K hK hK'
  obtain ⟨C, hC⟩ := isBoundedUpTo_zero_iff.1 (hb 0) K hK hK'
  obtain ⟨C', hC'⟩ := isBoundedUpTo_zero_iff.1 (hd.of_le (Nat.zero_le n)) K hK hK'
  set S := {a : E →L[ℝ] E →L[ℝ] ℝ | ∀ v, c * ‖v‖ ^ 2 ≤ a v v} with hS
  have hSc : IsClosed S := by
    rw [hS, Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (by fun_prop)
  refine ⟨(Metric.closedBall 0 C ∩ S) ×ˢ Metric.closedBall 0 C',
    ((isCompact_closedBall _ _).inter_right hSc).prod (isCompact_closedBall _ _),
    prod_mono (fun a ha => Riemannian.isInvertible_of_pos a fun u hu =>
      lt_of_lt_of_le (by positivity) (ha.2 u)) (subset_univ _), ?_⟩
  filter_upwards [hci, hC, hC'] with i h1 h2 h3 y hy
  exact ⟨⟨mem_closedBall_zero_iff.2 (h2 y hy), fun v => h1 y hy v⟩,
    mem_closedBall_zero_iff.2 (h3 y hy)⟩

/-- The right-hand side of the transformation law of the Christoffel symbols. -/
noncomputable def transitionLaw
    (p : (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) : E →L[ℝ] E →L[ℝ] E :=
  (ContinuousLinearMap.compL ℝ E E E p.1).comp p.2.1 - p.2.2.bilinearComp p.1 p.1

/-- The right-hand side of the transformation law is smooth in its arguments. -/
theorem contDiff_transitionLaw : ContDiff ℝ ∞ (transitionLaw (E := E)) := by
  refine contDiff_clm_apply_iff.2 fun u => contDiff_clm_apply_iff.2 fun v => ?_
  simp only [transitionLaw, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.bilinearComp_apply]
  fun_prop

/-- **Changes of chart of bounded geometry have all derivatives bounded.** -/
theorem isBoundedUpTo_of_pullsBack (hO : IsOpen O) (hO' : IsOpen O')
    (hg : ∀ᶠ i in atTop, Riemannian.IsMetricOn (g i) O)
    (hg' : ∀ᶠ i in atTop, Riemannian.IsMetricOn (g' i) O')
    (hb : ∀ n, IsBoundedUpTo n g O) (hb' : ∀ n, IsBoundedUpTo n g' O')
    (hell : IsEllipticOn g O) (hell' : IsEllipticOn g' O') {τ : ℕ → E → E}
    (hτ : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (τ i) O ∧ MapsTo (τ i) O O' ∧
      ∀ y ∈ O, Riemannian.PullsBackNear (g i) (g' i) (τ i) y)
    (hval : ∀ K : Set E, K ⊆ O → IsCompact K →
      ∃ L, IsCompact L ∧ L ⊆ O' ∧ ∀ᶠ i in atTop, MapsTo (τ i) K L) (n : ℕ) :
    IsBoundedUpTo n τ O := by
  have hτs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (τ i) O := hτ.mono fun i hi => hi.1
  have hAs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fderiv ℝ (τ i)) O :=
    hτs.mono fun i hi => hi.fderiv_of_isOpen hO (by simp)
  have h0 : IsBoundedUpTo 0 τ O := isBoundedUpTo_zero_iff.2 fun K hK hK' => by
    obtain ⟨L, hL, -, hKL⟩ := hval K hK hK'
    obtain ⟨C, hC⟩ := hL.isBounded.exists_norm_le
    exact ⟨C, hKL.mono fun i hi y hy => hC _ (hi hy)⟩
  suffices h : ∀ n, IsBoundedUpTo n (fun i => fderiv ℝ (τ i)) O from
    (isBoundedUpTo_succ_iff.2 ⟨h0, h n⟩).of_le n.le_succ
  intro n
  induction n with
  | zero =>
    refine isBoundedUpTo_zero_iff.2 fun K hK hK' => ?_
    obtain ⟨L, hL, hLO', hKL⟩ := hval K hK hK'
    obtain ⟨C, hC⟩ := isBoundedUpTo_zero_iff.1 (hb 0) K hK hK'
    obtain ⟨c, hc, hci⟩ := hell' L hLO' hL
    refine ⟨Real.sqrt (max C 0 / c), ?_⟩
    filter_upwards [hτ, hKL, hC, hci] with i h1 h2 h3 h4 y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun u => ?_
    have e1 := (h1.2.2 y (hK hy)).self_of_nhds u u
    have e2 := h4 _ (h2 hy) (fderiv ℝ (τ i) y u)
    have e3 : g i y u u ≤ max C 0 * ‖u‖ ^ 2 :=
      calc g i y u u ≤ ‖g i y u u‖ := le_abs_self _
        _ ≤ ‖g i y u‖ * ‖u‖ := (g i y u).le_opNorm u
        _ ≤ ‖g i y‖ * ‖u‖ * ‖u‖ := mul_le_mul_of_nonneg_right ((g i y).le_opNorm u) (norm_nonneg _)
        _ ≤ max C 0 * ‖u‖ ^ 2 := by
            rw [mul_assoc, ← pow_two]
            exact mul_le_mul_of_nonneg_right ((h3 y hy).trans (le_max_left _ _)) (by positivity)
    calc ‖fderiv ℝ (τ i) y u‖ = Real.sqrt (‖fderiv ℝ (τ i) y u‖ ^ 2) :=
          (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (max C 0 / c * ‖u‖ ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]
          linarith
      _ = Real.sqrt (max C 0 / c) * ‖u‖ := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]
  | succ n ih =>
    obtain ⟨hΓs, hΓ⟩ := isBoundedUpTo_christoffelCLM hO hg hb hell n
    obtain ⟨hΓ's, hΓ'⟩ := isBoundedUpTo_christoffelCLM hO' hg' hb' hell' n
    have hτn : IsBoundedUpTo n τ O := (isBoundedUpTo_succ_iff.2 ⟨h0, ih⟩).of_le n.le_succ
    have hcs : ∀ᶠ i in atTop,
        ContDiffOn ℝ ∞ (Riemannian.christoffelCLM (g' i) ∘ τ i) O := by
      filter_upwards [hτ, hΓ's] with i h1 h2
      exact h2.comp h1.1 h1.2.1
    have hcb := hΓ'.comp hτn hO hO' (hτ.mono fun i hi => ⟨hi.1, hi.2.1⟩) hΓ's hval
    have hps : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun y => (fderiv ℝ (τ i) y,
        Riemannian.christoffelCLM (g i) y,
        (Riemannian.christoffelCLM (g' i) ∘ τ i) y)) O := by
      filter_upwards [hAs, hΓs, hcs] with i h1 h2 h3
      exact h1.prodMk (h2.prodMk h3)
    have hpb := ih.prodMk (hΓ.prodMk hcb hO hΓs hcs) hO hAs
      (by filter_upwards [hΓs, hcs] with i h2 h3; exact h2.prodMk h3)
    have : ProperSpace ((E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) :=
      FiniteDimensional.proper_real _
    refine isBoundedUpTo_succ_iff.2 ⟨ih.of_le (Nat.zero_le n),
      (hpb.comp_contDiff hO contDiff_transitionLaw hps).congr hO ?_⟩
    filter_upwards [hg, hg', hτ] with i h1 h2 h3 y hy
    refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
    simp only [Function.comp_apply, transitionLaw, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.bilinearComp_apply, Riemannian.christoffelCLM_apply]
    rw [Riemannian.fderiv_christoffel h1 h2 hy (h3.2.1 hy)
      ((h3.1.contDiffAt (hO.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)) (h3.2.2 y hy) u v,
      add_sub_cancel_right]

end SmoothLimit
