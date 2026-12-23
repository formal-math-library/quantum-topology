/-
The scalar curvature of flows from nearly standard caps up to a given time.
-/
import Canon.Lemmas.Riemannian.Coordinate.Evolution
import Canon.Lemmas.Riemannian.Geometrisation.TraceFree
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.DerivativeControl
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.PinchedLimit

/-!
# Continuing the bound on flows from nearly standard caps

Pinched flows from nearly standard caps last for times `L k ≤ θ` and have `|∂R/∂t| ≤ C₀ R²` where
`R > Q₀`. If the standard solutions that arise as their limits have `R ≤ K`, the flows have `R`
bounded on exhausting balls up to `L k`: by steps of a fixed length a bound up to a time gives a
limit up to it, its bound holds shortly before that time for the flows, and the derivative bound
carries it a step beyond.

* `Riemannian.exists_scal_le_of_pinched_caps`: the bound.
-/

open Set Filter
open scoped ContDiff Topology
open SmoothConvergence (TendstoNear)

set_option maxSynthPendingDepth 5

namespace Riemannian

open Coord (Space Form)

/-- Uniform limits with all derivatives of metrics on exhausting balls bound the scalar curvature
on compact sets. -/
theorem eventually_scal_le_add_one {n : ℕ} {F : ℕ → Space n → Form n} {g : Space n → Form n}
    (hg : IsMetricOn g univ) (hF : ∀ r : ℝ, ∀ᶠ k in atTop, IsMetricOn (F k) (Metric.ball 0 r))
    (hlim : ∀ K, IsCompact K → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (F k))
      (iteratedFDeriv ℝ l g) atTop K) {B : ℝ} (hB : ∀ y, Coord.scal g y ≤ B) (r : ℝ) :
    ∀ᶠ k in atTop, ∀ y ∈ Metric.ball 0 r, Coord.scal (F k) y ≤ B + 1 := by
  have hgR : IsMetricOn g (Metric.ball 0 (r + 1)) :=
    ⟨Metric.isOpen_ball, hg.contDiffOn.mono (subset_univ _), hg.symm,
      fun z _ w hw => hg.pos z (mem_univ z) w hw⟩
  filter_upwards [eventually_forall_norm_sub_lt (isCompact_closedBall (0 : Space n) r)
    (fun y hy => Coord.tendstoNear_scal
      (tendstoNear_of_exhausting (contDiffOn_univ.1 hg.contDiffOn) hF hlim y) (hF _) hgR
      (Metric.closedBall_subset_ball (lt_add_one r) hy)) one_pos] with k hk y hy
  have := hk y (Metric.ball_subset_closedBall hy)
  rw [Real.norm_eq_abs, abs_lt] at this
  linarith [hB y]

/-- **The scalar curvature of flows from caps up to their lifetimes.** Let pinched flows from
nearly standard caps last for times `L k ≤ θ`, with `|∂R/∂t| ≤ C₀ R²` where `R > Q₀`, and let
`K` bound the scalar curvature of the standard solutions that are limits of subsequences of them.
Then one constant bounds their scalar curvature on every ball, eventually. -/
theorem exists_scal_le_of_pinched_caps {G : ℕ → ℝ → Space 3 → Form 3} {Q L : ℕ → ℝ}
    {θ C₀ Q₀ K : ℝ} (hC₀ : 0 < C₀) (hθ : ∀ k, L k ≤ θ)
    (hflow : ∀ r : ℝ, ∀ᶠ k in atTop, Coord.IsFlowOn (G k) (Icc 0 (L k)) (Metric.ball 0 r))
    (hinit : ∀ S, IsCompact S → ∀ l, TendstoUniformlyOn (fun k => iteratedFDeriv ℝ l (G k 0))
      (iteratedFDeriv ℝ l (StandardCap.capCoord (E := Space 3))) atTop S)
    (hQ : Tendsto Q atTop atTop)
    (hpinch : ∀ r : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (L k), ∀ y ∈ Metric.ball 0 r,
      ∃ (g : Space 3 → Form 3) (V : Set (Space 3)) (s : ℝ), IsMetricOn g V ∧ y ∈ V ∧ 0 ≤ s ∧
        HamiltonIvey.IsPinchedIn g y s ∧ G k t = fun z => Q k • g z)
    (hderiv : ∀ r : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Ioo 0 (L k), ∀ y ∈ Metric.ball 0 r,
      Q₀ < Coord.scal (G k t) y → |Coord.lap (G k t) (Coord.scal (G k t)) y +
        2 * Coord.tensorInner (G k t) (Coord.ric (G k t)) (Coord.ric (G k t)) y| ≤
          C₀ * Coord.scal (G k t) y ^ 2)
    (hlimit : ∀ (σ : ℕ → ℕ) (H : ℝ → Space 3 → Form 3) (T : ℝ), StrictMono σ →
      IsStandardSolution H T → T ≤ θ → (∀ k, T ≤ L (σ k)) →
      (∀ τ ∈ Ioo 0 T, ∀ S, IsCompact S → ∀ l,
        TendstoUniformlyOn (fun k (p : ℝ × Space 3) => iteratedFDeriv ℝ l (G (σ k) p.1) p.2)
          (fun p => iteratedFDeriv ℝ l (H p.1) p.2) atTop (Icc 0 τ ×ˢ S)) →
      ∀ t ∈ Ico 0 T, ∀ y, Coord.scal (H t) y ≤ K) :
    ∃ B, ∀ r : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (L k), ∀ y ∈ Metric.ball 0 r,
      Coord.scal (G k t) y ≤ B := by
  obtain ⟨Cd, hCd⟩ := StandardCap.exists_derivSq_capCoord_le (n := 3) 0
  have hcap := StandardCap.isMetricOn_capCoord (E := Space 3)
  set Kc : ℝ := (3 : ℝ) ^ 2 * √Cd with hKc
  have hKc' : ∀ y, Coord.scal (StandardCap.capCoord (E := Space 3)) y ≤ Kc := fun y => by
    refine (le_abs_self _).trans ((Coord.abs_scal_le hcap (mem_univ y)).trans (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hCd y)) (by positivity))))
    rw [Coord.curvatureNormSq_eq_derivSq_zero hcap (mem_univ y)]
    norm_num
  set q : ℝ := max (max Q₀ (K + 1)) (max (Kc + 1) 1) with hq
  have hq0 : 0 < q := one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  set η : ℝ := 1 / (2 * C₀ * q) with hη
  have hη0 : 0 < η := by positivity
  have hmet : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ t r, ∀ᶠ k in atTop,
      IsMetricOn (G (σ k) t) (Metric.ball 0 r) := fun σ hσ t r =>
    hσ.tendsto_atTop.eventually ((hflow r).mono fun k hk => hk.isMetricOn t)
  -- one step: a bound `q` at a time gives `2 q` for the time `η`
  have hstep : ∀ r : ℝ, ∀ᶠ k in atTop, ∀ a ∈ Icc 0 (L k), ∀ y ∈ Metric.ball 0 r,
      Coord.scal (G k a) y ≤ q → ∀ t ∈ Icc a (L k), t ≤ a + η →
        Coord.scal (G k t) y ≤ 2 * q := by
    intro r
    filter_upwards [hflow r, hderiv r] with k hk hd a ha y hy hle t ht htη
    rcases ht.1.eq_or_lt with rfl | hat
    · linarith
    have hL : (Icc 0 (L k)).Nontrivial := nontrivial_of_mem_mem_ne
      (left_mem_Icc.2 (ha.1.trans ha.2)) (right_mem_Icc.2 (ha.1.trans ha.2))
      ((ha.1.trans_lt hat).trans_le ht.2).ne
    have hsub : Icc a t ⊆ Icc 0 (L k) := Icc_subset_Icc ha.1 ht.2
    have hd' : ∀ u ∈ Icc 0 (L k), HasDerivWithinAt (fun u => Coord.scal (G k u) y) _
        (Icc 0 (L k)) u := fun u hu =>
      hk.hasDerivWithinAt_scal ordConnected_Icc hL hu hy
    have hsmall : C₀ * q * |t - a| ≤ 1 / 2 := by
      rw [abs_of_nonneg (sub_nonneg.2 ht.1)]
      refine (mul_le_mul_of_nonneg_left (show t - a ≤ η by linarith) (by positivity)).trans
        (le_of_eq ?_)
      rw [hη]
      field_simp
    refine (Surgery.le_div_of_abs_deriv_le_sq (f := fun u => Coord.scal (G k u) y)
      (f' := fun u => Coord.lap (G k u) (Coord.scal (G k u)) y +
        2 * Coord.tensorInner (G k u) (Coord.ric (G k u)) (Coord.ric (G k u)) y)
      ordConnected_Icc hC₀.le hq0 (fun u hu => ((hd' u (hsub hu)).continuousWithinAt).mono hsub)
      (fun u hu huq => ?_) (left_mem_Icc.2 ht.1) (right_mem_Icc.2 ht.1) hle
      (hsmall.trans_lt (by norm_num))).trans ?_
    · rw [interior_Icc] at hu
      have hu' : u ∈ Ioo 0 (L k) := ⟨ha.1.trans_lt hu.1, hu.2.trans_le ht.2⟩
      exact ⟨(hd' u (Ioo_subset_Icc_self hu')).hasDerivAt (Icc_mem_nhds hu'.1 hu'.2),
        hd u hu' y hy (((le_max_left _ _).trans (le_max_left _ _)).trans_lt huq)⟩
    · rw [div_le_iff₀ (by linarith)]
      nlinarith
  suffices key : ∀ j : ℕ, ∀ r : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 (L k), t ≤ η + j * (η / 2) →
      ∀ y ∈ Metric.ball 0 r, Coord.scal (G k t) y ≤ 2 * q by
    obtain ⟨N, hN⟩ := exists_nat_ge (θ / (η / 2))
    refine ⟨2 * q, fun r => (key N r).mono fun k hk t ht => hk t ht ?_⟩
    have h1 := (div_le_iff₀ (half_pos hη0)).1 hN
    linarith [ht.2.trans (hθ k)]
  intro j
  induction j with
  | zero =>
    intro r
    filter_upwards [hstep r, eventually_scal_le_add_one hcap
      (fun a => (hflow a).mono fun k hk => hk.isMetricOn 0) hinit hKc' r]
      with k hk hk0 t ht htη y hy
    exact hk 0 (left_mem_Icc.2 (ht.1.trans ht.2)) y hy
      ((hk0 y hy).trans ((le_max_left _ _).trans (le_max_right _ _))) t ht (by simpa using htη)
  | succ j ih =>
    intro r
    set T : ℝ := η + j * (η / 2) with hT
    have hT0 : η ≤ T := le_add_of_nonneg_right (by positivity)
    have hηT : 0 < T := hη0.trans_le hT0
    by_contra hnot
    have hfreq : ∃ᶠ k in atTop, T < L k ∧ ¬∀ t ∈ Icc 0 (L k), t ≤ η + (j + 1 : ℕ) * (η / 2) →
        ∀ y ∈ Metric.ball 0 r, Coord.scal (G k t) y ≤ 2 * q := by
      refine ((not_eventually.1 hnot).and_eventually (ih r)).mono fun k hk => ⟨?_, hk.1⟩
      by_contra h
      exact hk.1 fun t ht _ => hk.2 t ht (ht.2.trans (not_lt.1 h))
    obtain ⟨σ, hσ, hσ'⟩ := extraction_of_frequently_atTop hfreq
    have hmono : ∀ τ ∈ Ioo 0 T, ∀ a : ℝ, ∀ᶠ k in atTop,
        Coord.IsFlowOn (G (σ k)) (Icc 0 τ) (Metric.ball 0 a) := fun τ hτ a =>
      (hσ.tendsto_atTop.eventually (hflow a)).mono fun k hk =>
        hk.mono (Icc_subset_Icc_right (hτ.2.trans (hσ' k).1).le)
    have hp : ∀ τ ∈ Ioo 0 T, ∃ C, ∀ a : ℝ, ∀ᶠ k in atTop, ∀ t ∈ Icc 0 τ, ∀ y ∈ Metric.ball 0 a,
        ∃ (g : Space 3 → Form 3) (V : Set (Space 3)) (s : ℝ), IsMetricOn g V ∧ y ∈ V ∧ 0 ≤ s ∧
          HamiltonIvey.IsPinchedIn g y s ∧ Coord.scal g y ≤ C * Q (σ k) ∧
            G (σ k) t = fun z => Q (σ k) • g z := by
      refine fun τ hτ => ⟨2 * q, fun a => ?_⟩
      filter_upwards [hσ.tendsto_atTop.eventually (hpinch a), hσ.tendsto_atTop.eventually (ih a),
        (hQ.comp hσ.tendsto_atTop).eventually_gt_atTop 0] with k hk hki hk0 t ht y hy
      have htL : t ∈ Icc 0 (L (σ k)) := ⟨ht.1, ht.2.trans (hτ.2.trans (hσ' k).1).le⟩
      obtain ⟨g, V, s, hg, hyV, hs, hp, he⟩ := hk t htL y hy
      refine ⟨g, V, s, hg, hyV, hs, hp, ?_, he⟩
      have hR := hki t htL (ht.2.trans hτ.2.le) y hy
      have hk0' : 0 < Q (σ k) := hk0
      rw [he, hg.scal_const_smul hyV hk0', inv_mul_le_iff₀ hk0'] at hR
      linarith
    obtain ⟨φ, H, hφ, hH, hlim⟩ := exists_isStandardSolution_of_pinched (G := fun k => G (σ k))
      (Q := fun k => Q (σ k)) hηT hmono
      (fun S hS l => fun u hu => hσ.tendsto_atTop.eventually (hinit S hS l u hu))
      (hQ.comp hσ.tendsto_atTop) hp
    set τ : ℝ := T - η / 2 with hτdef
    have hτ : τ ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    have hTθ : T ≤ θ := (hσ' 0).1.le.trans (hθ _)
    have hK : ∀ y, Coord.scal (H τ) y ≤ K :=
      hlimit (σ ∘ φ) H T (hσ.comp hφ) hH hTθ (fun k => (hσ' _).1.le) hlim τ (Ioo_subset_Ico_self hτ)
    have hev := eventually_scal_le_add_one (hH.isFlowOn.isMetricOn τ)
      (hmet _ (hσ.comp hφ) τ) (fun S hS l => by
        refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
        filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hlim τ hτ S hS l) ε hε] with k hk y hy
        exact hk (τ, y) ⟨⟨hτ.1.le, le_rfl⟩, hy⟩) hK r
    obtain ⟨k, ⟨hkK, hks⟩, hki⟩ := ((hev.and ((hσ.comp hφ).tendsto_atTop.eventually (hstep r))).and
      ((hσ.comp hφ).tendsto_atTop.eventually (ih r))).exists
    refine (hσ' (φ k)).2 fun t ht htj y hy => ?_
    rcases le_or_gt t T with h | h
    · exact hki t ht h y hy
    refine hks τ ⟨hτ.1.le, (hτ.2.trans (hσ' (φ k)).1).le⟩ y hy
      ((hkK y hy).trans ((le_max_right _ _).trans (le_max_left _ _))) t
      ⟨hτ.2.le.trans h.le, ht.2⟩ ?_
    push_cast at htj
    linarith

end Riemannian
