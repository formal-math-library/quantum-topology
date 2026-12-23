/-
Square roots across a singular curve in the charts of a bifold.
-/
import Canon.Lemmas.FurtherProofs.ConicalBifolds.LocalIso
import Canon.Lemmas.FurtherProofs.ConicalBifolds.Stabiliser
import Canon.Lemmas.FurtherProofs.Orbifold.Official.OddFrames
import Canon.Lemmas.FurtherProofs.WebHomology.SquareEdge
import Canon.Lemmas.Topology.LogPieces

/-!
# Square roots across a singular curve

Near a point whose stabiliser has order two a chart of a bifold is the quotient by a half turn.  A
complex coordinate across the singular curve has a square root in the chart, and the half turn
changes the sign of this root.  The charts need not be smooth along the curve.

## Main results

* `Supplements.StrongMarking.eventually_quotient`: near each point a chart is the quotient by the
  stabiliser.
* `Supplements.StrongMarking.exists_isOddRoot`: the square roots.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric
open InstantonWeb hiding Space

noncomputable section

namespace Supplements.StrongMarking

open GaugeAnalysis.WebAtlas (isFree_iff isFree_pair sq_eq_iff split)
open FurtherProofs.Orbifold.Official (IsOddRoot)
open FurtherProofs.WebHomology (exists_perm)

/-- Coordinates in which the local group of an edge is a half turn. -/
theorem exists_split {J : Finset (Fin 3)} (hJ : J.card = 2) :
    ∃ T : Coord 3 ≃L[ℝ] ℝ × ℂ, (∀ v, IsFree J v ↔ (T v).2 ≠ 0) ∧ ∀ v v',
      (∃ s ∈ signGroup J, v' = signAct s v) ↔ (T v).1 = (T v').1 ∧ (T v).2 ^ 2 = (T v').2 ^ 2 := by
  obtain ⟨σ, rfl⟩ := exists_perm J hJ
  let P : Coord 3 ≃ₗᵢ[ℝ] Coord 3 := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ σ.symm
  have hP (v : Coord 3) (k) : P v k = v (σ k) := rfl
  refine ⟨P.toContinuousLinearEquiv.trans split, fun v => ?_, fun v v' => ?_⟩
  · refine Iff.trans ?_ (isFree_pair (x := P v))
    simp [isFree_iff, hP]
  · have h1 := sq_eq_iff (P v) (P v')
    simp only [GaugeAnalysis.WebAtlas.sq, split.symm.injective.eq_iff, Prod.mk_inj] at h1
    refine Iff.trans ⟨fun ⟨s, hs, h⟩ => ⟨s ∘ σ, ⟨fun k hk => hs.1 _ fun h => hk ?_, ?_⟩, ?_⟩,
      fun ⟨s, hs, h⟩ => ⟨s ∘ σ.symm, ⟨fun k hk => hs.1 _ fun h => hk ?_, ?_⟩, ?_⟩⟩ h1.symm
    · simpa using h
    · exact (Equiv.prod_comp σ s).trans hs.2
    · exact PiLp.ext fun k => by rw [hP, h]; rfl
    · simpa [Equiv.symm_apply_eq] using h
    · exact (Equiv.prod_comp σ.symm s).trans hs.2
    · refine PiLp.ext fun k => ?_
      obtain ⟨k, rfl⟩ := σ.surjective k
      rw [← hP, h]
      simp [signAct, hP]

open Complex in
/-- An even function across a line, which is zero on the line only, has a continuous square root,
which is even or odd. -/
private theorem exists_root_ball {ε : ℝ} (hε : 0 < ε) {F : ℝ × ℂ → ℂ}
    (hF : ContinuousOn F (ball 0 ε)) (h0 : ∀ p ∈ ball (0 : ℝ × ℂ) ε, F p = 0 ↔ p.2 = 0)
    (hF' : ∀ p ∈ ball (0 : ℝ × ℂ) ε, F (p.1, -p.2) = F p) :
    ∃ (R : ℝ × ℂ → ℂ) (c : ℂ), c ^ 2 = 1 ∧ (∀ p, R (p.1, -p.2) = c * R p) ∧
      ∀ p ∈ ball 0 ε, ContinuousAt R p ∧ R p ^ 2 = F p := by
  classical
  let q (p : ℝ × ℂ) : ℝ × ℂ := (p.1, exp p.2)
  let Ω : Set (ℝ × ℂ) := q ⁻¹' ball 0 ε
  have hq : Continuous q := by fun_prop
  have hΩ (p) : p ∈ Ω ↔ |p.1| < ε ∧ p.2.re < Real.log ε := by
    simp [Ω, q, Prod.norm_def, Complex.norm_exp, Real.lt_log_iff_exp_lt hε]
  have hΩo : IsOpen Ω := isOpen_ball.preimage hq
  have hΩc : Convex ℝ Ω := fun p hp p' hp' a b ha hb hab => by
    rw [hΩ] at hp hp' ⊢
    have h1 := convex_ball (0 : ℝ) ε (mem_ball_zero_iff.2 hp.1) (mem_ball_zero_iff.2 hp'.1) ha hb
      hab
    exact ⟨by simpa using h1, by simpa using convex_Iio (Real.log ε) hp.2 hp'.2 ha hb hab⟩
  have hΩ0 : (0, ((Real.log ε - 1 : ℝ) : ℂ)) ∈ Ω := (hΩ _).2 ⟨by simpa, by simp⟩
  obtain ⟨l, hl, hlF⟩ := exists_continuousOn_log_of_starConvex (hΩc hΩ0) hΩ0
    (hF.comp hq.continuousOn fun p hp => hp) fun p hp h => exp_ne_zero _ ((h0 _ hp).1 h)
  -- the logarithm after half a turn
  let σ (p : ℝ × ℂ) : ℝ × ℂ := (p.1, p.2 + π * I)
  have hσ (p) : σ p ∈ Ω ↔ p ∈ Ω := by simp [hΩ, σ]
  have hσq (p) : q (σ p) = ((q p).1, -(q p).2) := by simp [q, σ, exp_add]
  let S (p : ℝ × ℂ) : ℂ := if p ∈ Ω then exp (l p / 2) else 0
  obtain ⟨c, hc, hS⟩ : ∃ c : ℂ, c ^ 2 = 1 ∧ ∀ p, S (σ p) = c * S p := by
    have h1 {p} (hp : p ∈ Ω) : exp (l (σ p)) = exp (l p) := by
      rw [hlF _ hp, hlF _ ((hσ p).2 hp), Function.comp_apply, Function.comp_apply, hσq, hF' _ hp]
    refine ⟨exp ((l (σ (0, ((Real.log ε - 1 : ℝ) : ℂ))) - l (0, ((Real.log ε - 1 : ℝ) : ℂ))) / 2),
      ?_, fun p => ?_⟩
    · rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, exp_sub, h1 hΩ0,
        div_self (exp_ne_zero _)]
    · by_cases hp : p ∈ Ω
      · have h2 := log_sub_log_eq_of_isPreconnected hΩc.isPreconnected (ℓ₁ := fun p => l (σ p))
          (hl.comp (by fun_prop) fun p hp => (hσ p).2 hp) hl (fun p hp => h1 hp) hΩ0 hp
        simp only [S, if_pos hp, if_pos ((hσ p).2 hp), ← exp_add]
        congr 1
        linear_combination h2 / 2
      · simp only [S, if_neg hp, if_neg ((hσ p).not.2 hp), mul_zero]
  have hS' {t : ℝ} {ζ ζ' : ℂ} (h : exp ζ = exp ζ') : S (t, ζ) = S (t, ζ') := by
    obtain ⟨n, rfl⟩ := exp_eq_exp_iff_exists_int.1 h
    refine Function.Periodic.int_mul (f := fun ζ => S (t, ζ)) (fun ζ => ?_) n ζ'
    have h2 := hS (σ (t, ζ))
    rw [hS (t, ζ), ← mul_assoc, ← sq, hc, one_mul] at h2
    have h3 : (t, ζ + 2 * π * I) = σ (σ (t, ζ)) := Prod.ext rfl (by simp only [σ]; ring)
    exact (congrArg S h3).trans h2
  let R (p : ℝ × ℂ) : ℂ := if p.2 = 0 then 0 else S (p.1, log p.2)
  have hR (p) : R (p.1, -p.2) = c * R p := by
    by_cases hp : p.2 = 0
    · simp [R, hp]
    · simp only [R, if_neg hp, if_neg (neg_ne_zero.2 hp)]
      rw [← hS]
      refine hS' ?_
      rw [exp_log (neg_ne_zero.2 hp), exp_add, exp_log hp, exp_pi_mul_I, mul_neg_one]
  have hpΩ {p : ℝ × ℂ} (hp : p ∈ ball 0 ε) (h : p.2 ≠ 0) : (p.1, log p.2) ∈ Ω := by
    show (p.1, exp (log p.2)) ∈ ball 0 ε
    rwa [exp_log h]
  have hRF {p} (hp : p ∈ ball 0 ε) : R p ^ 2 = F p := by
    by_cases h : p.2 = 0
    · simp [R, h, (h0 p hp).2 h]
    · simp only [R, if_neg h, S, if_pos (hpΩ hp h)]
      rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, hlF _ (hpΩ hp h),
        Function.comp_apply]
      simp only [q]
      rw [exp_log h]
  have hRc {p : ℝ × ℂ} (hp : p ∈ ball 0 ε) (h : p.2 ∈ slitPlane) : ContinuousAt R p := by
    have h1 := slitPlane_ne_zero h
    have h2 : ContinuousAt (fun p : ℝ × ℂ => exp (l (p.1, log p.2) / 2)) p := by
      have h3 := (hl.continuousAt (hΩo.mem_nhds (hpΩ hp h1)))
      have h4 : ContinuousAt (fun p : ℝ × ℂ => (p.1, log p.2)) p :=
        continuousAt_fst.prodMk (continuousAt_snd.clog h)
      exact (ContinuousAt.comp (g := l) (f := fun p : ℝ × ℂ => (p.1, log p.2)) h3
        h4).div_const 2 |>.cexp
    refine h2.congr ?_
    filter_upwards [isOpen_ball.mem_nhds hp, continuousAt_snd.eventually_ne h1] with p' h3 h4
    simp only [R, S, if_neg h4, if_pos (hpΩ h3 h4)]
  refine ⟨R, c, hc, hR, fun p hp => ⟨?_, hRF hp⟩⟩
  by_cases h : p.2 = 0
  · have h1 : R p = 0 := by simp [R, h]
    rw [ContinuousAt, h1, tendsto_zero_iff_norm_tendsto_zero]
    have h2 : Tendsto (fun p => √‖F p‖) (𝓝 p) (𝓝 0) := by
      have h3 := (hF.continuousAt (isOpen_ball.mem_nhds hp)).norm.sqrt.tendsto
      rwa [(h0 p hp).2 h, norm_zero, Real.sqrt_zero] at h3
    refine h2.congr' ?_
    filter_upwards [isOpen_ball.mem_nhds hp] with p' hp'
    rw [← hRF hp', norm_pow, Real.sqrt_sq (norm_nonneg _)]
  · by_cases h1 : p.2 ∈ slitPlane
    · exact hRc hp h1
    · have h2 : -p.2 ∈ slitPlane := by
        rw [mem_slitPlane_iff, not_or, not_lt, not_not] at h1
        exact .inl (by simpa using h1.1.lt_of_ne fun h2 => h (Complex.ext h2 h1.2))
      have h3 : ContinuousAt (fun p : ℝ × ℂ => c * R (p.1, -p.2)) p :=
        continuousAt_const.mul (ContinuousAt.comp (g := R) (f := fun p : ℝ × ℂ => (p.1, -p.2))
          (hRc (by simpa [Prod.norm_def] using hp) h2) (by fun_prop))
      refine h3.congr (.of_forall fun p => ?_)
      simp only [hR, ← mul_assoc, ← sq, hc, one_mul]

/-- The coordinate of the plane has no continuous square root near zero. -/
private theorem not_eventually_sq_eq {g : ℂ → ℂ} :
    ¬ ∀ᶠ z in 𝓝 0, ContinuousAt g z ∧ g z ^ 2 = z := by
  intro h
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h
  let e (θ : ℝ) : ℂ := circleMap 0 (ε / 2) θ
  have he (θ : ℝ) : e θ ∈ ball 0 ε := by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  let f (θ : ℝ) : ℂ := g (e θ) * Complex.exp (-(θ / 2 * Complex.I))
  have hf : Continuous f := .mul (continuous_iff_continuousAt.2 fun θ =>
    ContinuousAt.comp (g := g) (h _ (he θ)).1 (continuous_circleMap 0 _).continuousAt) (by fun_prop)
  have hf2 (θ : ℝ) : f θ ^ 2 = ((ε / 2 : ℝ) : ℂ) := by
    rw [mul_pow, (h _ (he θ)).2, ← Complex.exp_nat_mul, show e θ = _ from circleMap_zero _ _,
      mul_assoc, ← Complex.exp_add]
    rw [show (θ * Complex.I + ((2 : ℕ) : ℂ) * -(θ / 2 * Complex.I) : ℂ) = 0 by push_cast; ring,
      Complex.exp_zero, mul_one]
  have h0 : f 0 ≠ 0 := fun h0 => (half_pos hε).ne' (by simpa [h0] using (hf2 0).symm)
  have h1 : f (2 * π) = -f 0 := by simp [f, e, circleMap, Complex.exp_neg]
  obtain h | h := isPreconnected_univ.eq_or_eq_neg_of_sq_eq (hf.continuousOn (s := univ))
    (continuousOn_const (c := f 0)) (fun θ _ => (hf2 θ).trans (hf2 0).symm) fun _ => h0
  · exact h0 (self_eq_neg.1 ((h (mem_univ (2 * π))).symm.trans h1))
  · exact h0 (self_eq_neg.1 (h (mem_univ 0)))

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M}

/-- **Near a point a chart is the quotient** by the even sign changes that fix the point. -/
theorem eventually_quotient {A : BifoldAtlas n I M S} {i : A.Index} {x₀ : Coord n}
    (hx : x₀ ∈ A.domain i) :
    (∀ᶠ v in 𝓝 0, A.chart i (x₀ + v) ∈ S ↔ ¬ IsFree {k ∈ A.axes i | x₀ k = 0} v) ∧
      ∀ᶠ p : Coord n × Coord n in 𝓝 0, A.chart i (x₀ + p.1) = A.chart i (x₀ + p.2) ↔
        ∃ s ∈ signGroup {k ∈ A.axes i | x₀ k = 0}, p.2 = signAct s p.1 := by
  set J : Finset (Fin n) := {k ∈ A.axes i | x₀ k = 0}
  have hJ {k} (hk : k ∈ J) : x₀ k = 0 := (Finset.mem_filter.1 hk).2
  have hc : Tendsto (fun v => x₀ + v) (𝓝 0) (𝓝 x₀) :=
    (continuous_const_add x₀).tendsto' 0 x₀ (add_zero x₀)
  have hd := (A.isOpen_domain i).mem_nhds hx
  have hJf (v) : IsFree J (x₀ + v) ↔ IsFree J v := by
    simp only [isFree_iff, PiLp.add_apply]
    refine forall₄_congr fun a ha b hb => ?_
    rw [hJ ha, hJ hb, zero_add, zero_add]
  constructor
  · filter_upwards [hc.eventually (FurtherProofs.ConicalBifolds.eventually_isFree_iff (A.axes i)
      x₀), hc.eventually hd] with v h1 h2
    rw [A.chart_mem_iff i _ h2, h1, hJf]
  · obtain ⟨U, hU, h⟩ := FurtherProofs.ConicalBifolds.exists_forall_signAct_iff (A.axes i) x₀
    have h1 := hc (inter_mem hU hd)
    filter_upwards [prod_mem_nhds h1 h1] with p ⟨h2, h3⟩
    rw [A.chart_eq_iff i _ h2.2 _ h3.2, h _ h2.1 _ h3.1]
    refine exists_congr fun s => and_congr_right fun hs => ?_
    have h4 : signAct s (x₀ + p.1) = x₀ + signAct s p.1 := PiLp.ext fun k => by
      by_cases hk : k ∈ J
      · simp [signAct, hJ hk]
      · simp [signAct, hs.1 k hk]
    rw [h4, add_right_inj]

/-- **Complex coordinates across a singular curve** have odd square roots at the points whose
stabiliser has order two. -/
theorem exists_isOddRoot {A : BifoldAtlas 3 I M S} {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (hJ : {k ∈ A.axes i | x k = 0}.card = 2) {ψ : M → ℂ}
    (hψ : ∀ᶠ m in 𝓝 (A.chart i x), ContinuousAt ψ m)
    (h0 : ∀ᶠ m in 𝓝 (A.chart i x), m ∈ S ↔ ψ m = 0) {c : ℂ → M} (hc0 : c 0 = A.chart i x)
    (hc : ∀ᶠ z in 𝓝 0, ContinuousAt c z ∧ ψ (c z) = z) : ∃ s r, IsOddRoot A ψ i x s r := by
  obtain ⟨h1, h2⟩ := eventually_quotient hx
  have hJx (k) : k ∈ ({k ∈ A.axes i | x k = 0} : Finset (Fin 3)) ↔ k ∈ A.axes i ∧ x k = 0 :=
    Finset.mem_filter
  generalize ({k ∈ A.axes i | x k = 0} : Finset (Fin 3)) = J at hJ h1 h2 hJx
  obtain ⟨T, hT, hT'⟩ := exists_split hJ
  -- the half turn
  let s (k : Fin 3) : ℤˣ := if k ∈ J then -1 else 1
  have hs : s ∈ signGroup J := ⟨fun k hk => if_neg hk, by simp [s, Finset.prod_ite_mem, hJ]⟩
  have hsA : s ∈ signGroup (A.axes i) := ⟨fun k hk => hs.1 k fun h => hk ((hJx k).1 h).1, hs.2⟩
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hJ
  have hs1 : s ≠ 1 := fun h => by simpa [s] using congrFun h a
  have hsx : signAct s x = x := PiLp.ext fun k => by
    by_cases hk : k ∈ ({a, b} : Finset (Fin 3))
    · simp [signAct, ((hJx k).1 hk).2]
    · simp [signAct, hs.1 k hk]
  have hsv (v) : signAct s (x + v) = x + signAct s v := by
    conv_rhs => rw [← hsx]
    exact PiLp.ext fun k => mul_add _ _ _
  have hTs (v) : T (signAct s v) = ((T v).1, -(T v).2) := by
    obtain ⟨h3, h4⟩ := (hT' v (signAct s v)).1 ⟨s, hs, rfl⟩
    refine Prod.ext h3.symm ?_
    obtain h5 | h5 := sq_eq_sq_iff_eq_or_eq_neg.1 h4
    · have h6 : signAct s v = v := T.injective (Prod.ext h3.symm h5.symm)
      have h7 : (T v).2 = 0 := not_not.1 fun h => hs1 ((hT v).2 h s hs h6)
      rw [h6, h7, neg_zero]
    · rw [h5, neg_neg]
  -- the function in the chart
  let F (p : ℝ × ℂ) : ℂ := ψ (A.chart i (x + T.symm p))
  have hx0 : Tendsto (fun p => x + T.symm p) (𝓝 0) (𝓝 x) :=
    (continuous_const.add T.symm.continuous).tendsto' 0 x (by simp)
  have hAx : Tendsto (A.chart i) (𝓝 x) (𝓝 (A.chart i x)) :=
    (A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1
    ((hx0.eventually ((A.isOpen_domain i).mem_nhds hx)).and (((hAx.comp hx0).eventually
      (hψ.and h0)).and ((T.symm.continuous.tendsto' 0 0 (map_zero _)).eventually h1)))
  have hF (p) (hp : p ∈ ball 0 ε) : ContinuousAt F p :=
    ContinuousAt.comp (g := ψ) (h3 p hp).2.1.1 (ContinuousAt.comp
      ((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds (h3 p hp).1))
        (continuous_const.add T.symm.continuous).continuousAt)
  have hF0 (p : ℝ × ℂ) (hp : p ∈ ball 0 ε) : F p = 0 ↔ p.2 = 0 := by
    obtain ⟨-, ⟨-, h4⟩, h5⟩ := h3 p hp
    have h6 := hT (T.symm p)
    rw [T.apply_symm_apply] at h6
    exact h4.symm.trans (h5.trans (h6.not.trans not_not))
  obtain ⟨R, c', hc', hRc, hR⟩ := exists_root_ball hε (fun p hp => (hF p hp).continuousWithinAt)
    hF0 fun p hp => by
      have h4 : T.symm (p.1, -p.2) = signAct s (T.symm p) := by
        rw [T.symm_apply_eq, hTs, T.apply_symm_apply]
      refine congrArg ψ ((A.chart_eq_iff i _ (h3 p hp).1 _ (h3 _ ?_).1).2 ⟨s, hsA, ?_⟩).symm
      · simpa [Prod.norm_def] using hp
      · rw [hsv, h4]
  let r (y : Coord 3) : ℂ := R (T (y - x))
  have hTx : Continuous fun y => T (y - x) := T.continuous.comp (continuous_id.sub continuous_const)
  have hr {y : Coord 3} (hy : T (y - x) ∈ ball 0 ε) :
      ContinuousAt r y ∧ r y ^ 2 = ψ (A.chart i y) := by
    refine ⟨ContinuousAt.comp (g := R) (hR _ hy).1 hTx.continuousAt, (hR _ hy).2.trans ?_⟩
    show ψ (A.chart i (x + T.symm (T (y - x)))) = _
    rw [T.symm_apply_apply, add_sub_cancel]
  have hy0 : ∀ᶠ y in 𝓝 x, T (y - x) ∈ ball 0 ε :=
    (hTx.tendsto' x 0 (by simp)).eventually (ball_mem_nhds 0 hε)
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (hc'.trans (one_pow 2).symm)
  -- an even root comes from the manifold
  · exfalso
    rw [show (0 : Coord 3 × Coord 3) = (0, 0) from rfl, nhds_prod_eq, eventually_prod_self_iff
      (r := fun v v' => A.chart i (x + v) = A.chart i (x + v') ↔
        ∃ s ∈ signGroup ({a, b} : Finset (Fin 3)), v' = signAct s v)] at h2
    obtain ⟨W, hW, h2⟩ := h2
    have h4 : ∀ᶠ y in 𝓝 x, y - x ∈ W := ((continuous_id.sub continuous_const).tendsto' x 0
      (sub_self x)).eventually hW
    obtain ⟨U, hU, hUo, hxU⟩ := _root_.mem_nhds_iff.1
      (h4.and (hy0.and ((A.isOpen_domain i).mem_nhds hx)))
    let g (m : M) : ℂ := r (Function.invFunOn (A.chart i) U m)
    have hg {y} (hy : y ∈ U) : g (A.chart i y) = r y := by
      have h5 := Function.invFunOn_mem (f := A.chart i) ⟨y, hy, rfl⟩
      have h6 := (h2 _ (hU h5).1 _ (hU hy).1).1 (by
        rw [add_sub_cancel, add_sub_cancel]
        exact Function.invFunOn_eq (f := A.chart i) ⟨y, hy, rfl⟩)
      obtain ⟨h7, h8⟩ := (hT' _ _).1 h6
      obtain h9 | h9 := sq_eq_sq_iff_eq_or_eq_neg.1 h8
      · exact congrArg R (Prod.ext h7 h9)
      · exact (congrArg R (Prod.ext h7 h9 : _ = ((T (y - x)).1, -(T (y - x)).2))).trans
          ((hRc _).trans (one_mul _))
    refine not_eventually_sq_eq (g := g ∘ c) ?_
    have h5 := hc.self_of_nhds.1.tendsto
    rw [hc0] at h5
    filter_upwards [hc, h5 (A.nhds_le_map hx (image_mem_map (hUo.mem_nhds hxU)))] with
      z ⟨hz, hz'⟩ ⟨y, hy, hyz⟩
    have h6 : ContinuousAt g (A.chart i y) := by
      refine Tendsto.mono_left (tendsto_map'_iff.2 ?_) (A.nhds_le_map (hU hy).2.2)
      rw [hg hy]
      exact (hr (hU hy).2.1).1.tendsto.congr' (eventually_of_mem (hUo.mem_nhds hy)
        fun y' hy' => (hg hy').symm)
    refine ⟨ContinuousAt.comp (hyz ▸ h6) hz, ?_⟩
    rw [Function.comp_apply, ← hyz, hg hy, (hr (hU hy).2.1).2, hyz, hz']
  refine ⟨s, r, hsA, hs1, hsx, fun {t} ht htx => ?_, hy0.mono fun y hy =>
    ⟨(hr hy).1, (hr hy).2, ?_⟩⟩
  · have h4 {k} (hk : k ∉ ({a, b} : Finset (Fin 3))) : t k = 1 := by
      by_cases h5 : k ∈ A.axes i
      · have h6 : x k ≠ 0 := fun h6 => hk ((hJx k).2 ⟨h5, h6⟩)
        have h7 : ((t k : ℤ) : ℝ) * x k = x k := congrArg (fun v : Coord 3 => v k) htx
        have h8 : ((t k : ℤ) : ℝ) = 1 := mul_right_cancel₀ h6 (h7.trans (one_mul _).symm)
        exact Units.val_eq_one.1 (by exact_mod_cast h8)
      · exact ht.1 k h5
    have h5 : t a * t b = 1 := by
      rw [← Finset.prod_pair hab, ← ht.2]
      exact Finset.prod_subset (Finset.subset_univ _) fun k _ hk => h4 hk
    have h6 {k} (hk : k ∈ ({a, b} : Finset (Fin 3))) : t k = t a := by
      obtain rfl | hk := Finset.mem_insert.1 hk
      · rfl
      · rw [Finset.mem_singleton.1 hk, eq_inv_of_mul_eq_one_right h5, Int.units_inv_eq_self]
    obtain h7 | h7 := Int.units_eq_one_or (t a)
    · exact .inl (funext fun k => (em (k ∈ _)).elim (fun h => (h6 h).trans h7) h4)
    · exact .inr (funext fun k => (em (k ∈ _)).elim
        (fun h => ((h6 h).trans h7).trans (if_pos h).symm) fun h => (h4 h).trans (if_neg h).symm)
  · show R (T (signAct s y - x)) = -R (T (y - x))
    have h4 : signAct s y - x = signAct s (y - x) := by
      rw [sub_eq_iff_eq_add', ← hsv, add_sub_cancel]
    rw [h4, hTs, hRc, neg_one_mul]

end Supplements.StrongMarking

end
