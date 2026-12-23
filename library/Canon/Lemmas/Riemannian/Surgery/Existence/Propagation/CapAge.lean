/-
The age of the caps that made points of bounded curvature near blow-up points.
-/
import Canon.Lemmas.Riemannian.Geometrisation.LocalControl.EarlierHistory
import Canon.Lemmas.Riemannian.Surgery.Existence.CapNoncollapsed
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.CapScale
import Canon.Lemmas.Riemannian.Surgery.Existence.Propagation.Core
import Canon.Lemmas.Riemannian.Surgery.StandardSolution.LowerBound

/-!
# The age of a cap

The curvature of non-collapsed standard solutions blows up everywhere at the time one.  So a cap
which made a point near the base point of a blow-up sequence, with `R` bounded since on the scale of
the base point and that scale comparable to the scale of the cap, has an age bounded away from one.

* `Riemannian.Surgery.BlowUpSequence.isNoncollapsedBelow_of_caps`: the limits of these caps are
  non-collapsed.
* `Riemannian.Surgery.BlowUpSequence.exists_capAge_le`: the bound of the age.

Route: at the age `θ` the caps persist and subconverge to a standard solution, which is
non-collapsed; at an earlier time near one its curvature on the unit ball then exceeds the bound
along the trajectory.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace Riemannian.Surgery

open Coord (Space Form)

universe u

namespace BlowUpSequence

variable {ε C κ A K T M : ℝ}

/-- **Limits of caps near blow-up points are non-collapsed.**  Caps, followed forwards, that made
points at bounded distance from the base points with `R` bounded since, and whose scales are
comparable to those of the base points, have non-collapsed limits. -/
theorem isNoncollapsedBelow_of_caps (B : BlowUpSequence.{u} ε C κ)
    {w : ∀ k, (B.S k).space.carrier} {s q R : ℕ → ℝ} (hV : ∀ k, 0 < B.scale k)
    (hw : ∀ k, w k ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k)
      (A / √(B.scale k)))
    (hs : ∀ k, s k ∈ Icc ((B.S k).finish - T / B.scale k) (B.S k).finish)
    (hK : ∀ k, (B.H k).ScalLEBack (s k) (fun _ => K * B.scale k) (w k))
    (hq : ∀ k, 0 < q k) (hM : ∀ k, B.scale k ≤ M * q k)
    {S' : ℕ → Stage.{u}} {HA : ∀ k, History (S' k)}
    {Φ : ∀ k, OpenPartialHomeomorph (B.S k).space.carrier (S' k).space.carrier}
    (hE : ∀ k, History.IsEarlier (HA k) (B.H k) (Φ k)) (hwΦ : ∀ k, w k ∈ (Φ k).source)
    {ι : ∀ k, Space 3 → (S' k).space.carrier} (hR : Tendsto R atTop atTop)
    (hι : ∀ k, (HA k).IsCapChart (s k) (B.P k).δ (q k) (R k) (ι k))
    (hιw : ∀ k, Φ k (w k) ∈ ι k '' Metric.closedBall 0 1) (hlt : ∀ k, s k < (S' k).finish)
    {G : ℝ → Space 3 → Form 3} {τ₀ : ℝ} (hG : IsStandardSolution G τ₀)
    (hlife : ∀ τ ∈ Ioo 0 τ₀, ∀ᶠ k in atTop, s k + τ / q k ≤ (S' k).finish)
    (hlim : ∀ τ ∈ Ioo 0 τ₀, ∀ K', IsCompact K' → ∀ l,
      TendstoUniformlyOn (fun k (p : ℝ × Space 3) => iteratedFDeriv ℝ l
          (fun z => q k • (HA k).family (ι k) (s k + p.1 / q k) z) p.2)
        (fun p => iteratedFDeriv ℝ l (G p.1) p.2) atTop (Icc 0 τ ×ˢ K'))
    (ρ' : ℝ) : IsStandardSolution.IsNoncollapsedBelow κ ρ' G τ₀ := by
  refine History.isNoncollapsedBelow_of_caps_forallBack
    (fun k => ((hE k).isBubblingOff (B.bubbling k)).1) (fun A₁ hA₁ => ?_)
    (fun k => (B.bubbling k).nonneg_of_isUnscathed (hK k).isUnscathed) hq hR hι hG hlife hlim ρ'
  obtain ⟨A', hA', hAA, hTA, hMA⟩ :
      ∃ A' > (0 : ℝ), A ≤ A' ∧ T ≤ A' ∧ A₁ * √|M| ≤ A' :=
    ⟨max (max A T) (max (A₁ * √|M|) 1), by positivity, by simp, by simp, by simp⟩
  filter_upwards [B.noncollapsed A' hA' (|K| + 1) (by positivity)] with k hk
  have hV0 : 0 < √(B.scale k) := Real.sqrt_pos.2 (hV k)
  have hq0 : 0 < √(q k) := Real.sqrt_pos.2 (hq k)
  have hVq : √(B.scale k) ≤ √|M| * √(q k) := by
    rw [← Real.sqrt_mul (abs_nonneg M)]
    exact Real.sqrt_le_sqrt
      ((hM k).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (hq k).le))
  obtain ⟨y, hy, hye⟩ := hιw k
  refine ⟨y, hy, hye ▸ ?_⟩
  have h := hk (w k) (ball_subset_ball (div_le_div_of_nonneg_right hAA hV0.le) (hw k)) (s k)
    ((sub_le_sub_left (div_le_div_of_nonneg_right hTA (hV k).le) _).trans (hs k).1) (hs k).2
    ((hK k).mono fun _ _ => mul_le_mul_of_nonneg_right
      ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one)) (hV k).le)
  refine ((hE k).forallBack (B.bubbling k) (hlt k) (fun _ _ _ _ _ h => h) (hwΦ k) h).imp
    fun S t x hp z hz r hr hrA => hp z (ball_subset_ball ?_ hz) r hr ?_
  · change A₁ / √(q k) ≤ A' / √(B.scale k)
    rw [div_le_div_iff₀ hq0 hV0]
    exact (mul_le_mul_of_nonneg_left hVq hA₁.le).trans
      ((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right hMA hq0.le))
  · change r * √(B.scale k) ≤ A'
    calc r * √(B.scale k) ≤ r * (√|M| * √(q k)) := mul_le_mul_of_nonneg_left hVq hr.le
      _ = √|M| * (r * √(q k)) := mul_left_comm _ _ _
      _ ≤ √|M| * A₁ := mul_le_mul_of_nonneg_left hrA (Real.sqrt_nonneg _)
      _ ≤ A' := by linarith [mul_comm A₁ √|M|]

/-- **The age of a cap is bounded away from one.**  Caps that made points at bounded distance from
the base points, with `R` bounded since on the scale of the base points and that scale at most a
multiple of theirs, are in the end of age at most `θ` for some `θ < 1`, if they persist up to each
age below one. -/
theorem exists_capAge_le (hκ : 0 < κ) (B : BlowUpSequence.{u} ε C κ)
    {w : ∀ k, (B.S k).space.carrier} {s q : ℕ → ℝ} (hV : ∀ k, 0 < B.scale k)
    (hw : ∀ k, w k ∈ Riemannian.ball ((B.S k).metric (B.S k).finish) (B.x k)
      (A / √(B.scale k)))
    (hs : ∀ k, s k ∈ Icc ((B.S k).finish - T / B.scale k) (B.S k).finish)
    (hK : ∀ k, (B.H k).ScalLEBack (s k) (fun _ => K * B.scale k) (w k))
    (hM : ∀ k, B.scale k ≤ M * q k)
    (hmade : ∀ k, (B.H k).IsMadeByCap (B.P k) (s k) (q k) (w k))
    (hP : B.CapsPersistAlong s q w) :
    ∃ θ < (1 : ℝ), ∀ᶠ k in atTop, ((B.S k).finish - s k) * q k ≤ θ := by
  obtain ⟨C₁, Q₁, -, hQ₁, hgrad⟩ :=
    IsStandardSolution.exists_derivative_bounds_of_le_scal hκ one_pos
  obtain ⟨c, hc, hlow⟩ :=
    IsStandardSolution.exists_div_le_max_scal (C := C₁) hκ one_pos hQ₁
  set N := max (|K| * |M| + 1) Q₁ + 1 with hN_def
  have hN : 0 < N := add_pos_of_nonneg_of_pos (hQ₁.le.trans (le_max_right _ _)) one_pos
  obtain ⟨θ', hθ'0, hθ'1, hθ'N⟩ : ∃ θ' : ℝ, 0 < θ' ∧ θ' < 1 ∧ N ≤ c / (1 - θ') := by
    have h1 : max (1 - c / N) (1 / 2) < 1 :=
      max_lt (by linarith [div_pos hc hN]) (by norm_num)
    refine ⟨max (1 - c / N) (1 / 2), lt_max_of_lt_right (by norm_num), h1, ?_⟩
    rw [le_div_iff₀ (by linarith), mul_comm, ← le_div_iff₀ hN]
    linarith [le_max_left (1 - c / N) (1 / 2)]
  obtain ⟨θ, hθ'θ, hθ1⟩ := exists_between hθ'1
  have hθ0 : 0 < θ := hθ'0.trans hθ'θ
  refine ⟨θ, hθ1, by_contra fun hnot => ?_⟩
  obtain ⟨Bd, hBd⟩ := hP θ hθ1
  have hq : ∀ k, 0 < q k := fun k =>
    lt_of_lt_of_le (by have := B.h_pos k; positivity) (hmade k).scale_mem.1
  have hs0 : ∀ k, 0 ≤ s k := fun k =>
    (B.bubbling k).nonneg_of_isUnscathed (hK k).isUnscathed
  have hMpos : 0 < M := pos_of_mul_pos_left ((hV 0).trans_le (hM 0)) (hq 0).le
  have hq1 : Tendsto (fun k => q k * (1 + s k)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => ?_)
      ((tendsto_atTop_add_const_right _ (-T) B.scal_mul_finish_tendsto).atTop_div_const hMpos)
    change (B.scale k * (B.S k).finish + -T) / M ≤ q k * (1 + s k)
    rw [div_le_iff₀ hMpos]
    have h1 : B.scale k * (B.S k).finish + -T ≤ B.scale k * s k := by
      have := mul_le_mul_of_nonneg_left (hs k).1 (hV k).le
      rw [mul_sub, mul_div_cancel₀ _ (hV k).ne'] at this
      linarith
    nlinarith [mul_le_mul_of_nonneg_right (hM k) (hs0 k), mul_pos hMpos (hq k)]
  -- the points of larger age, at the age `θ`
  obtain ⟨φ, hφ, hφ'⟩ := extraction_forall_of_frequently
    (P := fun (n : ℕ) k => θ < ((B.S k).finish - s k) * q k ∧
      ∀ ⦃A' : Stage.{u}⦄ ⦃HA : History A'⦄
        ⦃Φ : OpenPartialHomeomorph (B.S k).space.carrier A'.space.carrier⦄,
        History.IsEarlier HA (B.H k) Φ → w k ∈ Φ.source → s k < A'.finish →
        (A'.finish - s k) * q k ≤ θ →
          ∃ ι : Space 3 → A'.space.carrier,
            HA.IsCapChart (s k) (B.P k).δ (q k) ((n : ℝ) + 2) ι ∧
            Φ (w k) ∈ ι '' Metric.closedBall 0 1 ∧ ∀ t ∈ Icc (s k) A'.finish,
              ∀ y ∈ Metric.ball (0 : Space 3) ((n : ℝ) + 2),
                Coord.scal (HA.family ι t) y ≤ Bd * q k)
    fun n => ((not_eventually.1 hnot).and_eventually (hBd _)).mono fun k hk =>
      ⟨not_le.1 hk.1, hk.2⟩
  have hstage : ∀ n, ∃ (S' : Stage.{u}) (HA : History S')
      (Φ : OpenPartialHomeomorph (B.S (φ n)).space.carrier S'.space.carrier)
      (ι : Space 3 → S'.space.carrier),
      History.IsEarlier HA (B.H (φ n)) Φ ∧ w (φ n) ∈ Φ.source ∧
        S'.finish = s (φ n) + θ / q (φ n) ∧
        HA.IsCapChart (s (φ n)) (B.P (φ n)).δ (q (φ n)) ((n : ℝ) + 2) ι ∧
        Φ (w (φ n)) ∈ ι '' Metric.closedBall 0 1 ∧
        ∀ t ∈ Icc (s (φ n)) S'.finish, ∀ y ∈ Metric.ball (0 : Space 3) ((n : ℝ) + 2),
          Coord.scal (HA.family ι t) y ≤ Bd * q (φ n) := fun n => by
    set k := φ n
    have hst : s k < s k + θ / q k := lt_add_of_pos_right _ (div_pos hθ0 (hq k))
    have ht : s k + θ / q k ≤ (B.S k).finish := by
      rw [← le_sub_iff_add_le', div_le_iff₀ (hq k)]
      exact (hφ' n).1.le
    obtain ⟨S', HA, Φ, hE, hfin, hwΦ⟩ :=
      (hK k).isUnscathed.exists_isEarlier hst (B.bubbling k) ht
    obtain ⟨ι, hι, hιw, hb⟩ := (hφ' n).2 hE hwΦ (hfin ▸ hst)
      (by rw [hfin, add_sub_cancel_left, div_mul_cancel₀ _ (hq k).ne'])
    exact ⟨S', HA, Φ, ι, hE, hwΦ, hfin, hι, hιw, hb⟩
  choose S' HA Φ ι hE hwΦ hfin hι hιw hb using hstage
  have hbo : ∀ n, (HA n).IsBubblingOff (B.P (φ n)) := fun n =>
    ((hE n).isBubblingOff (B.bubbling (φ n))).1
  have hR : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hage : ∀ n, ((S' n).finish - s (φ n)) * q (φ n) = θ := fun n => by
    rw [hfin, add_sub_cancel_left, div_mul_cancel₀ _ (hq _).ne']
  have hlt : ∀ n, s (φ n) < (S' n).finish := fun n => by
    rw [hfin]
    exact lt_add_of_pos_right _ (div_pos hθ0 (hq _))
  set F := fun n => (HA n).capFlow (s (φ n)) (q (φ n)) (ι n) with hF
  have hflow : ∀ τ ∈ Ioo 0 θ, ∀ r : ℝ, ∀ᶠ n in atTop,
      Coord.IsFlowOn (F n) (Icc 0 τ) (Metric.ball 0 r) := fun τ hτ r =>
    (hR.eventually_ge_atTop r).mono fun n hn =>
      (((hι n).mono hn).isFlowOn_capFlow (hbo n) (hq _)).mono
        (Icc_subset_Icc_right ((hage n).symm ▸ hτ.2.le))
  obtain ⟨σ, G, hσ, hG, hlim⟩ := History.exists_isStandardSolution_of_capCharts hbo hθ0
    (fun n => hs0 (φ n)) (fun n => hq (φ n)) (hq1.comp hφ.tendsto_atTop)
    (fun n => B.δ_pos (φ n)) (B.δ_tendsto.comp hφ.tendsto_atTop) hR hι
    (fun τ hτ => Eventually.of_forall fun n => by
      rw [hfin]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hτ.2.le (hq _).le)) hb
  -- the limit is not collapsed
  set χ := φ ∘ σ
  have hnc : IsStandardSolution.IsNoncollapsedBelow κ 1 G θ :=
    (B.comp χ (hφ.tendsto_atTop.comp hσ.tendsto_atTop)).isNoncollapsedBelow_of_caps
      (fun n => hV (χ n)) (fun n => hw (χ n)) (fun n => hs (χ n)) (fun n => hK (χ n))
      (fun n => hq (χ n)) (fun n => hM (χ n)) (fun n => hE (σ n)) (fun n => hwΦ (σ n))
      (hR.comp hσ.tendsto_atTop) (fun n => hι (σ n)) (fun n => hιw (σ n)) (fun n => hlt (σ n))
      hG
      (fun τ hτ => Eventually.of_forall fun n => by
        rw [hfin]
        exact add_le_add le_rfl (div_le_div_of_nonneg_right hτ.2.le (hq _).le))
      hlim 1
  -- the curvature of the limit near one against the bound along the trajectory
  have hg : ContDiff ℝ ∞ (G θ') := contDiffOn_univ.1 (hG.isFlowOn.isMetricOn θ').contDiffOn
  have hmet : ∀ r : ℝ, ∀ᶠ n in atTop, IsMetricOn (F (σ n) θ') (Metric.ball 0 r) :=
    fun r => (hσ.tendsto_atTop.eventually (hflow θ' ⟨hθ'0, hθ'θ⟩ r)).mono fun n hn =>
      hn.isMetricOn θ'
  have hnear : ∀ y, SmoothConvergence.TendstoNear atTop (fun n => F (σ n) θ') (G θ') y :=
    tendstoNear_of_exhausting hg hmet fun K' hK' l =>
      (((hlim θ' ⟨hθ'0, hθ'θ⟩ K' hK' l).comp fun z : Space 3 => (θ', z)).mono
        fun z hz => ⟨⟨hθ'0.le, le_rfl⟩, hz⟩).congr (Eventually.of_forall fun n z _ => by
          refine congrArg (fun f => iteratedFDeriv ℝ l f z) (funext fun y => ?_)
          simp only [hF, History.capFlow, inv_mul_eq_div, add_comm (θ' / q (φ (σ n))),
            max_eq_right (le_add_of_nonneg_right (div_nonneg hθ'0.le (hq _).le))])
  have hG2 : IsMetricOn (G θ') (Metric.ball (0 : Space 3) 2) := by
    have h := hG.isFlowOn.isMetricOn θ'
    exact ⟨Metric.isOpen_ball, h.contDiffOn.mono (subset_univ _), h.symm,
      fun z _ => h.pos z (mem_univ z)⟩
  obtain ⟨n, hn⟩ := (eventually_forall_norm_sub_lt (isCompact_closedBall (0 : Space 3) 1)
    (f := fun n => Coord.scal (F (σ n) θ')) (g := Coord.scal (G θ'))
    (fun y hy => Coord.tendstoNear_scal (hnear y) (hmet 2) hG2
      (Metric.closedBall_subset_ball one_lt_two hy)) one_pos).exists
  set m := σ n
  obtain ⟨z, hz, hze⟩ := hιw m
  have hzR : z ∈ Metric.ball (0 : Space 3) ((m : ℝ) + 2) :=
    Metric.closedBall_subset_ball (by linarith [Nat.cast_nonneg (α := ℝ) m]) hz
  have ht : s (φ m) + θ' / q (φ m) ∈ Icc (s (φ m)) (S' m).finish :=
    ⟨le_add_of_nonneg_right (div_nonneg hθ'0.le (hq _).le), by
      rw [hfin]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right hθ'θ.le (hq _).le)⟩
  have hfam : Coord.scal ((HA m).family (ι m) (s (φ m) + θ' / q (φ m))) z ≤
      K * B.scale (φ m) := by
    rw [((hbo m).curvature_family Metric.isOpen_ball (hι m).contMDiffOn
      (hι m).injective_mfderiv (hι m).unscathed ht hzR).1, hze]
    exact ((hE m).scalLEBack (B.bubbling _) (hlt m) (hK (φ m))).scalBack_le (hbo m) ht
  have hFle : Coord.scal (F m θ') z ≤ |K| * |M| := by
    have hm : IsMetricOn ((HA m).family (ι m) (s (φ m) + θ' / q (φ m)))
        (Metric.ball 0 ((m : ℝ) + 2)) := by
      simpa only [max_eq_right ht.1] using ((hbo m).isFlowOn_family Metric.isOpen_ball
        (hι m).contMDiffOn (hι m).injective_mfderiv (hι m).unscathed).isMetricOn
          (s (φ m) + θ' / q (φ m))
    have e : F m θ' =
        fun z => q (φ m) • (HA m).family (ι m) (s (φ m) + θ' / q (φ m)) z := funext fun z => by
      simp only [hF, History.capFlow, inv_mul_eq_div, add_comm (θ' / q (φ m)), max_eq_right ht.1]
    rw [e, hm.scal_const_smul hzR (hq _), inv_mul_eq_div, div_le_iff₀ (hq _)]
    calc Coord.scal ((HA m).family (ι m) (s (φ m) + θ' / q (φ m))) z ≤ K * B.scale (φ m) := hfam
      _ ≤ |K| * (|M| * q (φ m)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self K) (hV _).le).trans (mul_le_mul_of_nonneg_left
          ((hM _).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (hq _).le)) (abs_nonneg K))
      _ = |K| * |M| * q (φ m) := (mul_assoc _ _ _).symm
  have hGlt : Coord.scal (G θ') z < |K| * |M| + 1 := by
    have := abs_lt.1 (lt_of_le_of_lt (le_of_eq (Real.norm_eq_abs _).symm) (hn z hz))
    linarith [this.1]
  have hbound := hlow G θ hG hnc
    (fun t ht y hy => (hgrad G θ hG hnc t ht y hy.le).1) θ' ⟨hθ'0.le, hθ'θ⟩ z
  linarith [max_le_max hGlt.le (le_refl Q₁)]

end BlowUpSequence

end Riemannian.Surgery

end
