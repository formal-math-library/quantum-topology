/-
Flows of monopole Floer theory on short steps.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FlowLocalLimits
import Canon.Lemmas.MonopoleFloer.Lines.PathLocalLimits
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.Equation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.TemporalPaths

/-!
# Flows on short steps

A step between two near times moves the metric for one unit of time.  We look at flows on shorter
and shorter steps of this kind, near any times.  If their energy is bounded, a subsequence tends to
a trajectory for the data at one time, up to gauge transformations of the slice.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.IsLineFlow.congr_shift`: flows at other times.
* `FurtherProofs.MonopoleKnot.DataPath.exists_tendsToPath_of_tendsto`: the limit.
-/

open Filter Manifold MonopoleFloer Set Topology
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Limit

variable {D : SliceDatum}

/-- A one-form as a pair on the cylinder. -/
private theorem pathEquiv_oneForm (b : ℝ → D.Slice → Fin 3 → ℝ) (p : ℝ × D.Slice) :
    D.pathEquiv (0, fun r => (b r, 0)) p =
      WithLp.toLp 2 (WithLp.toLp 2 (Fin.cons 0 fun i => b p.1 p.2 i / 2), 0) := by
  obtain ⟨q, -, hq⟩ := exists_toSpinor_eq D.isLocalFrameOn D.contMDiff_field D.field_ne_zero p.2
  exact congrArg (fun q => WithLp.toLp 2 (_, q)) ((hq 0).trans (zero_mul _))

/-- **Limits of monopoles** for metrics which tend to that of a cylinder move against the
gradient. -/
private theorem timeDeriv_eq_of_equation {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {G : Λ → D.metric.cylinder.Stretch} (hG : MetricFrame.IsSmoothFamily G) {l : ℕ → Λ} {l₀ : Λ}
    (hl : Tendsto l atTop (𝓝 l₀)) (h₀ : ∀ p, (G l₀).toFun p = 1)
    {x : ℕ → ℝ → MonopoleFloer.Field D.Slice} (hx : ∀ n, IsSmoothFamily (x n))
    {b : ℕ → ℝ → D.Slice → Fin 3 → ℝ} {b₀ : D.Slice → Fin 3 → ℝ} {r : ℝ}
    (hb : ∀ y, Tendsto (fun n => b n r y) atTop (𝓝 (b₀ y)))
    (h : ∀ n y, D.spinc.theory.equation (G (l n)) (D.pathEquiv (0, x n)) (r, y) +
      D.pathEquiv (0, fun r => (b n r, 0)) (r, y) = 0)
    {g : ℕ → D.Slice → ℂ} (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
    {w : ℝ → MonopoleFloer.Field D.Slice} (hw : IsSmoothFamily w) {a c : ℝ}
    (hxw : TendsToPath D.frame (Icc a c)
      (fun n r => gaugeField D.isLocalFrameOn D.field (g n) (x n r)) w) (hr : r ∈ Ioo a c) :
    timeDeriv 1 w r = -gradient D.isLocalFrameOn D.field (fun _ => (b₀, 0)) (w r) := by
  have hs {z : ℝ → MonopoleFloer.Field D.Slice} (hz : IsSmoothFamily z) :
      D.spinc.pairs.IsSmooth (D.pathEquiv (0, z)) :=
    SliceDatum.isSmooth_path.2 ⟨contMDiff_const, hz⟩
  have hx' (n : ℕ) := isSmoothFamily_gaugeField D.isLocalFrameOn D.contMDiff_field D.field_ne_zero
    (hx n) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
  have key (y : D.Slice) : D.equation (fun _ => (b₀, 0)) (D.pathEquiv (0, w)) (r, y) = 0 := by
    have h1 := SpincBundle.tendsto_equation hG hl (fun n => hs (hx' n)) (hs hw)
      (D.tendstoSmoothlyAt_of_tendsToPath hx' hw hxw (x := (r, y)) hr)
    have h2 (n : ℕ) : D.spinc.theory.equation (G (l n)) (D.pathEquiv (0, fun r =>
        gaugeField D.isLocalFrameOn D.field (g n) (x n r))) (r, y) =
          -D.pathEquiv (0, fun r => (b n r, 0)) (r, y) := by
      rw [← D.gauge_pathEquiv_slice (hg n), theory_equation_gauge (G (l n))
        (g := fun p : ℝ × D.Slice => g n p.2) ((hg n).1.comp contMDiff_snd)
          (fun q => (hg n).2 q.2) (hs (hx n)), eq_neg_of_add_eq_zero_left (h n y), map_neg,
        pathEquiv_oneForm, turnPair_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero]
    have h3 : Tendsto (fun n => -D.pathEquiv (0, fun r => (b n r, 0)) (r, y)) atTop
        (𝓝 (-D.pathEquiv (0, fun _ => (b₀, 0)) (r, y))) := by
      simp only [pathEquiv_oneForm]
      exact Tendsto.neg (((WithLp.prod_continuous_toLp 2 _ _).tendsto _).comp
        (Tendsto.prodMk_nhds (((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2
          (Fin.cases tendsto_const_nhds fun i =>
            (((continuous_apply i).tendsto _).comp (hb y)).div_const 2))) tendsto_const_nhds))
    have h4 := tendsto_nhds_unique h1 (h3.congr fun n => (h2 n).symm)
    rw [SpincBundle.theory_equation_eq _ (hs hw) (Eventually.of_forall h₀)] at h4
    exact add_eq_zero_iff_eq_neg.2 h4
  have h1 : D.pathEquiv (0, fun _ => timeDeriv 1 w r + gradient D.isLocalFrameOn D.field
      (fun _ => (b₀, 0)) (w r)) = D.pathEquiv (0, 0) := by
    refine funext fun p => Eq.trans ?_ (congrFun SliceDatum.pathEquiv_zero p).symm
    have h1 := (congrFun (D.equation_path (p := fun _ => (b₀, 0)) (hs hw)) (r, p.2)).symm.trans
      (key p.2)
    simp only [Pi.zero_apply, orbitDirection_zero, add_zero] at h1
    exact h1
  exact eq_neg_of_add_eq_zero_left (congrFun (congrArg Prod.snd (D.pathEquiv.injective h1)) r)

end Limit

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V}

/-- **Flows on moving cylinders at other times.**  Only the values near the times in question
matter. -/
theorem IsLineFlow.congr_shift {σ σ' : ℝ → V} {hσ : ContDiff ℝ ∞ σ} {hσ' : ContDiff ℝ ∞ σ'}
    {p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {I J : Set ℝ}
    {z z' : ℝ → MonopoleFloer.Field Y} (h : (P.comp hσ).IsLineFlow p I z) {u : ℝ}
    (hz' : IsSmoothFamily z') (hJ : ∀ r ∈ J, r + u ∈ I)
    (hJσ : ∀ r ∈ J, ∀ᶠ s in 𝓝 r, σ' s = σ (s + u) ∧ z' s = z (s + u)) :
    (P.comp hσ').IsLineFlow (fun r => p (r + u)) J z' := by
  refine ⟨hz', fun r hr => ?_⟩
  have h1 := h.2 (r + u) (hJ r hr)
  have h2 := (hJσ r hr).self_of_nhds
  have h3 : (P.comp hσ').rate r = (P.comp hσ).rate (r + u) := by
    ext y i j
    let f (t s : V) := frameMatrix (P.isLocalFrameOn t) (P.frame s) y i j
    show deriv (fun s => f (σ' r) (σ' s)) r = deriv (fun s => f (σ (r + u)) (σ s)) (r + u)
    rw [← deriv_comp_add_const, h2.1]
    exact EventuallyEq.deriv_eq ((hJσ r hr).mono fun s hs => congrArg (f _) hs.1)
  have h4 : timeDeriv 1 (fun s => (P.comp hσ').transfer s r (z' s)) r =
      timeDeriv 1 (fun s => (P.comp hσ).transfer s (r + u) (z s)) (r + u) := by
    rw [← timeDeriv_shift]
    have h5 : (fun s => (P.comp hσ').transfer s r (z' s)) =ᶠ[𝓝 r]
        fun s => (P.comp hσ).transfer (s + u) (r + u) (z (s + u)) := by
      filter_upwards [hJσ r hr] with s hs
      show P.transfer (σ' s) (σ' r) (z' s) = P.transfer (σ (s + u)) (σ (r + u)) (z (s + u))
      rw [hs.1, hs.2, h2.1]
    rw [timeDeriv_one, timeDeriv_one]
    exact Prod.ext (funext fun y => (h5.fun_comp fun x => x.1 y).deriv_eq)
      (funext fun y => (h5.fun_comp fun x => x.2 y).deriv_eq)
  have h5 : (P.comp hσ').slope r = (P.comp hσ).slope (r + u) := by
    show P.slope (σ' r) = P.slope (σ (r + u))
    rw [h2.1]
  rw [h4, h1, h3, h5, h2.2]

variable (P) in
private theorem stretchAlong_eq_one {t : V} {σ : ℝ → V} (hσ : ContDiff ℝ ∞ σ) {p : ℝ × Y}
    (h : σ p.1 = t) : (P.stretchAlong t hσ).toFun p = 1 := by
  subst h
  refine (congrArg cylinderTurn (SeibergWitten.frameMatrix_self (P.isLocalFrameOn _) p.2)).trans ?_
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  exacts [rfl, rfl, rfl, by simp [Matrix.one_apply]]

/-- A subsequence which converges, or which tends to one of the two ends. -/
private theorem exists_tendsto_clamp (u : ℕ → ℝ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ K, ∃ v, Tendsto (fun n => max (-K) (min (u (φ n)) K)) atTop (𝓝 v) := by
  obtain ⟨a, -, φ, hφ, h⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (u n : EReal)
  refine ⟨φ, hφ, fun K => ?_⟩
  induction a using EReal.rec with
  | bot =>
    refine ⟨-K, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [(EReal.tendsto_coe_nhds_bot_iff.1 h).eventually_le_atBot (-|K|)] with n hn
    rw [min_eq_left (hn.trans (neg_abs_le K)), max_eq_left (hn.trans (neg_le_neg (le_abs_self K)))]
  | coe a => exact ⟨_, tendsto_const_nhds.max ((EReal.tendsto_coe.1 h).min tendsto_const_nhds)⟩
  | top =>
    refine ⟨max (-K) K, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [(EReal.tendsto_coe_nhds_top_iff.1 h).eventually_ge_atTop K] with n hn
    rw [min_eq_right hn]

/-- The step between two values, moved in time. -/
private def movedStep (l : V × V × ℝ) (r : ℝ) : V :=
  l.1 + smoothTransition (r + l.2.2) • (l.2.1 - l.1)

private theorem contDiff_movedStep :
    ContDiff ℝ ∞ fun q : (V × V × ℝ) × ℝ => movedStep q.1 q.2 := by
  unfold movedStep
  exact (by fun_prop : ContDiff ℝ ∞ fun q : (V × V × ℝ) × ℝ => q.1.1).add
    ((smoothTransition.contDiff.comp (by fun_prop)).smul
      (by fun_prop : ContDiff ℝ ∞ fun q : (V × V × ℝ) × ℝ => q.1.2.1 - q.1.1))

private theorem movedStep_self {t : V} {v r : ℝ} : movedStep (t, t, v) r = t := by
  rw [movedStep, sub_self, smul_zero, add_zero]

private theorem movedStep_clamp {s s' : V} {u K r : ℝ} (hr : |r| ≤ K - 1) :
    movedStep (s, s', max (-K) (min u K)) r = (TimeLine.step s s').toFun (r + u) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  show s + smoothTransition (r + max (-K) (min u K)) • (s' - s) =
    s + smoothTransition (r + u) • (s' - s)
  congr 2
  rcases le_total u (-K) with hu | hu
  · rw [min_eq_left (by linarith), max_eq_left hu, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith)]
  · rcases le_total u K with hu' | hu'
    · rw [min_eq_left hu', max_eq_right hu]
    · rw [min_eq_right hu', max_eq_right (by linarith),
        smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]

variable (P)

/-- **Windows on short steps.**  The steps lead from `s n` to `s' n`, and both tend to `t`.  Flows
of bounded energy on these steps, seen near any times `u n`, have a subsequence which tends to a
trajectory for the data at the time `t`. -/
theorem exists_tendsToPath_of_tendsto [MeasurableSpace Y] [BorelSpace Y] {t : V} {s s' : ℕ → V}
    (hs : Tendsto s atTop (𝓝 t)) (hs' : Tendsto s' atTop (𝓝 t))
    {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, (P.comp (TimeLine.step (s n) (s' n)).contDiff).IsLineFlow
      (fun r _ => (P.form ((TimeLine.step (s n) (s' n)).toFun r), 0)) univ (z n)) {E : ℝ}
    (hE : ∀ n a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0 (timeDeriv 1
      (fun r => P.transfer ((TimeLine.step (s n) (s' n)).toFun r) t (z n r)) r) ^ 2 ≤ E)
    (u : ℕ → ℝ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ w, IsFlowOn (P.isLocalFrameOn t) (P.datum t).field (fun _ _ => (P.form t, 0)) univ w ∧
        TendsToPath (P.frame t) univ (fun n r => gaugeField (P.isLocalFrameOn t) (P.datum t).field
          (g n) (P.transfer ((TimeLine.step (s (φ n)) (s' (φ n))).toFun (r + u (φ n))) t
            (z (φ n) (r + u (φ n))))) w := by
  obtain ⟨ψ, hψ, hv⟩ := exists_tendsto_clamp u
  have hσ (l : V × V × ℝ) : ContDiff ℝ ∞ (movedStep l) :=
    contDiff_movedStep.comp (contDiff_const.prodMk contDiff_id)
  set x : ℕ → ℝ → MonopoleFloer.Field Y := fun n r =>
    P.transfer ((TimeLine.step (s n) (s' n)).toFun (r + u n)) t (z n (r + u n))
  have hx (n) : IsSmoothFamily (x n) := isSmoothFamily_shift (isSmoothFamily_transfer_comp
    (TimeLine.step (s n) (s' n)).contDiff contDiff_const (hz n).1) (u n)
  set l : ℝ → ℕ → V × V × ℝ := fun K n => (s n, s' n, max (-K) (min (u n) K))
  have hl (K : ℝ) : ∃ v, Tendsto (fun n => l K (ψ n)) atTop (𝓝 (t, t, v)) :=
    (hv K).imp fun v hv => (hs.comp hψ.tendsto_atTop).prodMk_nhds
      ((hs'.comp hψ.tendsto_atTop).prodMk_nhds hv)
  set y : ℝ → ℕ → ℝ → MonopoleFloer.Field Y := fun K n r =>
    P.transfer t (movedStep (l K n) r) (x n r) with hyd
  have hy (K n) : IsSmoothFamily (y K n) :=
    isSmoothFamily_transfer_comp contDiff_const (hσ _) (hx n)
  have hyx (K n r) : P.transfer (movedStep (l K n) r) t (y K n r) = x n r := by
    rw [hyd, transfer_transfer, transfer_self]
  have hflow (K n) : (P.comp (hσ (l K n))).IsLineFlow
      (fun r _ => (P.form (movedStep (l K n) r), 0)) (Ioo (1 - K) (K - 1)) (y K n) := by
    have h1 (r) (hr : r ∈ Ioo (1 - K) (K - 1)) :
        movedStep (l K n) r = (TimeLine.step (s n) (s' n)).toFun (r + u n) :=
      movedStep_clamp (abs_le.2 ⟨by linarith [hr.1], hr.2.le⟩)
    have h2 := (hz n).congr_shift (hσ' := hσ (l K n)) (u := u n) (hy K n)
      (J := Ioo (1 - K) (K - 1)) (fun _ _ => mem_univ _) fun r hr => by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with r hr
        refine ⟨h1 r hr, ?_⟩
        rw [hyd]
        show P.transfer t (movedStep (l K n) r) (P.transfer _ t _) = _
        rw [h1 r hr, transfer_transfer, transfer_self]
    refine ⟨h2.1, fun r hr => ?_⟩
    have h3 := h2.2 r hr
    simp only [← h1 r hr] at h3
    exact h3
  have hlim (φ : ℕ → ℕ) (hφ : StrictMono φ) (p : ℝ × Y) :
      (P.datum t).spinc.HasLocalLimit (fun n => (P.datum t).pathEquiv (0, x (ψ (φ n)))) p := by
    obtain ⟨v, hv⟩ := hl (|p.1| + 3)
    have hK : Icc (p.1 - 1) (p.1 + 1) ⊆ Ioo (1 - (|p.1| + 3)) (|p.1| + 3 - 1) := fun r hr =>
      ⟨by linarith [hr.1, neg_abs_le p.1], by linarith [hr.2, le_abs_self p.1]⟩
    have h1 := P.hasLocalLimit_of_isLineFlow t contDiff_movedStep hσ (hv.comp hφ.tendsto_atTop)
      (a := p.1 - 1) (c := p.1 + 1) (b := 0) (fun _ => contMDiff_const)
      (z := fun n => y (|p.1| + 3) (ψ (φ n))) (E := E) (x := p) (fun _ _ _ _ _ => ?_)
      (fun n => hy _ _) (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
      ⟨by linarith, by linarith⟩
    · simp only [Function.comp_apply, hyx] at h1
      exact h1
    · exact tendsto_const_nhds.congr fun _ =>
        (sobolevSize_fun_zero.symm.trans (congrArg _ (sub_self _).symm))
    · simpa using (hflow (|p.1| + 3) (ψ (φ n))).mono hK
    · refine le_of_eq_of_le ?_ (hE (ψ (φ n)) (p.1 - 1 + u (ψ (φ n))) (p.1 + 1 + u (ψ (φ n)))
        (by linarith))
      rw [← intervalIntegral.integral_comp_add_right]
      simp only [Function.comp_apply, hyx, ← timeDeriv_shift]
      rfl
  obtain rfl := BorelSpace.measurable_eq (α := Y)
  obtain ⟨φ, hφ, g, hg, w, hw, h⟩ :=
    (P.datum t).exists_tendsToPath_of_hasLocalLimit (fun n => hx (ψ n)) hlim
  refine ⟨ψ ∘ φ, hψ.comp hφ, g, hg, w, ⟨hw, fun r _ => ?_⟩, h⟩
  obtain ⟨v, hv⟩ := hl (|r| + 3)
  refine timeDeriv_eq_of_equation (P.isSmoothFamily_stretchAlong t contDiff_movedStep hσ)
    (hv.comp hφ.tendsto_atTop) (fun _ => P.stretchAlong_eq_one _ movedStep_self)
      (fun n => hx (ψ (φ n))) (b := fun n r => P.form (movedStep (l (|r| + 3) (ψ (φ n))) r))
        (fun y => ?_) (fun n y => ?_) hg hw (h.mono (subset_univ (Icc (r - 1) (r + 1))))
          ⟨by linarith, by linarith⟩
  · have h1 : Continuous fun l => P.form (movedStep l r) y := P.contMDiff_form.continuous.comp
      ((contDiff_movedStep.continuous.comp (continuous_id.prodMk continuous_const)).prodMk
        continuous_const)
    exact ((h1.tendsto _).comp (hv.comp hφ.tendsto_atTop)).trans_eq (by rw [movedStep_self])
  · have h1 := (hflow (|r| + 3) (ψ (φ n))).equation_eq_zero t (r := r)
      ⟨by linarith [neg_abs_le r], by linarith [le_abs_self r]⟩ y
    simp only [hyx] at h1
    exact h1

end DataPath

end FurtherProofs.MonopoleKnot
