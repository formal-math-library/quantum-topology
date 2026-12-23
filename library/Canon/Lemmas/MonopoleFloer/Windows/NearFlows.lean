/-
Flows on short steps near one monopole.
-/
import Canon.Lemmas.MonopoleFloer.Lines.MovedLabels
import Canon.Lemmas.MonopoleFloer.Lines.NearStepLimits
import Canon.Lemmas.MonopoleFloer.Lines.StepWindows
import Canon.Lemmas.MonopoleFloer.Windows.StepTerms
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.IsolatedPairs

/-!
# Flows on short steps near one monopole

Let a step be so short that the metric and the one-form stay near those at one time.  We consider
flows on this step, for perturbations near the one-forms.  Let `x` be a nondegenerate monopole at
this time.  If a flow has little energy and is near `x` at one time, then it is near `x` at all
times.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_eventually_near`: such flows.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Frame

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- If the path `z` is near `x` at the time zero, then it is near `x` in all norms up to the order
`k` over the interval `[-1, 2]`. -/
private def StaysNear (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (x : Y) → TangentSpace (𝓡 3) x) (x : MonopoleFloer.Field Y) (k : ℕ) (ρ ε : ℝ)
    (z : ℝ → MonopoleFloer.Field Y) : Prop :=
  IsNearPair he u 0 ρ (z 0) x → ∃ g ∈ gaugeGroup Y, ∀ r ∈ Icc (-1 : ℝ) 2,
    fieldNorm e k (gaugeField he u g (z r) - x) ≤ ε

variable [CompactSpace Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x}

/-- A trajectory without energy rests at a stationary pair. -/
private theorem exists_isStationary_eq {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {v : ℝ → MonopoleFloer.Field Y} (hv : IsFlowOn he u (fun _ => q) univ v)
    (h : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 v t) ^ 2 ≤ 0) :
    ∃ x, IsStationary he u q x ∧ v = fun _ => x := by
  have hvs := isSmoothField_slice hv.1
  have h1 (t : ℝ) : v t = v 0 :=
    eq_of_fieldNorm_sub_le_zero he (hvs t) (hvs 0) ((fieldNorm_sub_le_sqrt he hv.1
      (h (-|t|) |t| (by linarith [abs_nonneg t])) ⟨by linarith [abs_nonneg t], abs_nonneg t⟩
      ⟨neg_abs_le t, le_abs_self t⟩).trans_eq (by simp))
  refine ⟨v 0, ⟨hvs 0, ?_⟩, funext h1⟩
  have h2 := hv.2 0 (mem_univ 0)
  have h3 : timeDeriv 1 v 0 = 0 := by
    rw [funext h1, timeDeriv_one]
    exact Prod.ext (funext fun y => deriv_const _ _) (funext fun y => deriv_const _ _)
  exact neg_eq_zero.1 (h2.symm.trans h3)

variable [T2Space Y] (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
  {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, IsSmoothFamily (z n)) {g : ℕ → Y → ℂ}
  (hg : ∀ n, g n ∈ gaugeGroup Y) {v : ℝ → MonopoleFloer.Field Y} (hv : IsSmoothFamily v)
  (h : TendsToPath e univ (fun n t => gaugeField he u (g n) (z n t)) v)

include hu hu0 hz hg hv h

/-- The energy of limits. -/
private theorem energy_le {E : ℕ → ℝ} {E₀ : ℝ}
    (hE : ∀ n a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E n)
    (hE₀ : Tendsto E atTop (𝓝 E₀)) (a b : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 v t) ^ 2 ≤ E₀ := by
  refine (intervalIntegral.integral_mono_interval le_rfl hab (le_add_of_nonneg_right zero_le_one)
    (ae_of_all _ fun _ => sq_nonneg _) (((continuous_fieldNorm_family he
      (MonopoleFloer.isSmoothFamily_timeDeriv hv 1) 0).pow 2).intervalIntegrable _ _)).trans ?_
  refine le_of_tendsto_of_tendsto' (TendsToPath.tendsto_energy_of_gaugeField he hu hu0 hg
    (τ := fun _ => 0) (by simpa only [zero_add] using h) hz hv (mem_univ a) (mem_univ (b + 1))
      (by linarith)) hE₀ fun n => ?_
  simpa only [zero_add] using hE n a (b + 1) (by linarith)

/-- If the limit stays near `x`, then late members of the sequence do so. -/
private theorem StaysNear.eventually {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {k : ℕ}
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (hvx : StaysNear he u x k (2 * ρ) (ε / 2) v) :
    ∀ᶠ n in atTop, StaysNear he u x k ρ ε (z n) := by
  have hG {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {w : ℝ → MonopoleFloer.Field Y}
      (hw : IsSmoothFamily w) : IsSmoothFamily fun t => gaugeField he u g (w t) :=
    isSmoothFamily_gaugeField he hu hu0 hw (G := fun _ => g) (hg.1.comp contMDiff_snd) fun _ => hg.2
  by_cases hv0 : IsNearPair he u 0 (2 * ρ) (v 0) x
  · obtain ⟨l, hl, h1⟩ := hvx hv0
    have h2 := tendsToPath_gaugeField (he := he) hu hu0 (fun _ => hl) hl
      (fun _ => isSupClose_refl _ _) (fun n => hG (hg n) (hz n)) hv h
    filter_upwards [h2.eventually_fieldNorm_le he (fun n => hG hl (hG (hg n) (hz n))) (hG hl hv)
      (mem_univ (-1)) (mem_univ 2) (by norm_num) k (half_pos hε)] with n h3 _
    refine ⟨_, mul_mem_gaugeGroup (hg n) hl, fun r hr => ?_⟩
    rw [← gaugeField_gaugeField hu0 hl (hg n)]
    exact (fieldNorm_sub_le he (isSmoothField_slice (hG hl (hG (hg n) (hz n))) r)
      (isSmoothField_slice (hG hl hv) r) hx k).trans
        ((add_le_add (h3 r hr) (h1 r hr)).trans_eq (add_halves ε))
  · filter_upwards [h.eventually_fieldNorm_le he (fun n => hG (hg n) (hz n)) hv (mem_univ 0)
      (mem_univ 1) (by norm_num) 0 hρ] with n h1 h2
    exact (hv0 ((IsNearPair.trans hu hu0 ⟨_, hg n, h1 0 ⟨le_rfl, zero_le_one⟩⟩ h2
      (isSmoothField_slice (hz n) 0) (isSmoothField_slice hv 0) hx).mono le_rfl (by linarith))).elim

end Frame

/-- Perturbations which tend to a one-form along a subsequence. -/
private theorem tendsToForm_comp {D : SliceDatum} {q w} (h : D.TendsToForm q w) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) : D.TendsToForm (fun n => q (φ n)) w := by
  obtain ⟨E, _, _, _, Q, ε, hε, h⟩ := h
  exact ⟨E, _, _, ‹_›, Q, _, hε.comp hφ, fun n => h _⟩

/-- The energy at other times. -/
private theorem energy_shift_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {z : ℝ → MonopoleFloer.Field Y}
    {E : ℝ} (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 z t) ^ 2 ≤ E) (s : ℝ)
    (a b : ℝ) (hab : a ≤ b) :
    ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (fun t => z (t + s)) t) ^ 2 ≤ E := by
  simp only [timeDeriv_shift]
  rw [intervalIntegral.integral_comp_add_right (fun t => fieldNorm e 0 (timeDeriv 1 z t) ^ 2)]
  exact hE _ _ (by linarith)

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V) (t : V)

/-- Trajectories for one time are monopoles on the constant step. -/
private theorem isLineFlow_step {s : V} {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsFlowOn (P.isLocalFrameOn s) (P.datum s).field (fun _ _ => (P.form s, 0)) univ z) :
    (P.comp (TimeLine.step s s).contDiff).IsLineFlow
      (fun r _ => (P.form ((TimeLine.step s s).toFun r), 0)) univ z := by
  have h0 : (TimeLine.step s s).toFun = fun _ => s := funext fun r => by simp [TimeLine.step]
  generalize_proofs hσ
  generalize (TimeLine.step s s).toFun = σ at *
  subst h0
  refine ⟨hz.1, fun r _ => ?_⟩
  have h1 : (P.comp hσ).rate r = 0 := by
    ext y i j
    exact deriv_const r (frameMatrix (P.isLocalFrameOn s) (P.frame s) y i j)
  have h2 : (fun r' => (P.comp hσ).transfer r' r (z r')) = z :=
    funext fun r' => transfer_self (P := P) (t := s)
  rw [h1, h2]
  simp only [Pi.zero_apply, map_zero, zero_mul]
  exact (hz.2 r trivial).trans (zero_sub _).symm

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The energy of a path on a moving cylinder in the frame of the time `t` is at most `E`. -/
private def HasEnergy (σ : ℝ → V) (z : ℝ → MonopoleFloer.Field Y) (E : ℝ) : Prop :=
  ∀ a b, a ≤ b →
    ∫ r in a..b, fieldNorm (P.frame t) 0 (timeDeriv 1 (fun r => P.transfer (σ r) t (z r)) r) ^ 2 ≤ E

/-- The path in the frame of the time `t`, seen from the time `u`, stays near `x`. -/
private abbrev StaysNear (σ : ℝ → V) (x : MonopoleFloer.Field Y) (k : ℕ) (ρ ε : ℝ)
    (z : ℝ → MonopoleFloer.Field Y) (u : ℝ) : Prop :=
  MonopoleKnot.StaysNear (P.isLocalFrameOn t) (P.datum t).field x k ρ ε
    fun r => P.transfer (σ (r + u)) t (z (r + u))

section Near

variable {P t} {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) {k : ℕ} {ρ ε : ℝ} (hρ : 0 < ρ)
  (hε : 0 < ε)

include hx hρ hε

/-- Flows for the one-forms of the path. -/
private theorem exists_forall_staysNear
    (h0 : ∀ y, IsStationary (P.isLocalFrameOn t) (P.datum t).field (fun _ => (P.form t, 0)) y →
      IsNearPair (P.isLocalFrameOn t) (P.datum t).field 0 (2 * ρ) y x →
        ∃ g ∈ gaugeGroup Y, gaugeField (P.isLocalFrameOn t) (P.datum t).field g y = x) :
    ∃ δ > 0, ∀ s s', ‖s - t‖ ≤ δ → ‖s' - t‖ ≤ δ → ∀ z,
      (P.comp (TimeLine.step s s').contDiff).IsLineFlow
        (fun r _ => (P.form ((TimeLine.step s s').toFun r), 0)) univ z →
      P.HasEnergy t (TimeLine.step s s').toFun z δ →
      ∀ u, P.StaysNear t (TimeLine.step s s').toFun x k ρ ε z u := by
  by_contra! h
  have hδ0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose s s' hs hs' z hz hE u hu using fun n : ℕ => h (1 / (n + 1)) Nat.one_div_pos_of_nat
  have ht {s : ℕ → V} (hs : ∀ n : ℕ, ‖s n - t‖ ≤ 1 / (n + 1)) : Tendsto s atTop (𝓝 t) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hs hδ0)
  obtain ⟨φ, hφ, g, hg, v, hv, hlim⟩ := P.exists_tendsToPath_of_tendsto (ht hs) (ht hs') hz (E := 1)
    (fun n a b hab => (hE n a b hab).trans (by
      rw [div_le_one (by positivity)]
      exact le_add_of_nonneg_left n.cast_nonneg)) u
  have hZ (n : ℕ) : IsSmoothFamily fun r =>
      P.transfer ((TimeLine.step (s n) (s' n)).toFun (r + u n)) t (z n (r + u n)) :=
    isSmoothFamily_shift (isSmoothFamily_transfer_comp (TimeLine.step (s n) (s' n)).contDiff
      contDiff_const (hz n).1) (u n)
  have hE' := energy_le (Y := Y) (he := P.isLocalFrameOn t) (P.datum t).contMDiff_field
    (P.datum t).field_ne_zero (fun n => hZ (φ n)) hg hv.1 hlim
      (fun n => energy_shift_le (hE (φ n)) (u (φ n))) (hδ0.comp hφ.tendsto_atTop)
  obtain ⟨y, hy, rfl⟩ := exists_isStationary_eq (Y := Y) (he := P.isLocalFrameOn t) hv hE'
  obtain ⟨n, hn⟩ := (StaysNear.eventually (Y := Y) (he := P.isLocalFrameOn t) (k := k)
    (P.datum t).contMDiff_field (P.datum t).field_ne_zero (fun n => hZ (φ n)) hg hv.1 hlim hx hρ hε
      fun hyx => by
        obtain ⟨g, hg, h1⟩ := h0 y hy hyx
        exact ⟨g, hg, fun r _ => by
          rw [h1, sub_self, fieldNorm_zero_right]
          exact (half_pos hε).le⟩).exists
  exact hu _ hn

/-- Flows near times long before or after a step. -/
private theorem exists_staysNear_of_rest {δ : ℝ} (h1 : ∀ s s', ‖s - t‖ ≤ δ → ‖s' - t‖ ≤ δ → ∀ z,
      (P.comp (TimeLine.step s s').contDiff).IsLineFlow
        (fun r _ => (P.form ((TimeLine.step s s').toFun r), 0)) univ z →
      P.HasEnergy t (TimeLine.step s s').toFun z δ →
      ∀ u, P.StaysNear t (TimeLine.step s s').toFun x k (2 * ρ) (ε / 2) z u) {s₀ : V}
    (hs₀ : ‖s₀ - t‖ ≤ δ) {q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : (P.datum s₀).TendsToForm q (P.form s₀)) {σ : ℝ → V}
    (hσ : ContDiff ℝ ∞ σ) {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, (P.comp hσ).IsLineFlow (p n) univ (z n))
    (hE : ∀ n, P.HasEnergy t σ (z n) δ) {u : ℕ → ℝ}
    (h : ∀ T T' : ℝ, ∀ᶠ n in atTop, ∀ r ∈ Icc T T',
      (σ =ᶠ[𝓝 (r + u n)] fun _ => s₀) ∧ p n (r + u n) = q n) :
    ∃ n, P.StaysNear t σ x k ρ ε (z n) (u n) := by
  have hM := BorelSpace.measurable_eq (α := Y)
  subst hM
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hu := (P.datum t).contMDiff_field
  have hu0 := (P.datum t).field_ne_zero
  obtain ⟨C, hC⟩ := P.exists_fieldNorm_le_transfer s₀ t
  have hy (s : V) (n : ℕ) : IsSmoothFamily fun r => P.transfer (σ (r + u n)) s (z n (r + u n)) :=
    isSmoothFamily_shift (isSmoothFamily_transfer_comp hσ contDiff_const (hz n).1) (u n)
  have hyt (n : ℕ) : (fun r => P.transfer s₀ t (P.transfer (σ (r + u n)) s₀ (z n (r + u n)))) =
      fun r => P.transfer (σ (r + u n)) t (z n (r + u n)) := funext fun r => transfer_transfer
  -- the pairs at the time of the rest are trajectories with bounded energy
  have h2 (T T' : ℝ) (hT : T ≤ T') : ∀ᶠ n in atTop, IsFlowOn (P.isLocalFrameOn s₀)
      (P.datum s₀).field (fun _ => q n) (Icc T T')
        (fun r => P.transfer (σ (r + u n)) s₀ (z n (r + u n))) ∧
        ∫ r in T..T', fieldNorm (P.frame s₀) 0 (timeDeriv 1
          (fun r => P.transfer (σ (r + u n)) s₀ (z n (r + u n))) r) ^ 2 ≤ C ^ 2 * δ := by
    filter_upwards [h T T'] with n hn
    refine ⟨?_, ?_⟩
    · have h3 := (((hz n).mono (subset_univ ((fun r => r - u n) ⁻¹' Icc T T'))).isFlowOn_transfer
        (s := s₀) fun r hr => by
          obtain ⟨h3, -⟩ := hn (r - u n) hr
          rw [sub_add_cancel] at h3
          exact ⟨h3.self_of_nhds, h3.deriv_eq.trans (deriv_const r s₀)⟩).shift (u n)
      exact ⟨h3.1, fun r hr => (h3.2 r (by simpa using hr)).trans (congrArg (fun p =>
        -MonopoleFloer.gradient (P.isLocalFrameOn s₀) (P.datum s₀).field p
          (P.transfer (σ (r + u n)) s₀ (z n (r + u n)))) (hn r hr).2)⟩
    · have hc {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) (s : V) :=
        (continuous_fieldNorm_family (P.isLocalFrameOn s)
          (MonopoleFloer.isSmoothFamily_timeDeriv hw 1) 0).pow 2
      have h3 (r : ℝ) : fieldNorm (P.frame s₀) 0 (timeDeriv 1
          (fun r => P.transfer (σ (r + u n)) s₀ (z n (r + u n))) r) ^ 2 ≤ C ^ 2 *
            fieldNorm (P.frame t) 0 (timeDeriv 1
              (fun r => P.transfer (σ (r + u n)) t (z n (r + u n))) r) ^ 2 := by
        rw [← hyt, timeDeriv_transfer (hy s₀ n), ← mul_pow]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hC _ (isSmoothField_slice
          (MonopoleFloer.isSmoothFamily_timeDeriv (hy s₀ n) 1) r)) 2
      refine (intervalIntegral.integral_mono_on hT ((hc (hy s₀ n) s₀).intervalIntegrable _ _)
        (((hc (hy t n) t).const_mul (C ^ 2)).intervalIntegrable _ _) fun r _ => h3 r).trans ?_
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (energy_shift_le (hE n) (u n) T T' hT) (sq_nonneg C)
  have h3 : IsTameFamily (P.isLocalFrameOn s₀) (P.datum s₀).field ⊤ (fun n _ => q n) ∧
      ∀ x, IsSmoothField x → Tendsto (fun n => fieldNorm (P.frame s₀) 0 (q n x - (P.form s₀, 0)))
        atTop (𝓝 0) := hq.isTameFamily (P.isTame s₀)
  obtain ⟨φ, hφ, g, hg, w, hw, hlim⟩ := h3.1.exists_subseq_isFlowOn (Y := Y)
    (he := P.isLocalFrameOn s₀) (P.datum s₀).contMDiff_field (P.datum s₀).field_ne_zero
    (q := fun _ _ => (P.form s₀, 0)) (fun _ _ => ⟨(P.isSmoothField_form s₀).1.comp contMDiff_snd,
      contMDiff_const⟩) (fun _ => h3.2) (hy s₀) h2
  -- the limit at the time `t`
  have h4 : TendsToPath (P.frame t) univ (fun n r => gaugeField (P.isLocalFrameOn t)
      (P.datum t).field (g n) (P.transfer (σ (r + u (φ n))) t (z (φ n) (r + u (φ n)))))
        fun r => P.transfer s₀ t (w r) := by
    intro a _ b _
    have h5 := (hlim.mono (subset_univ (Icc (min a b - 1) (max a b + 1)))).transfer (P := P)
      (fun n => isSmoothFamily_gaugeField (P.isLocalFrameOn s₀) (P.datum s₀).contMDiff_field
        (P.datum s₀).field_ne_zero (hy s₀ (φ n)) (G := fun _ => g n) ((hg n).1.comp contMDiff_snd)
          fun _ => (hg n).2) hw.1 t (c := min a b) (d := max a b) (by linarith) (by linarith)
    simp only [transfer_gaugeField, transfer_transfer] at h5
    exact h5 a ⟨min_le_left _ _, le_max_left _ _⟩ b ⟨min_le_right _ _, le_max_right _ _⟩
  have hw' := isSmoothFamily_transfer (P := P) hw.1 s₀ t
  have h5 := energy_le (Y := Y) (he := P.isLocalFrameOn t) hu hu0 (fun n => hy t (φ n)) hg hw' h4
    (fun n => energy_shift_le (hE (φ n)) (u (φ n))) tendsto_const_nhds
  have h6 : (TimeLine.step s₀ s₀).toFun = fun _ => s₀ := funext fun r => by simp [TimeLine.step]
  have h7 := h1 s₀ s₀ hs₀ hs₀ w (P.isLineFlow_step hw) (by rwa [h6]) 0
  simp only [StaysNear, h6, add_zero] at h7
  obtain ⟨n, hn⟩ := (StaysNear.eventually (Y := Y) (he := P.isLocalFrameOn t) hu hu0
    (fun n => hy t (φ n)) hg hw' h4 hx hρ hε h7).exists
  exact ⟨_, hn⟩

/-- Flows for perturbations near the one-forms. -/
private theorem exists_forall_eventually_staysNear
    (h0 : ∀ y, IsStationary (P.isLocalFrameOn t) (P.datum t).field (fun _ => (P.form t, 0)) y →
      IsNearPair (P.isLocalFrameOn t) (P.datum t).field 0 (2 * (2 * ρ)) y x →
        ∃ g ∈ gaugeGroup Y, gaugeField (P.isLocalFrameOn t) (P.datum t).field g y = x) :
    ∃ δ > 0, ∀ {s s'}, ‖s - t‖ ≤ δ → ‖s' - t‖ ≤ δ → ∀ {q q'},
      (P.datum s).TendsToForm q (P.form s) → (P.datum s').TendsToForm q' (P.form s') →
      ∀ᶠ n in atTop, ∃ η > 0, ∀ b, IsSmallForm (P.frame t) η ![-1, 0] b → ∀ z,
        (P.comp (TimeLine.step s s').contDiff).IsLineFlow
          (P.stepPerturbation s s' (q n) (q' n) b) univ z →
        P.HasEnergy t (TimeLine.step s s').toFun z δ →
        ∀ u, P.StaysNear t (TimeLine.step s s').toFun x k ρ ε z u := by
  obtain ⟨δ, hδ, h1⟩ := exists_forall_staysNear (P := P) hx (k := k) (mul_pos two_pos hρ)
    (half_pos hε) h0
  refine ⟨δ, hδ, fun {s s'} hs hs' {q q'} hq hq' => ?_⟩
  by_contra H
  obtain ⟨φ, hφ, H⟩ := extraction_of_frequently_atTop (not_eventually.1 H)
  push Not at H
  choose b hb z hz hE u hu using fun n : ℕ => H n (1 / (n + 1)) Nat.one_div_pos_of_nat
  obtain ⟨v, -, ψ, hψ, hlim⟩ := isCompact_univ.tendsto_subseq fun n => mem_univ (u n : EReal)
  have hφψ := (hφ.comp hψ).tendsto_atTop
  induction v using EReal.rec with
  | bot =>
    obtain ⟨n, hn⟩ := exists_staysNear_of_rest hx hρ hε h1 hs (tendsToForm_comp hq hφψ)
      (TimeLine.step s s').contDiff (fun n => hz (ψ n)) (fun n => hE (ψ n)) (u := fun n => u (ψ n))
      fun T T' => by
        filter_upwards [(EReal.tendsto_coe_nhds_bot_iff.1 hlim).eventually_le_atBot (-23 - T')]
          with n hn r hr
        have h2 : u (ψ n) ≤ -23 - T' := hn
        exact ⟨(gt_mem_nhds (show r + u (ψ n) < -1 by linarith [hr.2])).mono fun τ hτ =>
          TimeLine.eq_left _ τ hτ, stepPerturbation_of_le (hb (ψ n)) (by linarith [hr.2])⟩
    exact hu _ hn
  | top =>
    obtain ⟨n, hn⟩ := exists_staysNear_of_rest hx hρ hε h1 hs' (tendsToForm_comp hq' hφψ)
      (TimeLine.step s s').contDiff (fun n => hz (ψ n)) (fun n => hE (ψ n)) (u := fun n => u (ψ n))
      fun T T' => by
        filter_upwards [(EReal.tendsto_coe_nhds_top_iff.1 hlim).eventually_ge_atTop (23 - T)]
          with n hn r hr
        have h2 : 23 - T ≤ u (ψ n) := hn
        exact ⟨(lt_mem_nhds (show 1 < r + u (ψ n) by linarith [hr.1])).mono fun τ hτ =>
          TimeLine.eq_right _ τ hτ, stepPerturbation_of_ge (hb (ψ n)) (by linarith [hr.1])⟩
    exact hu _ hn
  | coe v =>
    have hu' := (P.datum t).contMDiff_field
    have hu0 := (P.datum t).field_ne_zero
    have hy {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
        IsSmoothFamily fun r => P.transfer ((TimeLine.step s s').toFun r) t (z r) :=
      isSmoothFamily_transfer_comp (TimeLine.step s s').contDiff contDiff_const hz
    obtain ⟨χ, hχ, g, hg, w, hw, h2⟩ := P.exists_tendsToPath_of_near t (tendsToForm_comp hq hφψ)
      (tendsToForm_comp hq' hφψ) (ε := fun n => 1 / (ψ n + 1)) (tendsto_nhdsWithin_iff.2
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop,
          .of_forall fun n => mem_Ioi.2 Nat.one_div_pos_of_nat⟩) (fun n => hb (ψ n))
            (fun n => hz (ψ n)) fun n => hE (ψ n)
    have h3 := h1 s s' hs hs' w hw (energy_le (Y := Y) (he := P.isLocalFrameOn t) hu' hu0
      (fun n => hy (hz (ψ (χ n))).1) hg (hy hw.1) h2 (fun n => hE (ψ (χ n))) tendsto_const_nhds) v
    have h4 := h2.shift_of_tendsto (P.isLocalFrameOn t) (fun n => isSmoothFamily_gaugeField
      (P.isLocalFrameOn t) hu' hu0 (hy (hz (ψ (χ n))).1) (G := fun _ => g n)
        ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2) (hy hw.1)
          ((EReal.tendsto_coe.1 hlim).comp hχ.tendsto_atTop)
    obtain ⟨n, hn⟩ := (StaysNear.eventually (Y := Y) (he := P.isLocalFrameOn t) hu' hu0
      (fun n => isSmoothFamily_shift (hy (hz (ψ (χ n))).1) (u (ψ (χ n)))) hg
        (isSmoothFamily_shift (hy hw.1) v) h4 hx hρ hε h3).exists
    exact hu _ hn

end Near

/-- **Flows with little energy on short steps** stay near a nondegenerate monopole if they are near
it at one time. -/
theorem exists_forall_eventually_near {x : MonopoleFloer.Field Y}
    (hx : (P.datum t).IsNondegenerate x) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ {s s'}, ‖s - t‖ ≤ δ → ‖s' - t‖ ≤ δ → ∀ {q q'},
      (P.datum s).TendsToForm q (P.form s) → (P.datum s').TendsToForm q' (P.form s') →
      ∀ᶠ n in atTop, ∃ η > 0, ∀ {b}, IsSmallForm (P.frame t) η ![-1, 0] b → ∀ {z},
        (P.comp (TimeLine.step s s').contDiff).IsLineFlow
          (P.stepPerturbation s s' (q n) (q' n) b) univ z →
        (∀ a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0 (timeDeriv 1
          (fun r => P.transfer ((TimeLine.step s s').toFun r) t (z r)) r) ^ 2 ≤ δ) →
        (∃ r, IsNearPair (P.isLocalFrameOn t) (P.datum t).field 0 δ
          (P.transfer ((TimeLine.step s s').toFun r) t (z r)) x) →
        ∀ τ : ℝ, ∃ h ∈ gaugeGroup Y, ∀ r ∈ Icc (τ - 1) (τ + 2), fieldNorm (P.frame t) k
          (gaugeField (P.isLocalFrameOn t) (P.datum t).field h
            (P.transfer ((TimeLine.step s s').toFun r) t (z r)) - x) ≤ ε := by
  have hM := BorelSpace.measurable_eq (α := Y)
  subst hM
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨ρ, hρ, h0⟩ := hx.isMorseAt.exists_forall_isNearPair (P.datum t).contMDiff_field
    (P.datum t).field_ne_zero (P.datum t).isTame hx.1.smooth
  obtain ⟨δ, hδ, h1⟩ := exists_forall_eventually_staysNear (P := P) (t := t) hx.1.smooth (k := k)
    (ρ := ρ / 4) (by positivity) (lt_min hε (by positivity : 0 < ρ / 4)) fun y hy hyx =>
      h0 y hy (hyx.mono le_rfl (by linarith))
  refine ⟨min δ (ρ / 4), lt_min hδ (by positivity), fun {s s'} hs hs' {q q'} hq hq' => ?_⟩
  filter_upwards [h1 (hs.trans (min_le_left _ _)) (hs'.trans (min_le_left _ _)) hq hq']
    with n ⟨η, hη, h2⟩
  refine ⟨η, hη, fun {b} hb {z} hz hE ⟨r₀, hr₀⟩ => ?_⟩
  -- near `x` at one time means near `x` at all times
  have h3 (u : ℝ) := h2 b hb z hz (fun a b hab => (hE a b hab).trans (min_le_left _ _)) u
  simp only [StaysNear, MonopoleKnot.StaysNear, zero_add] at h3
  have h4 (n : ℕ) {r : ℝ} (hr : r ∈ Icc (-1) 1) : IsNearPair (P.isLocalFrameOn t)
      (P.datum t).field 0 (ρ / 4)
        (P.transfer ((TimeLine.step s s').toFun (r₀ + n * r)) t (z (r₀ + n * r))) x := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, add_zero]
      exact hr₀.mono le_rfl (min_le_right _ _)
    | succ n ih =>
      obtain ⟨g, hg, h4⟩ := h3 _ ih
      rw [show r₀ + (n + 1 : ℕ) * r = r + (r₀ + n * r) by push_cast; ring]
      exact ⟨g, hg, (fieldNorm_mono (Nat.zero_le k) _).trans
        ((h4 r ⟨hr.1, by linarith [hr.2]⟩).trans (min_le_right _ _))⟩
  intro τ
  obtain ⟨n, hn⟩ := exists_nat_gt |τ - r₀|
  have hn0 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  obtain ⟨g, hg, h5⟩ := h3 τ (by
    have h5 := h4 n (r := (τ - r₀) / n) (abs_le.1 (by
      rw [abs_div, abs_of_pos hn0]
      exact div_le_one_of_le₀ hn.le hn0.le))
    rwa [mul_div_cancel₀ _ hn0.ne', add_sub_cancel] at h5)
  refine ⟨g, hg, fun r hr => ?_⟩
  have h6 := h5 (r - τ) ⟨by linarith [hr.1], by linarith [hr.2]⟩
  rw [sub_add_cancel] at h6
  exact h6.trans (min_le_left _ _)

end DataPath

end FurtherProofs.MonopoleKnot
