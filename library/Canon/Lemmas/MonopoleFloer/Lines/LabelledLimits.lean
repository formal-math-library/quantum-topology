/-
Limits of trajectories of monopole Floer theory whose ends have labels.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.RigidValue
import Canon.Lemmas.MonopoleFloer.Lines.LabelledFlow
import Canon.Lemmas.MonopoleFloer.Lines.LimitLabels

/-!
# Limits of trajectories with labels

Let perturbations tend to a one-form.  Their trajectories of bounded energy have a limit, up to
gauge transformations.  Each of these shifts the degrees of all labels by one number, and up to such
shifts the labels of the limit lie between those of the trajectories.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.exists_isLabelledFlow`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped Topology

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ}
  {b : ℝ → ℝ} {a η E : ℝ}

/-- A gauge transformation shifts the degrees of all labels by one number. -/
private theorem IsClusterLabelling.exists_gaugeField_mem (h : D.IsClusterLabelling lab w κ b a η E)
    {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) : ∃ d : ℤ, ∀ m, ∀ x ∈ lab m, IsSmoothField x →
      gaugeField D.isLocalFrameOn D.field g x ∈ lab ⟨m.label, m.degree + d⟩ := by
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have hs {x} (hx : IsSmoothField x) := isSmoothField_gaugeField
    (SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field D.field_ne_zero)
    hg hx
  have hd {x} (hx : IsSmoothField x) : ∃ k, D.HasDegree x k :=
    exists_hasFlow (zeroPart_mem_symmOps hx)
  obtain ⟨k, hk⟩ := hd h0
  obtain ⟨l, hl⟩ := hd (hs h0)
  refine ⟨l - k, fun m x hx hx' => ?_⟩
  obtain ⟨k', hk'⟩ := hd hx'
  obtain ⟨l', hl'⟩ := hd (hs hx')
  have h1 := (hk'.sub_eq_flow hk hx' h0).trans ((flow_gaugeField_gaugeField hg hx' h0).symm.trans
    (hl'.sub_eq_flow hl (hs hx') (hs h0)).symm)
  have h2 : m.degree + (l - k) = m.degree + l' - k' := by linarith
  exact h2 ▸ h.gaugeField_mem hg hx hx' hk' hl'

/-- **Limits of trajectories with labels.**  The labels of the limit lie between those of the
trajectories, up to shifts of the degrees. -/
theorem IsClusterLabelling.exists_isLabelledFlow (h : D.IsClusterLabelling lab w κ b a η E) {t : ℝ}
    (ht : t ∈ Icc 0 1) {q} (hq : D.TendsToForm q (w t)) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {l m : ℕ → GradedLabel A} {z : ℕ → ℝ → MonopoleFloer.Field D.Slice}
    (hz : ∀ n, D.IsLabelledFlow lab (q (φ n)) E (l n) (m n) (z n)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ (g : ℕ → D.Slice → ℂ) (l' m' : GradedLabel A)
      (v : ℝ → MonopoleFloer.Field D.Slice), (∀ n, g n ∈ gaugeGroup D.Slice) ∧
      D.IsLabelledFlow lab (fun _ => (w t, 0)) E l' m' v ∧
      TendsToPath D.frame univ
        (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z (ψ n) t)) v ∧
      ∀ n, ∃ d : ℤ, l' ≤ ⟨(l (ψ n)).label, (l (ψ n)).degree + d⟩ ∧
        ⟨(m (ψ n)).label, (m (ψ n)).degree + d⟩ ≤ m' := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hw := h.isTame t
  have hk := h.keepsLabels ht (fun _ => 1) 0
  -- the perturbations form a family and converge
  obtain ⟨F, _, _, _, Q, ε, hε, hqQ⟩ := hq
  have h1 : IsTameFamily D.isLocalFrameOn D.field ⊤ fun n _ => q n := by
    rw [funext fun n => funext fun _ => funext (hqQ n)]
    exact (isTameFamily_const D.isLocalFrameOn hu hu0 hw).add hu hu0 (Q.isTameFamily hu hu0 hε)
  have h2 (x : MonopoleFloer.Field D.Slice) (hx : IsSmoothField x) :
      Tendsto (fun n => fieldNorm D.frame 0 (q n x - (w t, 0))) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
    have h1 := (hε.norm.const_mul C).mul_const (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1)
    rw [norm_zero, mul_zero, zero_mul] at h1
    refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun n => ?_) h1
    rw [hqQ, add_sub_cancel_left]
    exact hC _ x hx
  obtain ⟨ψ, hψ, g, hg, v, hv, hzv⟩ := (h1.comp hφ).exists_subseq_isFlowOn_univ hu hu0
    (fun w' hw' => (isTameFamily_const D.isLocalFrameOn hu hu0 (m := 0) hw).smooth 0 w' hw')
    (fun _ x hx => (h2 x hx).comp hφ) (fun n => (hz n).isFlowOn)
    (.of_forall fun n => (hz n).integral_le)
  -- the gauge transforms have labels, too
  choose d hd using fun n => h.exists_gaugeField_mem (hg n)
  have h3 (n : ℕ) : D.IsLabelledFlow lab (q (φ (ψ n))) E
      ⟨(l (ψ n)).label, (l (ψ n)).degree + d n⟩ ⟨(m (ψ n)).label, (m (ψ n)).degree + d n⟩
      fun s => gaugeField D.isLocalFrameOn D.field (g n) (z (ψ n) s) := by
    have h3 := isSmoothField_slice (hz (ψ n)).isFlowOn.1
    refine ⟨(hz _).isFlowOn.gaugeField hu hu0 (hg n) fun s _ x hx =>
      h1.apply_gaugeField _ s _ (hg n) x hx, fun a b hab => ?_,
        (hz _).eventually_atBot.mono fun s hs => hd n _ _ hs (h3 s),
        (hz _).eventually_atTop.mono fun s hs => hd n _ _ hs (h3 s)⟩
    simpa only [timeDeriv_gaugeField D.isLocalFrameOn (g n) (hz (ψ n)).isFlowOn.1,
      fieldNorm_zero_turnField hu0 (hg n)] using (hz (ψ n)).integral_le a b hab
  have h4 (a b : ℝ) (hab : a ≤ b) :
      ∫ s in a..b, fieldNorm D.frame 0 (timeDeriv 1 v s) ^ 2 ≤ E := by
    refine (intervalIntegral.integral_mono_interval (sub_one_lt a).le hab le_rfl
      (ae_of_all _ fun _ => sq_nonneg _) (((continuous_fieldNorm_family D.isLocalFrameOn
        (MonopoleFloer.isSmoothFamily_timeDeriv hv.1 1) 0).pow 2).intervalIntegrable _ _)).trans ?_
    exact le_of_tendsto' (hzv.tendsto_energy D.isLocalFrameOn (fun n => (h3 n).isFlowOn.1) hv.1
      (mem_univ (a - 1)) (mem_univ b) (by linarith)) fun n => (h3 n).integral_le _ _ (by linarith)
  have hφψ := hφ.comp hψ.tendsto_atTop
  obtain ⟨l', hl', hl⟩ := hk.exists_eventually_atBot hu hu0 (h1.comp hφψ) hw
    (fun x hx => (h2 x hx).comp hφψ) h.isLabelling hv.1 hzv (T := 0)
    (fun n => (h3 n).isFlowOn.mono (subset_univ _)) (fun n a b hab _ => (h3 n).integral_le a b hab)
    fun n => (h3 n).eventually_atBot
  obtain ⟨m', -, hm'⟩ := hk.exists_le (isBlend_const (fun _ => (w t, 0)) le_rfl) hv h4 hl'
  have hm := hk.eventually_le_of_atTop hu hu0 (h1.comp hφψ) hw
    (fun x hx => (h2 x hx).comp hφψ) h.isLabelling hv.1 hzv (T := 0)
    (fun n => (h3 n).isFlowOn.mono (subset_univ _)) (fun n a b hab _ => (h3 n).integral_le a b hab)
    (fun n => (h3 n).eventually_atTop) hm'
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.and hm)
  exact ⟨fun n => ψ (n + N), hψ.comp (strictMono_id.add_const N), fun n => g (n + N), l', m', v,
    fun n => hg _, ⟨hv, h4, hl', hm'⟩, hzv.comp (tendsto_add_atTop_nat N),
    fun n => ⟨d _, hN _ (Nat.le_add_left _ _)⟩⟩

end FurtherProofs.MonopoleKnot.SliceDatum
