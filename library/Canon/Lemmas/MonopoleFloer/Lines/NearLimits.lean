/-
Limits of trajectories of monopole Floer theory for perturbations near a moving one-form.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Following
import Canon.Lemmas.MonopoleFloer.Lines.MovedLabels
import Canon.Lemmas.SeibergWitten.VortexSurface.RigidLine

/-!
# Trajectories for perturbations near a moving one-form

Let perturbations which rest before and after some time tend to a moving one-form. Subsequences of
their trajectories tend to exact trajectories, up to gauge transformations. If the labels do not
rise along the exact trajectories, then they do not rise along the given ones.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNearSequence`: such trajectories.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.FollowsCurves.exists_follows`: exact trajectories follow
  curves, in all gauges.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNearSequence.exists_labels`: the labels of the limits.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNearSequence.exists_late`: late labels.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology Uniformity

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ}

/-- The gauge transform of a smooth path. -/
theorem isSmoothFamily_gauge {y : ℝ → MonopoleFloer.Field D.Slice} (hy : IsSmoothFamily y)
    {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :
    IsSmoothFamily fun t => gaugeField D.isLocalFrameOn D.field g (y t) :=
  isSmoothFamily_gaugeField D.isLocalFrameOn D.contMDiff_field D.field_ne_zero hy (G := fun _ => g)
    (hg.1.comp contMDiff_snd) fun _ => hg.2

/-- Path conditions do not see gauge transformations. -/
theorem IsPathCondition.apply_gaugeField (hB : D.IsPathCondition B)
    {y : ℝ → MonopoleFloer.Field D.Slice} (hy : IsSmoothFamily y) {g : D.Slice → ℂ}
    (hg : g ∈ gaugeGroup D.Slice) :
    B (fun t => gaugeField D.isLocalFrameOn D.field g (y t)) = B y := by
  refine tendsto_nhds_unique tendsto_const_nhds
    (hB (fun _ t => gaugeField D.isLocalFrameOn D.field g (y t)) y (fun _ x => (g x)⁻¹)
      (fun _ => ⟨isSmoothFamily_gauge hy hg, inv_mem_gaugeGroup hg⟩) hy ?_)
  simp only [gaugeField_inv_gaugeField D.field_ne_zero hg]
  exact tendsToPath_of_isSupClose D.isLocalFrameOn (fun _ => hy) hy
    fun _ _ _ _ k => isSupClose_refl _ _

/-- Path conditions of translates of paths which converge. -/
theorem IsPathCondition.tendsto_shift (hB : D.IsPathCondition B)
    {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} {v : ℝ → MonopoleFloer.Field D.Slice}
    {g : ℕ → D.Slice → ℂ} (hz : ∀ n, IsSmoothFamily (z n)) (hg : ∀ n, g n ∈ gaugeGroup D.Slice)
    (hv : IsSmoothFamily v) {s : ℕ → ℝ} (hzv : TendsToPath D.frame univ
      (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z n (t + s n))) v) (t : ℝ) :
    Tendsto (fun p : ℕ × ℝ => B fun r => z p.1 (r + (s p.1 + p.2))) (atTop ×ˢ 𝓝 t)
      (𝓝 (B fun r => v (r + t))) := by
  refine tendsto_of_seq_tendsto fun u hu => ?_
  have h1 := (hzv.comp hu.fst).shift_of_tendsto D.isLocalFrameOn
    (fun n => isSmoothFamily_gauge (isSmoothFamily_shift (hz _) _) (hg _)) hv hu.snd
  refine hB (fun n r => z (u n).1 (r + (s (u n).1 + (u n).2))) _ (fun n => g (u n).1)
    (fun n => ⟨isSmoothFamily_shift (hz _) _, hg _⟩) (isSmoothFamily_shift hv t) ?_
  simpa only [add_assoc, add_comm (s _)] using h1

section Gauge

variable {Λ κ Q : Type*} [PartialOrder Λ] {lab : Λ → Set (MonopoleFloer.Field D.Slice)}
  (hlab : IsLabelling D.isLocalFrameOn D.field lab) {l : Fin 2 → Λ}
  {T : (ℝ → MonopoleFloer.Field D.Slice) → κ → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {E : ℝ} {w : ℝ → D.Slice → Fin 3 → ℝ}
  (h : D.FollowsCurves lab l T x c V B E fun t _ => (w t, 0)) (hB : D.IsPathCondition B)
  {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) {v : ℝ → MonopoleFloer.Field D.Slice}
  (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v)
  (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) (hBv : B v ≤ 0)
  {m m' : Λ} (hm : ∀ᶠ t in atBot, v t ∈ lab m)

include hg hv hE in
/-- The gauge transforms of an exact trajectory. -/
private theorem isFlowOn_gauge :
    IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ
      (fun t => gaugeField D.isLocalFrameOn D.field g (v t)) ∧
    ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0
      (timeDeriv 1 (fun t => gaugeField D.isLocalFrameOn D.field g (v t)) t) ^ 2 ≤ E :=
  ⟨hv.gaugeField D.contMDiff_field D.field_ne_zero hg fun t _ x _ =>
    Prod.ext rfl (funext fun y => by simp [turnField, SeibergWitten.spinorSMul]), fun a b hab => by
      simpa only [timeDeriv_gaugeField D.isLocalFrameOn _ hv.1,
        fieldNorm_zero_turnField D.field_ne_zero hg] using hE a b hab⟩

include h hB hg hv hE hBv hm in
/-- Exact trajectories have late labels, also in another gauge. -/
theorem FollowsCurves.exists_late (hm0 : hlab.move g m ≤ l 0) :
    ∃ m' ≤ m, ∀ᶠ t in atTop, v t ∈ lab m' := by
  obtain ⟨hgv, hgE⟩ := isFlowOn_gauge hg hv hE
  have hvs := isSmoothField_slice hv.1
  obtain ⟨m', hm', h1⟩ := h.exists_le hgv hgE ((hB.apply_gaugeField hv.1 hg).trans_le hBv) hm0
    (hm.mono fun t ht => hlab.gaugeField_mem hg ht (hvs t))
  obtain ⟨t, ht⟩ := hm.exists
  refine ⟨hlab.move g⁻¹ m', (hlab.monotone_move (inv_mem_gaugeGroup hg) hm').trans_eq
    (hlab.move_inv_move D.field_ne_zero hg ht (hvs t) (isSmoothField_slice hgv.1 t)),
      h1.mono fun t ht => ?_⟩
  have h2 := hlab.gaugeField_mem (inv_mem_gaugeGroup hg) ht (isSmoothField_slice hgv.1 t)
  rwa [gaugeField_inv_gaugeField D.field_ne_zero hg] at h2

include h hB hg hv hE hBv hm in
/-- **Exact trajectories follow curves**, also in another gauge. -/
theorem FollowsCurves.exists_follows (hT : ∀ k, D.IsPathCondition fun z => T z k)
    (hl : StrictAnti l) (hl' : ∀ m, l 1 ≤ m → m ≤ l 0 → m = l 0 ∨ m = l 1)
    (hm' : ∀ᶠ t in atTop, v t ∈ lab m') (hmm : m' ≤ m) {i j : Fin 2} (hi : hlab.move g m ≤ l i)
    (hj : l j ≤ hlab.move g m') :
    B v < 0 ∧ ∃ a b, i ≤ a ∧ b ≤ j ∧ hlab.move g m = l a ∧ hlab.move g m' = l b ∧
      (a = b ∧ (∀ τ, (x a, T fun t => v (t + τ)) ∈ V) ∨
        a = 0 ∧ b = 1 ∧ ∃ q σ, ∀ τ, (c q τ, T fun t => v (t + (σ + τ))) ∈ V) := by
  obtain ⟨hgv, hgE⟩ := isFlowOn_gauge hg hv hE
  have hvs := isSmoothField_slice hv.1
  have h1 := hlab.monotone_move hg hmm
  have hex {m : Λ} (h1 : l j ≤ m) (h2 : m ≤ l i) : ∃ a, m = l a :=
    (hl' m ((hl.antitone (Fin.le_last j)).trans h1) (h2.trans (hl.antitone (Fin.zero_le i)))).elim
      (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩
  obtain ⟨a, ha⟩ := hex (hj.trans h1) hi
  obtain ⟨b, hb⟩ := hex hj (h1.trans hi)
  have h2 := h.follows (i := a) (j := b) hgv hgE ((hB.apply_gaugeField hv.1 hg).trans_le hBv)
    (hm.mono fun t ht => ha ▸ hlab.gaugeField_mem hg ht (hvs t))
    (hm'.mono fun t ht => hb ▸ hlab.gaugeField_mem hg ht (hvs t))
  have h3 (τ : ℝ) : (T fun t => gaugeField D.isLocalFrameOn D.field g (v (t + τ))) =
      T fun t => v (t + τ) :=
    funext fun k => (hT k).apply_gaugeField (isSmoothFamily_shift hv.1 τ) hg
  simp only [h3, hB.apply_gaugeField hv.1 hg] at h2
  exact ⟨h2.1, a, b, hl.le_iff_ge.1 (ha ▸ hi), hl.le_iff_ge.1 (hb ▸ hj), ha, hb, h2.2⟩

end Gauge

/-- The energy of translates. -/
theorem integral_shift_le {z : ℝ → MonopoleFloer.Field D.Slice} {E : ℝ}
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2 ≤ E) (s : ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (fun t => z (t + s)) t) ^ 2 ≤ E := by
  simp only [timeDeriv_shift]
  rw [intervalIntegral.integral_comp_add_right (fun t => fieldNorm D.frame 0 (timeDeriv 1 z t) ^ 2)]
  exact hE _ _ (by linarith)

/-- The energy of limits. -/
theorem energy_limit_le {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} {E : ℝ}
    {v : ℝ → MonopoleFloer.Field D.Slice} {g : ℕ → D.Slice → ℂ} (hz : ∀ n, IsSmoothFamily (z n))
    (hg : ∀ n, g n ∈ gaugeGroup D.Slice) (hv : IsSmoothFamily v) {s : ℕ → ℝ}
    (hzv : TendsToPath D.frame univ
      (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z n (t + s n))) v)
    (hE : ∀ n a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E := by
  refine (intervalIntegral.integral_mono_interval le_rfl hab (le_add_of_nonneg_right zero_le_one)
    (ae_of_all _ fun _ => sq_nonneg _) (((continuous_fieldNorm_family D.isLocalFrameOn
      (MonopoleFloer.isSmoothFamily_timeDeriv hv 1) 0).pow 2).intervalIntegrable _ _)).trans ?_
  exact le_of_tendsto' (TendsToPath.tendsto_energy_of_gaugeField D.isLocalFrameOn D.contMDiff_field
    D.field_ne_zero hg (τ := s) (by simpa only [add_comm] using hzv) hz hv (mem_univ a)
      (mem_univ (b + 1)) (by linarith)) fun n => hE n _ _ (by linarith)

/-- The paths `z n` are trajectories for perturbations `p n` which tend to the moving one-form `w`
and rest off `[-R, R]`. Their energy is at most `E`, and the value of `B` is at most `β n`, which
tends to zero. -/
structure IsNearSequence (D : SliceDatum) (B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ) (β : ℕ → ℝ)
    (w : ℝ → D.Slice → Fin 3 → ℝ) (R E : ℝ)
    (p : ℕ → ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
    (z : ℕ → ℝ → MonopoleFloer.Field D.Slice) : Prop where
  isTameFamily : IsTameFamily D.isLocalFrameOn D.field ⊤ p
  tendsto (t : ℝ) (y : MonopoleFloer.Field D.Slice) : IsSmoothField y →
    Tendsto (fun n => fieldNorm D.frame 0 (p n t y - (w t, 0))) atTop (𝓝 0)
  eq_of_le (σ : ℝ) : σ ∈ ({-1, 1} : Set ℝ) → ∀ n t, R ≤ σ * t → p n t = p n (σ * R)
  isFlowOn (n : ℕ) : IsFlowOn D.isLocalFrameOn D.field (p n) univ (z n)
  energy_le (n : ℕ) (a b : ℝ) : a ≤ b →
    ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E
  apply_le (n : ℕ) : B (z n) ≤ β n
  tendsto_level : Tendsto β atTop (𝓝 0)

section Limits

variable {β : ℕ → ℝ} {w : ℝ → D.Slice → Fin 3 → ℝ} {R E : ℝ}
  {p : ℕ → ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} (H : D.IsNearSequence B β w R E p z)
include H

/-- Subsequences. -/
theorem IsNearSequence.comp {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    D.IsNearSequence B (fun n => β (ψ n)) w R E (fun n => p (ψ n)) fun n => z (ψ n) where
  isTameFamily := H.isTameFamily.comp hψ
  tendsto t y hy := (H.tendsto t y hy).comp hψ
  eq_of_le σ hσ n := H.eq_of_le σ hσ (ψ n)
  isFlowOn n := H.isFlowOn (ψ n)
  energy_le n := H.energy_le (ψ n)
  apply_le n := H.apply_le (ψ n)
  tendsto_level := H.tendsto_level.comp hψ

/-- The perturbations at rest are tame. -/
theorem IsNearSequence.isTameFamily_rest {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) :
    IsTameFamily D.isLocalFrameOn D.field ⊤ fun n _ => p n (σ * R) := by
  refine H.isTameFamily.of_forall_eq (r := σ * (R + 3 / 2) - 1 / 2) fun n t ht =>
    H.eq_of_le σ hσ n t ?_
  obtain rfl | rfl := hσ <;> linarith [ht.1, ht.2]

/-- **Exact limits** of trajectories for near perturbations. -/
theorem IsNearSequence.exists_limit (hw : IsSmoothFunctionFamily w) (hB : D.IsPathCondition B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → D.Slice → ℂ, (∀ n, g n ∈ gaugeGroup D.Slice) ∧
      ∃ v, IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v ∧
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) ∧ B v ≤ 0 ∧
          TendsToPath D.frame univ
            (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) t)) v := by
  obtain ⟨φ, hφ, g, hg, v, hv, h⟩ := H.isTameFamily.exists_subseq_isFlowOn_univ D.contMDiff_field
    D.field_ne_zero (q := fun t _ => (w t, 0)) (fun _ _ => ⟨hw, contMDiff_const⟩) H.tendsto
    H.isFlowOn (.of_forall H.energy_le)
  exact ⟨φ, hφ, g, hg, v, hv, fun a b => energy_limit_le (fun n => (H.isFlowOn (φ n)).1) hg hv.1
    (s := fun _ => 0) (by simpa only [add_zero] using h) fun n => H.energy_le (φ n),
      le_of_tendsto_of_tendsto' (hB _ _ g (fun n => ⟨(H.isFlowOn _).1, hg n⟩) hv.1 h)
        (H.tendsto_level.comp hφ.tendsto_atTop) fun n => H.apply_le _, h⟩

/-- Trajectories at times at which the perturbations rest. -/
theorem IsNearSequence.isFlowOn_rest {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ)) (n : ℕ) :
    IsFlowOn D.isLocalFrameOn D.field (fun _ => p n (σ * R)) {t | R ≤ σ * t} (z n) :=
  ⟨(H.isFlowOn n).1, fun t ht => by
    rw [(H.isFlowOn n).2 t (mem_univ t), H.eq_of_le σ hσ n t ht]⟩

/-- **Limits at times at which the perturbations rest.** -/
theorem IsNearSequence.exists_limit_rest {σ : ℝ} (hσ : σ ∈ ({-1, 1} : Set ℝ))
    (hw : IsSmoothFunctionFamily w) {s : ℕ → ℝ} (hs : Tendsto (fun n => σ * s n) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → D.Slice → ℂ, (∀ n, g n ∈ gaugeGroup D.Slice) ∧
      ∃ v, IsFlowOn D.isLocalFrameOn D.field (fun _ _ => (w (σ * R), 0)) univ v ∧
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) ∧
          TendsToPath D.frame univ
            (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) (t + s (φ n)))) v := by
  obtain ⟨φ, hφ, g, hg, v, hv, h⟩ := (H.isTameFamily_rest hσ).exists_subseq_isFlowOn
    D.contMDiff_field D.field_ne_zero (q := fun _ _ => (w (σ * R), 0))
    (fun _ _ => ⟨hw.comp ((contMDiff_const (c := σ * R)).prodMk contMDiff_snd), contMDiff_const⟩)
    (fun _ => H.tendsto (σ * R)) (z := fun n t => z n (t + s n)) (E := E)
    (fun n => isSmoothFamily_shift (H.isFlowOn n).1 _) fun a b hab => by
      filter_upwards [hs.eventually_ge_atTop (R + |a| + |b|)] with n hn
      refine ⟨((H.isFlowOn_rest hσ n).shift (s n)).mono fun t ht => ?_, ?_⟩
      · rw [mem_preimage, mem_ofPred_eq]
        obtain rfl | rfl := hσ <;>
          linarith [ht.1, ht.2, neg_abs_le a, le_abs_self b, abs_nonneg a, abs_nonneg b]
      · exact integral_shift_le (H.energy_le n) _ hab
  exact ⟨φ, hφ, g, hg, v, hv, fun a b => energy_limit_le (fun n => (H.isFlowOn (φ n)).1) hg hv.1 h
    fun n => H.energy_le (φ n), h⟩

variable {Λ κ Q : Type*} [PartialOrder Λ] {lab : Λ → Set (MonopoleFloer.Field D.Slice)}
  (hlab : IsLabelling D.isLocalFrameOn D.field lab) {l : Fin 2 → Λ}
  {T : (ℝ → MonopoleFloer.Field D.Slice) → κ → ℝ} {x : Fin 2 → κ → ℝ} {c : Q → ℝ → κ → ℝ}
  {V : Set ((κ → ℝ) × (κ → ℝ))} {N : ℕ} (hw : IsSmoothFunctionFamily w) (hB : D.IsPathCondition B)
  (h : D.FollowsCurves lab l T x c V B E fun t _ => (w t, 0))
  (hR : ∀ σ ∈ ({-1, 1} : Set ℝ), (∀ t, R ≤ σ * t → w t = w (σ * R)) ∧
    IsTame D.isLocalFrameOn D.field (fun _ => (w (σ * R), 0)) ∧
    KeepsLabels D.isLocalFrameOn D.field lab (fun (_ : Unit) _ => (w (σ * R), 0)) (fun _ => 1) N
      0 E ∧
    D.FollowsCurves lab l T x c V (fun _ => -1) E fun _ _ => (w (σ * R), 0))
include hw hB h hR

/-- **The labels of exact limits.** -/
theorem IsNearSequence.exists_labels {m : ℕ → Λ} (hm0 : ∀ n, m n ≤ l 0)
    (hm : ∀ n, ∀ᶠ t in atBot, z n t ∈ lab (m n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → D.Slice → ℂ, (∀ n, g n ∈ gaugeGroup D.Slice) ∧
      ∃ v, IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v ∧
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) ∧ B v ≤ 0 ∧
          TendsToPath D.frame univ
            (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) t)) v ∧
          ∃ μ μ', (∀ᶠ t in atBot, v t ∈ lab μ) ∧ (∀ᶠ t in atTop, v t ∈ lab μ') ∧ μ' ≤ μ ∧
            ∀ᶠ n in atTop, hlab.move (g n)⁻¹ μ ≤ m (φ n) := by
  obtain ⟨φ, hφ, g, hg, v, hv, hE, hBv, hzv⟩ := H.exists_limit hw hB
  have hσ : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) := mem_insert _ _
  have Hφ := H.comp hφ.tendsto_atTop
  obtain ⟨-, hq₀, hk, -⟩ := hR (-1) hσ
  obtain ⟨μ, hμ, h1⟩ := hk.exists_move_le D.contMDiff_field D.field_ne_zero
    (Hφ.isTameFamily_rest hσ) hq₀ (Hφ.tendsto _) hlab hg hv.1 hzv (T := -R)
    (fun n => (Hφ.isFlowOn_rest hσ n).mono fun t ht => by
      rw [mem_ofPred_eq]
      linarith [mem_Iic.1 ht]) (fun n a b hab _ => Hφ.energy_le n a b hab) fun n => hm (φ n)
  obtain ⟨n, hn⟩ := h1.exists
  obtain ⟨μ', hμ', h2⟩ := h.exists_late hlab hB (inv_mem_gaugeGroup (hg n)) hv hE hBv hμ
    (hn.trans (hm0 _))
  exact ⟨φ, hφ, g, hg, v, hv, hE, hBv, hzv, μ, μ', hμ, h2, hμ', h1⟩

include hlab in
/-- **Late labels** of trajectories for near perturbations. -/
theorem IsNearSequence.exists_late {m : ℕ → Λ} (hm0 : ∀ n, m n ≤ l 0)
    (hm : ∀ n, ∀ᶠ t in atBot, z n t ∈ lab (m n)) :
    ∃ n, ∃ m' ≤ m n, ∀ᶠ t in atTop, z n t ∈ lab m' := by
  obtain ⟨φ, hφ, g, hg, v, hv, hE, hBv, hzv, μ, μ', hμ, hμ', hle, h1⟩ :=
    H.exists_labels hlab hw hB h hR hm0 hm
  have hσ : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := mem_insert_of_mem _ rfl
  obtain ⟨-, hq₀, hk, -⟩ := hR 1 hσ
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hμ'.and (eventually_ge_atTop R))
  have hgz (n : ℕ) := isSmoothFamily_gauge (H.isFlowOn (φ n)).1 (hg n)
  have h2 (i : ℕ) := ((hlab.eventually_forall_mem hzv hgz hv.1 (a := t₀) (b := t₀ + i)
    fun t ht => (ht₀ t ht.1).1).and (h1.and (eventually_ge_atTop i))).exists
  choose k h2 h3 h4 using h2
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono h4 tendsto_id
  have Hk := (H.comp hφ.tendsto_atTop).comp hk'
  obtain ⟨i, m₁, hm₁, h5⟩ := hk.exists_eventually_atTop D.contMDiff_field D.field_ne_zero
    (q := fun i (_ : Unit) => p (φ (k i)) (1 * R)) (fun _ => Hk.isTameFamily_rest hσ) (fun _ => hq₀)
    (fun _ y hy => Hk.tendsto _ y hy) (ρ := fun n : ℕ => 1 / ((n : ℝ) + 1))
    (fun _ => Nat.one_div_pos_of_nat) tendsto_one_div_add_atTop_nhds_zero_nat hlab
    (fun i => isBlend_const _ Nat.one_div_pos_of_nat.le) (a := fun _ => t₀) (c := fun i => t₀ + i)
    (l := fun i => hlab.move (g (k i))⁻¹ μ') (z := fun i => z (φ (k i)))
    (fun i => (Hk.isFlowOn_rest hσ i).mono fun t ht => by
      rw [mem_ofPred_eq, one_mul]
      exact (ht₀ t₀ le_rfl).2.trans ht) (fun i s t _ hst => Hk.energy_le i s t hst)
    (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)) (fun i t ht => by
      have h5 := hlab.gaugeField_mem (inv_mem_gaugeGroup (hg (k i))) (h2 i t ht)
        (isSmoothField_slice (hgz (k i)) t)
      rwa [gaugeField_inv_gaugeField D.field_ne_zero (hg (k i))] at h5)
  exact ⟨φ (k i), m₁, hm₁.trans ((hlab.monotone_move (inv_mem_gaugeGroup (hg (k i))) hle).trans
    (h3 i)), h5⟩

end Limits

end FurtherProofs.MonopoleKnot.SliceDatum
