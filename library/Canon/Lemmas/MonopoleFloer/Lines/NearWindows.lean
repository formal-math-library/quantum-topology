/-
Limits near any times of trajectories of monopole Floer theory for perturbations near a one-form.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearLimits

/-!
# Trajectories near any sequence of times

Let trajectories for perturbations near a moving one-form have the labels `l i` and `l j` at the
ends. We look at them near a sequence of times. A subsequence tends to an exact trajectory, up to
gauge transformations. The labels do not rise from one such limit to a later one. So the labels of
the limit are between `l i` and `l j`, and the limit follows the given curves.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.HasWindow`: a limit which follows the given curves.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsNearSequence.exists_between`: limits at the time zero.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsNearSequence.exists_window`: limits which follow the
  curves, near all sequences of times.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {Λ κ Q : Type*} [PartialOrder Λ]
  {lab : Λ → Set (MonopoleFloer.Field D.Slice)} (hlab : IsLabelling D.isLocalFrameOn D.field lab)
  (l : Fin 2 → Λ) (T : (ℝ → MonopoleFloer.Field D.Slice) → κ → ℝ) (x : Fin 2 → κ → ℝ)
  (c : Q → ℝ → κ → ℝ) (V : Set ((κ → ℝ) × (κ → ℝ))) (i j : Fin 2)

/-- The paths `z n` tend to a path `v` near the times `s n`, up to gauge transformations. For
infinitely many of them the labels of `v` are between `l i` and `l j`, and `v` follows the
curves. -/
def HasWindow (z : ℕ → ℝ → MonopoleFloer.Field D.Slice) (s : ℕ → ℝ) : Prop :=
  ∃ g : ℕ → D.Slice → ℂ, (∀ n, g n ∈ gaugeGroup D.Slice) ∧ ∃ v, IsSmoothFamily v ∧
    TendsToPath D.frame univ
      (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z n (t + s n))) v ∧
    ∃ m m', (∀ᶠ t in atBot, v t ∈ lab m) ∧ (∀ᶠ t in atTop, v t ∈ lab m') ∧
      ∃ᶠ n in atTop, ∃ a b, i ≤ a ∧ b ≤ j ∧ hlab.move (g n)⁻¹ m = l a ∧ hlab.move (g n)⁻¹ m' = l b ∧
        (a = b ∧ (∀ τ, (x a, T fun t => v (t + τ)) ∈ V) ∨
          a = 0 ∧ b = 1 ∧ ∃ q σ, ∀ τ, (c q τ, T fun t => v (t + (σ + τ))) ∈ V)

variable {l T x c V i j} {B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ} {β : ℕ → ℝ}
  {w : ℝ → D.Slice → Fin 3 → ℝ} {R E : ℝ}
  {p : ℕ → ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} (H : D.IsNearSequence B β w R E p z) {N : ℕ}
  (hw : IsSmoothFunctionFamily w) (hB : D.IsPathCondition B)
  (h : D.FollowsCurves lab l T x c V B E fun t _ => (w t, 0))
  (hR : ∀ σ ∈ ({-1, 1} : Set ℝ), (∀ t, R ≤ σ * t → w t = w (σ * R)) ∧
    IsTame D.isLocalFrameOn D.field (fun _ => (w (σ * R), 0)) ∧
    KeepsLabels D.isLocalFrameOn D.field lab (fun (_ : Unit) _ => (w (σ * R), 0)) (fun _ => 1) N
      0 E ∧
    D.FollowsCurves lab l T x c V (fun _ => -1) E fun _ _ => (w (σ * R), 0))
  (hl : StrictAnti l) (hi : ∀ n, ∀ᶠ t in atBot, z n t ∈ lab (l i))
  (hj : ∀ n, ∀ᶠ t in atTop, z n t ∈ lab (l j))

include H hw hB h hR hl hi hj

/-- **Limits at the time zero**, with their labels. -/
theorem IsNearSequence.exists_between :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → D.Slice → ℂ, (∀ n, g n ∈ gaugeGroup D.Slice) ∧
      ∃ v, IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v ∧
        (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) ∧ B v ≤ 0 ∧
          TendsToPath D.frame univ
            (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) t)) v ∧
          ∃ m m', (∀ᶠ t in atBot, v t ∈ lab m) ∧ (∀ᶠ t in atTop, v t ∈ lab m') ∧ m' ≤ m ∧
            ∀ᶠ n in atTop, hlab.move (g n)⁻¹ m ≤ l i ∧ l j ≤ hlab.move (g n)⁻¹ m' := by
  obtain ⟨φ, hφ, g, hg, v, hv, hE, hBv, hzv, m, m', hm, hm', hle, h1⟩ :=
    H.exists_labels hlab hw hB h hR (fun _ => hl.antitone (Fin.zero_le i)) hi
  have hσ : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := mem_insert_of_mem _ rfl
  have Hφ := H.comp hφ.tendsto_atTop
  obtain ⟨-, hq, hk, -⟩ := hR 1 hσ
  exact ⟨φ, hφ, g, hg, v, hv, hE, hBv, hzv, m, m', hm, hm', hle, h1.and (hk.eventually_le_move
    D.contMDiff_field D.field_ne_zero (Hφ.isTameFamily_rest hσ) hq (Hφ.tendsto _) hlab hg hv.1 hzv
    (T := R) (fun n => (Hφ.isFlowOn_rest hσ n).mono fun t ht => by simpa using ht)
    (fun n a b hab _ => Hφ.energy_le n a b hab) (fun n => hj (φ n)) hm')⟩

variable (hT : ∀ k, D.IsPathCondition fun z => T z k)
  (hl' : ∀ m, l 1 ≤ m → m ≤ l 0 → m = l 0 ∨ m = l 1)
include hT hl'

/-- Limits near times which converge. -/
private theorem exists_window_coe {s : ℕ → ℝ} {t₀ : ℝ} (hs : Tendsto s atTop (𝓝 t₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      HasWindow hlab l T x c V i j (fun n => z (φ n)) fun n => s (φ n) := by
  obtain ⟨φ, hφ, g, hg, v, hv, hE, hBv, hzv, m, m', hm, hm', hle, h1⟩ :=
    H.exists_between hlab hw hB h hR hl hi hj
  refine ⟨φ, hφ, g, hg, _, isSmoothFamily_shift hv.1 t₀, hzv.shift_of_tendsto D.isLocalFrameOn
    (fun n => isSmoothFamily_gauge (H.isFlowOn _).1 (hg n)) hv.1 (hs.comp hφ.tendsto_atTop), m, m',
    (tendsto_atBot_add_const_right _ t₀ tendsto_id).eventually hm,
    (tendsto_atTop_add_const_right _ t₀ tendsto_id).eventually hm',
      (h1.mono fun n hn => ?_).frequently⟩
  obtain ⟨-, a, b, ha, hb, ha', hb', h4⟩ := h.exists_follows hlab hB (inv_mem_gaugeGroup (hg n)) hv
    hE hBv hm hT hl hl' hm' hle hn.1 hn.2
  refine ⟨a, b, ha, hb, ha', hb', h4.imp (fun h => ⟨h.1, fun τ => ?_⟩) fun h => ⟨h.1, h.2.1, ?_⟩⟩
  · simpa only [add_assoc, add_comm τ] using h.2 (t₀ + τ)
  · obtain ⟨q, σ, h⟩ := h.2.2
    refine ⟨q, σ - t₀, fun τ => ?_⟩
    convert h τ using 5
    ring

/-- Limits near early times. -/
private theorem exists_window_bot {s : ℕ → ℝ} (hs : Tendsto s atTop atBot) (hsR : ∀ n, s n ≤ -R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      HasWindow hlab l T x c V i j (fun n => z (φ n)) fun n => s (φ n) := by
  obtain ⟨φ₁, hφ₁, g₁, hg₁, v₀, hv₀, hE₀, -, hzv₀, m₀, m₀', hm₀, -, hle₀, h0⟩ :=
    H.exists_between hlab hw hB h hR hl hi hj
  have hσ : (-1 : ℝ) ∈ ({-1, 1} : Set ℝ) := mem_insert _ _
  have H₁ := H.comp hφ₁.tendsto_atTop
  obtain ⟨hwR, hq, hk, hf⟩ := hR (-1) hσ
  obtain ⟨φ₂, hφ₂, g, hg, v, hv, hE, hzv⟩ := H₁.exists_limit_rest hσ hw (s := fun n => s (φ₁ n)) (by
    simp only [neg_one_mul, tendsto_neg_atTop_iff]
    exact hs.comp hφ₁.tendsto_atTop)
  have H₂ := H₁.comp hφ₂.tendsto_atTop
  obtain ⟨m, hm, h1⟩ := hk.exists_move_le D.contMDiff_field D.field_ne_zero
    (H₂.isTameFamily_rest hσ) hq (H₂.tendsto _) hlab hg hv.1 hzv (T := 0)
    (fun n => ((H₂.isFlowOn_rest hσ n).shift _).mono fun t ht => by
        rw [mem_preimage, mem_ofPred_eq]
        linarith [mem_Iic.1 ht, hsR (φ₁ (φ₂ n))])
    (fun n a b hab _ => integral_shift_le (H₂.energy_le n) _ hab)
    fun n => (tendsto_atBot_add_const_right _ _ tendsto_id).eventually (hi _)
  have hc : D.IsPathCondition fun _ => -1 := fun _ _ _ _ _ _ => tendsto_const_nhds
  obtain ⟨n, hn⟩ := h1.exists
  obtain ⟨m', hle, hm'⟩ := hf.exists_late hlab hc (inv_mem_gaugeGroup (hg n)) hv hE (by norm_num) hm
    (hn.trans (hl.antitone (Fin.zero_le i)))
  -- the labels do not rise between the times `s n` and `-R`
  obtain ⟨m₁, hm₁, h2⟩ := hk.exists_frequently_move_le D.contMDiff_field D.field_ne_zero
    (H₂.isTameFamily_rest hσ) hq (H₂.tendsto _) hlab (b := fun _ => -R)
    (tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp
      (hs.comp (hφ₁.comp hφ₂).tendsto_atTop))) (fun n => (H₂.isFlowOn_rest hσ n).mono fun t ht => by
        rw [mem_ofPred_eq]
        linarith [ht.2])
    (fun n a b _ hab _ => H₂.energy_le n a b hab) hg (fun n => hg₁ (φ₂ n)) hv.1 hzv
    (v' := fun t => v₀ (t + -R)) ⟨isSmoothFamily_shift hv₀.1 _, fun t ht => by
      rw [timeDeriv_shift, hv₀.2 _ (mem_univ _)]
      simp only [hwR (t + -R) (by linarith [mem_Iic.1 ht])]⟩
    (fun a b hab _ => integral_shift_le hE₀ _ hab) ((hzv₀.comp hφ₂.tendsto_atTop).shift
      D.isLocalFrameOn (fun n => isSmoothFamily_gauge (H₂.isFlowOn n).1 (hg₁ _)) hv₀.1 (-R)) hm'
  obtain rfl : m₁ = m₀ := by
    obtain ⟨t, ht, ht'⟩ := (hm₁.and
      ((tendsto_atBot_add_const_right _ (-R) tendsto_id).eventually hm₀)).exists
    exact hlab.eq_of_mem ht ht'
  exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, g, hg, v, hv.1, hzv, m, m', hm, hm', (h2.and_eventually
    (h1.and (hφ₂.tendsto_atTop.eventually h0))).mono fun n hn => (hf.exists_follows hlab hc
      (inv_mem_gaugeGroup (hg n)) hv hE (by norm_num) hm hT hl hl' hm' hle hn.2.1 (hn.2.2.2.trans
        ((hlab.monotone_move (inv_mem_gaugeGroup (hg₁ _)) hle₀).trans hn.1))).2⟩

/-- Limits near late times. -/
private theorem exists_window_top {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) (hsR : ∀ n, R ≤ s n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      HasWindow hlab l T x c V i j (fun n => z (φ n)) fun n => s (φ n) := by
  obtain ⟨φ₁, hφ₁, g₁, hg₁, v₀, hv₀, -, -, hzv₀, m₀, m₀', -, hm₀', hle₀, h0⟩ :=
    H.exists_between hlab hw hB h hR hl hi hj
  have hσ : (1 : ℝ) ∈ ({-1, 1} : Set ℝ) := mem_insert_of_mem _ rfl
  have H₁ := H.comp hφ₁.tendsto_atTop
  obtain ⟨-, hq, hk, hf⟩ := hR 1 hσ
  obtain ⟨φ₂, hφ₂, g, hg, v, hv, hE, hzv⟩ := H₁.exists_limit_rest hσ hw (s := fun n => s (φ₁ n)) (by
    simp only [one_mul]
    exact hs.comp hφ₁.tendsto_atTop)
  have H₂ := H₁.comp hφ₂.tendsto_atTop
  -- the labels do not rise between the times `R` and `s n`
  obtain ⟨m, hm, h1⟩ := hk.exists_frequently_move_le D.contMDiff_field D.field_ne_zero
    (H₂.isTameFamily_rest hσ) hq (H₂.tendsto _) hlab (a := fun _ => R)
    (tendsto_atTop_add_const_right _ _ (hs.comp (hφ₁.comp hφ₂).tendsto_atTop))
    (fun n => (H₂.isFlowOn_rest hσ n).mono fun t ht => by simpa using ht.1)
    (fun n a b _ hab _ => H₂.energy_le n a b hab) (fun n => hg₁ (φ₂ n)) hg
    (isSmoothFamily_shift hv₀.1 R) ((hzv₀.comp hφ₂.tendsto_atTop).shift D.isLocalFrameOn
      (fun n => isSmoothFamily_gauge (H₂.isFlowOn n).1 (hg₁ _)) hv₀.1 R)
    (hv.mono (subset_univ _)) (fun a b hab _ => hE a b hab) hzv
    ((tendsto_atTop_add_const_right _ R tendsto_id).eventually hm₀')
  have h2 := (h1.and_eventually (hφ₂.tendsto_atTop.eventually h0)).mono fun n hn => hn.1.trans
    ((hlab.monotone_move (inv_mem_gaugeGroup (hg₁ _)) hle₀).trans hn.2.1)
  have hc : D.IsPathCondition fun _ => -1 := fun _ _ _ _ _ _ => tendsto_const_nhds
  obtain ⟨n, hn⟩ := h2.exists
  obtain ⟨m', hle, hm'⟩ := hf.exists_late hlab hc (inv_mem_gaugeGroup (hg n)) hv hE (by norm_num) hm
    (hn.trans (hl.antitone (Fin.zero_le i)))
  have h3 := hk.eventually_le_move D.contMDiff_field D.field_ne_zero (H₂.isTameFamily_rest hσ) hq
    (H₂.tendsto _) hlab hg hv.1 hzv (T := 0) (fun n => ((H₂.isFlowOn_rest hσ n).shift _).mono
      fun t ht => by
        rw [mem_preimage, mem_ofPred_eq]
        linarith [mem_Ici.1 ht, hsR (φ₁ (φ₂ n))])
    (fun n a b hab _ => integral_shift_le (H₂.energy_le n) _ hab)
    (fun n => (tendsto_atTop_add_const_right _ _ tendsto_id).eventually (hj _)) hm'
  exact ⟨φ₁ ∘ φ₂, hφ₁.comp hφ₂, g, hg, v, hv.1, hzv, m, m', hm, hm', (h2.and_eventually h3).mono
    fun n hn => (hf.exists_follows hlab hc (inv_mem_gaugeGroup (hg n)) hv hE (by norm_num) hm hT hl
      hl' hm' hle hn.1 hn.2).2⟩

/-- **Limits near any sequence of times** follow the curves. -/
theorem IsNearSequence.exists_window (s : ℕ → ℝ) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    HasWindow hlab l T x c V i j (fun n => z (φ n)) fun n => s (φ n) := by
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq fun n => (s n : EReal)
  induction a with
  | bot =>
    have ha := EReal.tendsto_coe_nhds_bot_iff.1 ha
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ha.eventually_le_atBot (-R))
    have hM' := strictMono_id.add_const M
    obtain ⟨ψ, hψ, h⟩ := exists_window_bot hlab (H.comp (hφ.comp hM').tendsto_atTop) hw hB h hR hl
      (fun n => hi _) (fun n => hj _) hT hl' (ha.comp hM'.tendsto_atTop) fun n => hM _ (by simp)
    exact ⟨_, (hφ.comp hM').comp hψ, h⟩
  | coe t =>
    obtain ⟨ψ, hψ, h⟩ := exists_window_coe hlab (H.comp hφ.tendsto_atTop) hw hB h hR hl
      (fun n => hi _) (fun n => hj _) hT hl' (EReal.tendsto_coe.1 ha)
    exact ⟨_, hφ.comp hψ, h⟩
  | top =>
    have ha := EReal.tendsto_coe_nhds_top_iff.1 ha
    obtain ⟨M, hM⟩ := eventually_atTop.1 (ha.eventually_ge_atTop R)
    have hM' := strictMono_id.add_const M
    obtain ⟨ψ, hψ, h⟩ := exists_window_top hlab (H.comp (hφ.comp hM').tendsto_atTop) hw hB h hR hl
      (fun n => hi _) (fun n => hj _) hT hl' (ha.comp hM'.tendsto_atTop) fun n => hM _ (by simp)
    exact ⟨_, (hφ.comp hM').comp hψ, h⟩

end FurtherProofs.MonopoleKnot.SliceDatum
