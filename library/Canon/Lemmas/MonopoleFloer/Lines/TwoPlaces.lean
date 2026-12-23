/-
Trajectories of monopole Floer theory for perturbations which move at two places.
-/
import Canon.Lemmas.MonopoleFloer.Lines.NearLimits

/-!
# Trajectories for perturbations which move at two places

Let perturbations tend to a moving one-form near the time zero and to another one near a time which
tends to infinity, and let them rest elsewhere.  If the labels do not rise along the exact
trajectories at both places, then they do not rise along the given ones.

## Main definition

* `FurtherProofs.MonopoleKnot.SliceDatum.IsTwoPlaceSequence`: such trajectories.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.IsTwoPlaceSequence.exists_late`: late labels.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- The paths `z n` are trajectories for perturbations `p n` which move at two places: near the time
`0` they tend to the moving one-form `w`, and near the time `c n` to `w'`. The time `c n` tends to
infinity. The energy of the paths is at most `E`. -/
structure IsTwoPlaceSequence (D : SliceDatum) (w w' : ℝ → D.Slice → Fin 3 → ℝ) (R E : ℝ) (c : ℕ → ℝ)
    (p : ℕ → ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
    (z : ℕ → ℝ → MonopoleFloer.Field D.Slice) : Prop where
  isTameFamily : IsTameFamily D.isLocalFrameOn D.field ⊤ p
  isTameFamily_shift : IsTameFamily D.isLocalFrameOn D.field ⊤ fun n t => p n (t + c n)
  tendsto_atTop : Tendsto c atTop atTop
  tendsto (t : ℝ) (y : MonopoleFloer.Field D.Slice) : IsSmoothField y →
    Tendsto (fun n => fieldNorm D.frame 0 (p n t y - (w t, 0))) atTop (𝓝 0)
  tendsto_shift (t : ℝ) (y : MonopoleFloer.Field D.Slice) : IsSmoothField y →
    Tendsto (fun n => fieldNorm D.frame 0 (p n (t + c n) y - (w' t, 0))) atTop (𝓝 0)
  eq_left (n : ℕ) (t : ℝ) : t ≤ -R → p n t = p n (-R)
  eq_middle (n : ℕ) (t : ℝ) : R ≤ t → t ≤ c n - R → p n t = p n R
  eq_right (n : ℕ) (t : ℝ) : c n + R ≤ t → p n t = p n (c n + R)
  isFlowOn (n : ℕ) : IsFlowOn D.isLocalFrameOn D.field (p n) univ (z n)
  energy_le (n : ℕ) (a b : ℝ) : a ≤ b →
    ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E

section Gauge

variable {w : ℝ → D.Slice → Fin 3 → ℝ} {E : ℝ} {Λ : Type*} [PartialOrder Λ]
  {lab : Λ → Set (MonopoleFloer.Field D.Slice)}
  (hlab : IsLabelling D.isLocalFrameOn D.field lab) {B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ}
  (hB : D.IsPathCondition B) {l : Λ}
  (h : ∀ {v m}, IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v →
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) → B v ≤ 0 →
    m ≤ l → (∀ᶠ t in atBot, v t ∈ lab m) → (∃ m' ≤ m, ∀ᶠ t in atTop, v t ∈ lab m') ∧
      (m = l → (∀ᶠ t in atTop, v t ∈ lab l) → B v < 0))
include hB h

/-- The late labels of exact trajectories, in all gauges. -/
private theorem exists_late_of_move {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice)
    {v : ℝ → MonopoleFloer.Field D.Slice}
    (hv : IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v)
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) (hBv : B v ≤ 0)
    {m : Λ} (hm : ∀ᶠ t in atBot, v t ∈ lab m) (hm0 : hlab.move g m ≤ l) :
    (∃ m' ≤ m, ∀ᶠ t in atTop, v t ∈ lab m') ∧
      ∀ m', (∀ᶠ t in atTop, v t ∈ lab m') → l ≤ hlab.move g m' → B v < 0 := by
  have hvs := isSmoothField_slice hv.1
  have hgv := isSmoothField_slice (isSmoothFamily_gauge hv.1 hg)
  have hB' := hB.apply_gaugeField hv.1 hg
  obtain ⟨⟨n, hn, h1⟩, h2⟩ := h (hv.gaugeField D.contMDiff_field D.field_ne_zero hg
    fun t _ x _ => Prod.ext rfl (funext fun y => by simp [turnField, SeibergWitten.spinorSMul]))
    (fun a b hab => by
      simpa only [timeDeriv_gaugeField D.isLocalFrameOn _ hv.1,
        fieldNorm_zero_turnField D.field_ne_zero hg] using hE a b hab)
    (hB'.trans_le hBv) hm0 (hm.mono fun t ht => hlab.gaugeField_mem hg ht (hvs t))
  refine ⟨⟨hlab.move g⁻¹ n, ?_, h1.mono fun t ht => ?_⟩, fun m' hm' hl => ?_⟩
  · obtain ⟨t, ht⟩ := hm.exists
    exact (hlab.monotone_move (inv_mem_gaugeGroup hg) hn).trans_eq
      (hlab.move_inv_move D.field_ne_zero hg ht (hvs t) (hgv t))
  · have h3 := hlab.gaugeField_mem (inv_mem_gaugeGroup hg) ht (hgv t)
    rwa [gaugeField_inv_gaugeField D.field_ne_zero hg] at h3
  · obtain ⟨t, ht, ht'⟩ := (hm'.and h1).exists
    rw [hlab.eq_of_mem (hlab.gaugeField_mem hg ht (hvs t)) ht'] at hl
    exact hB' ▸ h2 (hm0.antisymm (hl.trans hn)) (hl.antisymm (hn.trans hm0) ▸ h1)

end Gauge

section Limits

variable {w w' : ℝ → D.Slice → Fin 3 → ℝ} {R E : ℝ} {c : ℕ → ℝ}
  {p : ℕ → ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} (H : D.IsTwoPlaceSequence w w' R E c p z)
include H

/-- Subsequences. -/
theorem IsTwoPlaceSequence.comp {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    D.IsTwoPlaceSequence w w' R E (fun n => c (ψ n)) (fun n => p (ψ n)) fun n => z (ψ n) where
  isTameFamily := H.isTameFamily.comp hψ
  isTameFamily_shift := H.isTameFamily_shift.comp hψ
  tendsto_atTop := H.tendsto_atTop.comp hψ
  tendsto t y hy := (H.tendsto t y hy).comp hψ
  tendsto_shift t y hy := (H.tendsto_shift t y hy).comp hψ
  eq_left n := H.eq_left (ψ n)
  eq_middle n := H.eq_middle (ψ n)
  eq_right n := H.eq_right (ψ n)
  isFlowOn n := H.isFlowOn (ψ n)
  energy_le n := H.energy_le (ψ n)

/-- The trajectories after the second place. -/
private theorem isFlowOn_right (n : ℕ) :
    IsFlowOn D.isLocalFrameOn D.field (fun _ => p n (R + c n)) (Ici R) fun t => z n (t + c n) :=
  ⟨isSmoothFamily_shift (H.isFlowOn n).1 _, fun t ht => by
    rw [timeDeriv_shift, (H.isFlowOn n).2 _ (mem_univ _), add_comm R,
      H.eq_right n _ (by linarith [mem_Ici.1 ht])]⟩

/-- The perturbations after the second place are tame. -/
private theorem isTameFamily_right :
    IsTameFamily D.isLocalFrameOn D.field ⊤ fun n _ => p n (R + c n) :=
  H.isTameFamily_shift.of_forall_eq (r := R + 1) fun n t ht => by
    rw [add_comm R]
    exact H.eq_right n _ (by linarith [ht.1])

variable (hw : IsSmoothFunctionFamily w) (hw' : IsSmoothFunctionFamily w')
include hw hw'

/-- The second moving one-form starts where the first one ends. -/
private theorem eq_of_le {t : ℝ} (ht : t ≤ -R) :
    (w' t, 0) = ((w R, 0) : MonopoleFloer.Field D.Slice) := by
  have hs {w : ℝ → D.Slice → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) (t : ℝ) :
      IsSmoothField ((w t, 0) : MonopoleFloer.Field D.Slice) :=
    ⟨hw.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
  have h0 : IsSmoothField (0 : MonopoleFloer.Field D.Slice) := ⟨contMDiff_const, contMDiff_const⟩
  have h1 := (H.tendsto_shift t 0 h0).add (H.tendsto R 0 h0)
  rw [add_zero] at h1
  refine eq_of_fieldNorm_sub_le_zero D.isLocalFrameOn (hs hw' t) (hs hw R) (k := 0)
    (ge_of_tendsto h1 ?_)
  filter_upwards [H.tendsto_atTop.eventually_ge_atTop (R - t)] with n hn
  have h2 : IsSmoothField (p n R 0) := isSmoothField_slice (H.isTameFamily.smooth n (fun _ => 0)
    ⟨contMDiff_const, contMDiff_const⟩) R
  rw [H.eq_middle n (t + c n) (by linarith) (by linarith),
    fieldNorm_sub_comm D.isLocalFrameOn h2 (hs hw' t)]
  exact fieldNorm_sub_le D.isLocalFrameOn (hs hw' t) h2 (hs hw R) 0

variable {Λ : Type*} [PartialOrder Λ] {lab : Λ → Set (MonopoleFloer.Field D.Slice)}
  (hlab : IsLabelling D.isLocalFrameOn D.field lab) {N : ℕ}
  (hR : ∀ v ∈ ({w (-R), w R, w' R} : Set (D.Slice → Fin 3 → ℝ)),
    IsTame D.isLocalFrameOn D.field (fun _ => (v, 0)) ∧
    KeepsLabels D.isLocalFrameOn D.field lab (fun (_ : Unit) _ => (v, 0)) (fun _ => 1) N 0 E)
  {B : (ℝ → MonopoleFloer.Field D.Slice) → ℝ} (hB : D.IsPathCondition B) {b : ℕ → ℝ}
  (hb : ∀ {φ : ℕ → ℕ} {g : ℕ → D.Slice → ℂ} {v}, StrictMono φ →
    (∀ n, g n ∈ gaugeGroup D.Slice) → IsSmoothFamily v → TendsToPath D.frame univ
      (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) t)) v →
        Tendsto (fun n => b (φ n)) atTop (𝓝 (B v))) (hb0 : ∀ n, b n ≤ 0) {l : Λ}
  (h : ∀ {v m}, IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w t, 0)) univ v →
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) → B v ≤ 0 →
    m ≤ l → (∀ᶠ t in atBot, v t ∈ lab m) → (∃ m' ≤ m, ∀ᶠ t in atTop, v t ∈ lab m') ∧
      (m = l → (∀ᶠ t in atTop, v t ∈ lab l) → B v < 0))
  (h' : ∀ {v m}, IsFlowOn D.isLocalFrameOn D.field (fun t _ => (w' t, 0)) univ v →
    (∀ a b, a ≤ b → ∫ t in a..b, fieldNorm D.frame 0 (timeDeriv 1 v t) ^ 2 ≤ E) →
    (∀ᶠ t in atBot, v t ∈ lab m) → ∃ m' ≤ m, ∀ᶠ t in atTop, v t ∈ lab m')
  {m : ℕ → Λ} (hm0 : ∀ n, m n ≤ l) (hm : ∀ n, ∀ᶠ t in atBot, z n t ∈ lab (m n))
include hR hB hb hb0 h h' hm0 hm

/-- **The labels of the limits** near both places. -/
private theorem exists_labels (hc : ∀ n, 2 * R + 3 ≤ c n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → D.Slice → ℂ, (∀ n, g n ∈ gaugeGroup D.Slice) ∧
      ∃ v, IsSmoothFamily v ∧ TendsToPath D.frame univ
        (fun n t => gaugeField D.isLocalFrameOn D.field (g n) (z (φ n) (t + c (φ n)))) v ∧
        ∃ μ, (∀ᶠ t in atTop, v t ∈ lab μ) ∧ ∀ n, hlab.move (g n)⁻¹ μ ≤ m (φ n) ∧
          (l ≤ hlab.move (g n)⁻¹ μ → ∃ β < 0, Tendsto (fun n => b (φ n)) atTop (𝓝 β)) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have hmove {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) :=
    hlab.monotone_move (inv_mem_gaugeGroup hg)
  -- the limit near the time `0`
  obtain ⟨φ, hφ, g, hg, v, hv, hzv⟩ := H.isTameFamily.exists_subseq_isFlowOn_univ hu hu0
    (q := fun t _ => (w t, 0)) (fun _ _ => ⟨hw, contMDiff_const⟩) H.tendsto H.isFlowOn
    (.of_forall H.energy_le)
  have Hφ := H.comp hφ.tendsto_atTop
  have hvE (a b : ℝ) (hab : a ≤ b) := energy_limit_le (fun n => (Hφ.isFlowOn n).1) hg hv.1
    (s := fun _ => 0) (by simpa only [add_zero] using hzv) Hφ.energy_le hab
  have hBv := hb hφ hg hv.1 hzv
  obtain ⟨hq, hk⟩ := hR (w (-R)) (mem_insert _ _)
  obtain ⟨μ, hμ, h1⟩ := hk.exists_move_le hu hu0 (Hφ.isTameFamily.of_forall_eq (r := -R - 2)
    fun n t ht => Hφ.eq_left n t (by linarith [ht.2])) hq (Hφ.tendsto _) hlab hg hv.1 hzv (T := -R)
    (fun n => ⟨(Hφ.isFlowOn n).1, fun t ht => by
      rw [(Hφ.isFlowOn n).2 t (mem_univ t), Hφ.eq_left n t ht]⟩)
    (fun n a b hab _ => Hφ.energy_le n a b hab) fun n => hm (φ n)
  have h2 {n : ℕ} (hn : hlab.move (g n)⁻¹ μ ≤ m (φ n)) := exists_late_of_move hlab hB h
    (inv_mem_gaugeGroup (hg n)) hv hvE (le_of_tendsto' hBv fun n => hb0 _) hμ (hn.trans (hm0 _))
  obtain ⟨n, hn⟩ := h1.exists
  obtain ⟨μ', hμμ, hμ'⟩ := (h2 hn).1
  -- the limit near the times `c n`
  obtain ⟨φ', hφ', g', hg', v', hv', hzv'⟩ := Hφ.isTameFamily_shift.exists_subseq_isFlowOn_univ hu
    hu0 (q := fun t _ => (w' t, 0)) (fun _ _ => ⟨hw', contMDiff_const⟩) Hφ.tendsto_shift
    (fun n => (Hφ.isFlowOn n).shift _)
    (.of_forall fun n a b hab => integral_shift_le (Hφ.energy_le n) _ hab)
  have H' := Hφ.comp hφ'.tendsto_atTop
  have hvE' (a b : ℝ) (hab : a ≤ b) := energy_limit_le (fun n => (H'.isFlowOn n).1) hg' hv'.1 hzv'
    H'.energy_le hab
  have h3 := hzv'.shift_of_tendsto D.isLocalFrameOn
    (fun n => isSmoothFamily_gauge (isSmoothFamily_shift (H'.isFlowOn n).1 _) (hg' n)) hv'.1
    (tendsto_const_nhds (x := -R))
  obtain ⟨hq, hk⟩ := hR (w R) (mem_insert_of_mem _ (mem_insert _ _))
  obtain ⟨m₁, hm₁, h3⟩ := hk.exists_frequently_move_le hu hu0 (H'.isTameFamily.of_forall_eq
    (r := R + 1) fun n t ht => H'.eq_middle n t (by linarith [ht.1])
      (by linarith [ht.2, hc (φ (φ' n))])) hq (H'.tendsto R) hlab (a := fun _ => R)
    (b := fun n => -R + c (φ (φ' n)))
    ((tendsto_atTop_add_const_right atTop (-R - R) H'.tendsto_atTop).congr fun n => by ring)
    (fun n => ⟨(H'.isFlowOn n).1, fun t ht => by
      rw [(H'.isFlowOn n).2 t (mem_univ t), H'.eq_middle n t ht.1 (by linarith [ht.2])]⟩)
    (fun n s t _ hst _ => H'.energy_le n s t hst) (fun n => hg (φ' n)) hg'
    (isSmoothFamily_shift hv.1 R) ((hzv.comp hφ'.tendsto_atTop).shift_of_tendsto D.isLocalFrameOn
      (fun n => isSmoothFamily_gauge (H'.isFlowOn n).1 (hg _)) hv.1 tendsto_const_nhds)
    (v' := fun t => v' (t + -R)) ⟨isSmoothFamily_shift hv'.1 _, fun t ht => by
      rw [timeDeriv_shift, hv'.2 _ (mem_univ _)]
      simp only [eq_of_le H hw hw' (t := t + -R) (by linarith [mem_Iic.1 ht])]⟩
    (fun a b hab _ => integral_shift_le hvE' _ hab)
    (by simpa only [add_assoc] using h3)
    ((tendsto_atTop_add_const_right atTop R tendsto_id).eventually hμ')
  obtain ⟨m₂, hmm, hm₂⟩ := h' hv' hvE' (m := m₁) (by
    simpa using (tendsto_atBot_add_const_right atBot R tendsto_id).eventually hm₁)
  obtain ⟨χ, hχ, h4⟩ := extraction_of_frequently_atTop
    (h3.and_eventually (hφ'.tendsto_atTop.eventually h1))
  have h5 (n : ℕ) := (hmove (hg' (χ n)) hmm).trans (h4 n).1
  exact ⟨fun n => φ (φ' (χ n)), hφ.comp (hφ'.comp hχ), fun n => g' (χ n), fun n => hg' _, v', hv'.1,
    hzv'.comp hχ.tendsto_atTop, m₂, hm₂, fun n =>
      ⟨(h5 n).trans ((hmove (hg _) hμμ).trans (h4 n).2), fun hl => ⟨B v, (h2 (h4 n).2).2 μ' hμ'
        (hl.trans (h5 n)), hBv.comp (hφ'.comp hχ).tendsto_atTop⟩⟩⟩

include hlab in
/-- **Late labels** of trajectories that move at two places.  The numbers `b n` tend to the value of
the condition `B` at the limit near the first place. -/
theorem IsTwoPlaceSequence.exists_late :
    ∃ n, (∃ m' ≤ m n, ∀ᶠ t in atTop, z n t ∈ lab m') ∧
      (m n = l → (∀ᶠ t in atTop, z n t ∈ lab l) → b n < 0) := by
  obtain ⟨hq, hk⟩ := hR (w' R) (mem_insert_of_mem _ (mem_insert_of_mem _ rfl))
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  rcases frequently_or_distrib.1 (Eventually.of_forall (f := atTop) fun n =>
    em (m n = l ∧ ∀ᶠ t in atTop, z n t ∈ lab l)).frequently with h1 | h1
  all_goals
    obtain ⟨ψ, hψ, h1⟩ := extraction_of_frequently_atTop
      (h1.and_eventually (H.tendsto_atTop.eventually_ge_atTop (2 * R + 3)))
    obtain ⟨φ, hφ, g, hg, v, hv, hzv, μ, hμ, h2⟩ := exists_labels (H.comp hψ.tendsto_atTop) hw hw'
      hlab hR hB (fun hφ => hb (hψ.comp hφ)) (fun n => hb0 _) h h' (fun n => hm0 _) (fun n => hm _)
      fun n => (h1 n).2
    have Hφ := (H.comp hψ.tendsto_atTop).comp hφ.tendsto_atTop
  · obtain ⟨n, hn⟩ := (hk.eventually_le_move hu hu0 (isTameFamily_right Hφ) hq
      (fun y hy => by simpa only [add_comm R] using Hφ.tendsto_shift R y hy) hlab hg hv hzv
      (isFlowOn_right Hφ) (fun n a b hab _ => integral_shift_le (Hφ.energy_le n) _ hab)
      (l := fun _ => l) (fun n => (tendsto_atTop_add_const_right atTop _ tendsto_id).eventually
        (h1 (φ n)).1.2) hμ).exists
    obtain ⟨β, hβ, h3⟩ := (h2 n).2 hn
    obtain ⟨k, hk⟩ := (h3.eventually_lt_const hβ).exists
    exact ⟨ψ (φ k), ⟨l, (h1 _).1.1.ge, (h1 _).1.2⟩, fun _ _ => hk⟩
  · obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (hμ.and (eventually_ge_atTop R))
    have hgz (n : ℕ) := isSmoothFamily_gauge (isFlowOn_right Hφ n).1 (hg n)
    have h3 (i : ℕ) := ((hlab.eventually_forall_mem hzv hgz hv (a := t₀) (b := t₀ + i)
      fun t ht => (ht₀ t ht.1).1).and (eventually_ge_atTop i)).exists
    choose k h3 h4 using h3
    have Hk := Hφ.comp (tendsto_atTop_mono h4 tendsto_id)
    obtain ⟨i, m₁, hm₁, h5⟩ := hk.exists_eventually_atTop hu hu0
      (q := fun i (_ : Unit) => p (ψ (φ (k i))) (R + c (ψ (φ (k i)))))
      (fun _ => isTameFamily_right Hk) (fun _ => hq)
      (fun _ y hy => by simpa only [add_comm R] using Hk.tendsto_shift R y hy)
      (ρ := fun n : ℕ => 1 / ((n : ℝ) + 1)) (fun _ => Nat.one_div_pos_of_nat)
      tendsto_one_div_add_atTop_nhds_zero_nat hlab
      (fun i => isBlend_const _ Nat.one_div_pos_of_nat.le) (a := fun _ => t₀) (c := fun i => t₀ + i)
      (l := fun i => hlab.move (g (k i))⁻¹ μ)
      (fun i => (isFlowOn_right Hk i).mono (Ici_subset_Ici.2 (ht₀ t₀ le_rfl).2))
      (fun i s t _ hst => integral_shift_le (Hk.energy_le i) _ hst)
      (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)) (fun i t ht => by
        have h5 := hlab.gaugeField_mem (inv_mem_gaugeGroup (hg (k i))) (h3 i t ht)
          (isSmoothField_slice (hgz (k i)) t)
        rwa [gaugeField_inv_gaugeField hu0 (hg (k i))] at h5)
    refine ⟨ψ (φ (k i)), ⟨m₁, hm₁.trans (h2 _).1, ?_⟩, fun h6 h7 => ((h1 _).1 ⟨h6, h7⟩).elim⟩
    simpa using (tendsto_atTop_add_const_right atTop (-c (ψ (φ (k i)))) tendsto_id).eventually h5

end Limits

end FurtherProofs.MonopoleKnot.SliceDatum
