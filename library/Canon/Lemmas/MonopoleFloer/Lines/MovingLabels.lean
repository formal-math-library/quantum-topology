/-
Labels along monopoles on moving cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TransferLimits
import Canon.Lemmas.MonopoleFloer.Lines.NearForms
import Canon.Lemmas.MonopoleFloer.Lines.NearStepLimits
import Canon.Lemmas.MonopoleFloer.Lines.PersistingLabels
import Canon.Lemmas.MonopoleFloer.Lines.StepWindows
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckJets

/-!
# Labels along short steps

Let the labels of pairs do not rise along the trajectories at one point of a family of data.  Then
they do not rise along the flows on the moving cylinders of short steps near this point, and not for
near perturbations.  For limits of such flows are trajectories where the frames rest, and flows on
shorter and shorter steps become trajectories everywhere.

## Main results

* `FurtherProofs.MonopoleKnot.eventually_isSmallForm_of_frame`: small one-forms in other frames.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_exists_le_of_isLineFlow`: short steps.
* `FurtherProofs.MonopoleKnot.DataPath.exists_exists_le_of_near`: near perturbations.
-/

open Filter Manifold MeasureTheory MonopoleFloer Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

section Frames

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **Small one-forms** are small in other frames, too. -/
theorem eventually_isSmallForm_of_frame
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ {n : ℕ} {c : Fin n → ℝ} {b}, IsSmallForm e ε c b →
      IsSmallForm e' ρ c b := by
  by_contra hcon
  obtain ⟨ε, hε, h1⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  push Not at h1
  choose n c b hb hb' using h1
  have h1 (i : ℕ) : ∃ (j k : ℕ) (t : ℝ), j + k ≤ ρ⁻¹ ∧
      ρ < fieldNorm e' k (timeDeriv j (fun s => (b i s, 0)) t) := by
    by_contra! h1
    exact hb' i ⟨(hb i).contMDiff, h1, (hb i).eq_zero⟩
  choose j k t hjk ht using h1
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h2 := tendsto_fieldNorm_of_frame he he' (l := atTop) (fun i => isSmoothField_slice
    (MonopoleFloer.isSmoothFamily_timeDeriv ⟨(hb i).contMDiff, contMDiff_const⟩ (j i)) (t i)) h0
      (fun m => by
        refine squeeze_zero' (.of_forall fun i => Real.sqrt_nonneg _) ?_
          (hε.mono_right nhdsWithin_le_nhds)
        filter_upwards [(tendsto_inv_nhdsGT_zero.comp hε).eventually_ge_atTop (ρ⁻¹ + m)] with i hi
        rw [sub_zero]
        refine (hb i).fieldNorm_timeDeriv_le _ _ _ (le_trans ?_ hi)
        linarith [hjk i, (k i).cast_nonneg (α := ℝ)]) ⌊ρ⁻¹⌋₊
  obtain ⟨i, hi⟩ := (h2.eventually_lt_const hρ).exists
  rw [sub_zero] at hi
  exact ((ht i).trans_le (fieldNorm_mono (Nat.le_floor
    (by linarith [hjk i, (j i).cast_nonneg (α := ℝ)])) _)).not_gt hi

end Frames

/-- Labels for one perturbation do not rise along the blends of the perturbation with itself. -/
private theorem KeepsLabels.const {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] [CompactSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {Λ : Type*} [Preorder Λ]
    {lab : Λ → Set (MonopoleFloer.Field Y)} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {n : ℕ} {E : ℝ} (h : KeepsLabels he u lab (fun _ : Unit => q) (fun _ => 1) n 0 E) {κ : Type*}
    [Fintype κ] (B : ℕ → ℝ) (n' : ℕ) : KeepsLabels he u lab (fun _ : κ => q) B n' 0 E where
  exists_mem {w x} hw hw1 hx hl := h.exists_mem (w := fun _ => 1) (fun _ => zero_le_one) (by simp)
    (by simpa [← Finset.sum_smul, hw1] using hx) hl
  exists_le {p z l} hp hz hE hl := by
    obtain ⟨c, w, hw, rfl⟩ := hp.exists_eq_sum he
    refine h.exists_le (isBlend_apply le_rfl (fun _ => zero_le_one) le_rfl ()) ?_ hE hl
    simpa only [← Finset.sum_smul, hw.sum_eq_one, one_smul] using hz

/-- Trajectories for perturbations which agree at their times. -/
private theorem IsFlowOn.congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    {p p' : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} {I : Set ℝ}
    {z : ℝ → MonopoleFloer.Field Y} (h : IsFlowOn he u p I z) (hp : ∀ t ∈ I, p t = p' t) :
    IsFlowOn he u p' I z :=
  ⟨h.1, fun t ht => hp t ht ▸ h.2 t ht⟩

/-- A perturbation becomes another one during one interval, with a small one-form. -/
private theorem isBlend_pair {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {B : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ t, f t ∈ Icc (0 : ℝ) 1) (hB : 1 ≤ B 0)
    (hfB : ∀ k t, |iteratedDeriv k f t| ≤ B k) {c : ℝ} (hc : ∀ t ∉ Icc c (c + 1), deriv f t = 0)
    {ρ : ℝ} {b : ℝ → Y → Fin 3 → ℝ} (hb : IsSmallForm e ρ ![-1, 0] b)
    (p q : MonopoleFloer.Field Y → MonopoleFloer.Field Y) :
    IsBlend e ![p, q] B 3 ρ fun t x => p x + f t • (q x - p x) + (b t, 0) := by
  refine ⟨![-1, 0, c], ![fun t => 1 - f t, f], b, ⟨Fin.forall_fin_two.2
    ⟨contDiff_const.sub hf, hf⟩, Fin.forall_fin_two.2 ⟨fun t => sub_nonneg.2 (hf0 t).2,
      fun t => (hf0 t).1⟩, fun t => by simp [Fin.sum_univ_two], Fin.forall_fin_two.2
        ⟨fun k t => ?_, hfB⟩, Fin.forall_fin_two.2 ⟨fun {t} ht => ?_, fun {t} ht => hc t (ht 2)⟩⟩,
    ⟨hb.contMDiff, hb.fieldNorm_timeDeriv_le, fun {t} ht => hb.eq_zero fun j => ?_⟩, fun t x => ?_⟩
  · obtain rfl | hk := Nat.eq_zero_or_pos k
    · rw [iteratedDeriv_zero]
      exact (abs_le.2 ⟨by linarith [(hf0 t).2], by linarith [(hf0 t).1]⟩ : |1 - f t| ≤ 1).trans hB
    · show |iteratedDeriv k (fun t => 1 - f t) t| ≤ B k
      rw [iteratedDeriv_const_sub hk, iteratedDeriv_neg, abs_neg]
      exact hfB k t
  · show deriv (fun t => 1 - f t) t = 0
    rw [deriv_const_sub, hc t (ht 2), neg_zero]
  · fin_cases j
    exacts [ht 0, ht 1]
  · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    module

/-- The smooth transition does not change outside the unit interval. -/
private theorem deriv_smoothTransition {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition t = 0 := by
  rcases not_and_or.1 ht with h | h
  · have h1 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := (eventually_lt_nhds (not_le.1 h)).mono
      fun τ hτ => Real.smoothTransition.zero_of_nonpos hτ.le
    rw [h1.deriv_eq, deriv_const]
  · have h1 : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := (eventually_gt_nhds (not_le.1 h)).mono
      fun τ hτ => Real.smoothTransition.one_of_one_le hτ.le
    rw [h1.deriv_eq, deriv_const]

/-- Subsequences tend to the same one-form. -/
private theorem SliceDatum.TendsToForm.comp {D : SliceDatum}
    {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} {w : D.Slice → Fin 3 → ℝ}
    (h : D.TendsToForm q w) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    D.TendsToForm (fun n => q (φ n)) w := by
  obtain ⟨E, i1, i2, i3, Q, ε, hε, h1⟩ := h
  exact ⟨E, i1, i2, i3, Q, ε ∘ φ, hε.comp hφ, fun n => h1 (φ n)⟩

section Datum

variable {D : SliceDatum} {Λ : Type*} [Preorder Λ] {lab : Λ → Set (MonopoleFloer.Field D.Slice)}
  (hlab : IsLabelling D.isLocalFrameOn D.field lab) {w : D.Slice → Fin 3 → ℝ}
  (hw : IsTame D.isLocalFrameOn D.field fun _ => (w, 0)) {E : ℝ}
  (hk : KeepsLabels D.isLocalFrameOn D.field lab (fun (_ : Unit) _ => (w, 0)) (fun _ => 1) 0 0 E)
  {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice} (hq : D.TendsToForm q w)
  {B : ℕ → ℝ} {N : ℕ} {ρ : ℕ → ℝ} (hρ0 : ∀ n, 0 < ρ n) (hρ : Tendsto ρ atTop (𝓝 0))
  {p : ℕ → ℝ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  (hp : ∀ n, IsBlend D.frame ![fun _ => (w, 0), q n] B N (ρ n) (p n))
  {z : ℕ → ℝ → MonopoleFloer.Field D.Slice} {l : ℕ → Λ} {a c : ℕ → ℝ}
  (hac : Tendsto (fun n => c n - a n) atTop atTop)
  (hl : ∀ n, ∀ t ∈ Icc (a n) (c n), z n t ∈ lab (l n))

include hw hq in
/-- The one-form and the perturbations tending to it. -/
private theorem SliceDatum.TendsToForm.isTameFamily_pair :
    (∀ i, IsTameFamily D.isLocalFrameOn D.field ⊤ fun n _ =>
      (![fun _ => (w, 0), q n] : Fin 2 → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
        i) ∧ ∀ i x, IsSmoothField x → Tendsto (fun n => fieldNorm D.frame 0
      ((![fun _ => (w, 0), q n] : Fin 2 → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice)
        i x - (w, 0))) atTop (𝓝 0) := by
  obtain ⟨h1, h2⟩ := hq.isTameFamily hw
  exact ⟨Fin.forall_fin_two.2 ⟨isTameFamily_const _ D.contMDiff_field D.field_ne_zero hw, h1⟩,
    Fin.forall_fin_two.2 ⟨fun x _ => by simp [fieldNorm_zero_right], h2⟩⟩

include hlab hw hk hq hρ0 hρ hp hac hl

/-- Labels shortly before the end of the times do not rise. -/
private theorem SliceDatum.TendsToForm.exists_frequently_mem {b : ℕ → ℝ}
    (hz : ∀ n, IsFlowOn D.isLocalFrameOn D.field (p n) (Icc (a n) (b n)) (z n))
    (hE : ∀ n, ∫ t in a n..b n, fieldNorm D.frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E)
    (hcb : ∀ n, c n ≤ b n) : ∃ C, ∀ K ≥ C, ∃ᶠ n in atTop, ∃ m ≤ l n, z n (b n - K) ∈ lab m := by
  obtain ⟨h1, h2⟩ := hq.isTameFamily_pair hw
  exact KeepsLabels.exists_frequently_mem D.contMDiff_field D.field_ne_zero h1 (fun _ => hw) h2 hρ0
    hρ hlab (hk.const B N) hp hz hE hac hcb hl

/-- Late labels do not rise. -/
private theorem SliceDatum.TendsToForm.exists_eventually_atTop
    (hz : ∀ n, IsFlowOn D.isLocalFrameOn D.field (p n) (Ici (a n)) (z n))
    (hE : ∀ n s t, a n ≤ s → s ≤ t →
      ∫ r in s..t, fieldNorm D.frame 0 (timeDeriv 1 (z n) r) ^ 2 ≤ E) :
    ∃ n, ∃ m ≤ l n, ∀ᶠ t in atTop, z n t ∈ lab m := by
  obtain ⟨h1, h2⟩ := hq.isTameFamily_pair hw
  exact KeepsLabels.exists_eventually_atTop D.contMDiff_field D.field_ne_zero h1 (fun _ => hw) h2
    hρ0 hρ hlab (hk.const B N) hp hz hE hac hl

end Datum

/-- The energy of a limit is at most that of the paths. -/
private theorem integral_le_of_tendsToPath {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {g : ℕ → Y → ℂ} {w : ℝ → MonopoleFloer.Field Y}
    (h : TendsToPath e univ (fun n t => gaugeField he u (g n) (z n t)) w)
    (hg : ∀ n, g n ∈ gaugeGroup Y) (hz : ∀ n, IsSmoothFamily (z n)) (hw : IsSmoothFamily w) {E : ℝ}
    (hE : ∀ n a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 (z n) t) ^ 2 ≤ E) {a b : ℝ}
    (hab : a ≤ b) : ∫ t in a..b, fieldNorm e 0 (timeDeriv 1 w t) ^ 2 ≤ E := by
  refine (intervalIntegral.integral_mono_interval le_rfl hab (le_add_of_nonneg_right zero_le_one)
    (ae_of_all _ fun _ => sq_nonneg _) (((continuous_fieldNorm_family he
      (MonopoleFloer.isSmoothFamily_timeDeriv hw 1) 0).pow 2).intervalIntegrable _ _)).trans
        (le_of_tendsto' (TendsToPath.tendsto_energy_of_gaugeField he hu hu0 hg (τ := fun _ => 0)
          (by simpa only [zero_add] using h) hz hw (mem_univ a) (mem_univ (b + 1)) (by linarith))
            fun n => hE n _ _ (by linarith))

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V} {Λ : Type*} [Preorder Λ]
  {lab : Λ → Set (MonopoleFloer.Field Y)}

/-- **Short steps do not raise labels**: exact trajectories on moving cylinders. -/
theorem exists_forall_exists_le_of_isLineFlow [MeasurableSpace Y] [BorelSpace Y] {t : V}
    (hlab : IsLabelling (P.isLocalFrameOn t) (P.datum t).field lab) {E : ℝ}
    (h : KeepsLabels (P.isLocalFrameOn t) (P.datum t).field lab
      (fun (_ : Unit) _ => (P.form t, 0)) (fun _ => 1) 0 0 E) :
    ∃ δ > 0, ∀ s s', ‖s - t‖ ≤ δ → ‖s' - t‖ ≤ δ →
      (∀ r ∈ ({s, s'} : Set V), ∀ m x, IsSmoothField x →
        (P.transfer r t x ∈ lab m ↔ x ∈ lab m)) → ∀ z l,
      (P.comp (TimeLine.step s s').contDiff).IsLineFlow
        (fun r _ => (P.form ((TimeLine.step s s').toFun r), 0)) univ z →
      (∀ a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0 (timeDeriv 1
        (fun r => P.transfer ((TimeLine.step s s').toFun r) t (z r)) r) ^ 2 ≤ E) →
      (∀ᶠ r in atBot, z r ∈ lab l) → ∃ m ≤ l, ∀ᶠ r in atTop, z r ∈ lab m := by
  have hM := BorelSpace.measurable_eq (α := Y)
  subst hM
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  by_contra! hcon
  choose s s' hs hs' hP z l hz hE hl hm using fun n : ℕ =>
    hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have h0 {s : ℕ → V} (hs : ∀ n : ℕ, ‖s n - t‖ ≤ 1 / ((n : ℝ) + 1)) : Tendsto s atTop (𝓝 t) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) hs
      tendsto_one_div_add_atTop_nhds_zero_nat)
  let L (n : ℕ) := TimeLine.step (s n) (s' n)
  let y (n : ℕ) (r : ℝ) : MonopoleFloer.Field Y := P.transfer ((L n).toFun r) t (z n r)
  have hy (n : ℕ) : IsSmoothFamily (y n) :=
    isSmoothFamily_transfer_comp (L n).contDiff contDiff_const (hz n).1
  have hyz {n : ℕ} {r : ℝ} (hr : r < -1 ∨ 1 < r) (m : Λ) : y n r ∈ lab m ↔ z n r ∈ lab m := by
    refine hP n _ ?_ m _ (isSmoothField_slice (hz n).1 r)
    obtain hr | hr := hr
    exacts [.inl ((L n).eq_left r hr), .inr ((L n).eq_right r hr)]
  choose c hc using fun n => eventually_atBot.1 (hl n)
  obtain ⟨n, m, hml, h1⟩ := HasFlowLimits.exists_eventually_atTop (Y := Y)
    (he := P.isLocalFrameOn t) (P.datum t).contMDiff_field (P.datum t).field_ne_zero
    (fun _ => P.isTame t) hlab h (z := y) (a := fun n => min (c n) (-2) - n)
    (c := fun n => min (c n) (-2)) (l := l) (fun ψ u hψ _ => by
      obtain ⟨φ, hφ, g, hg, w, hw, hφw⟩ := P.exists_tendsToPath_of_tendsto ((h0 hs).comp hψ)
        ((h0 hs').comp hψ) (fun n => hz (ψ n)) (fun n => hE (ψ n)) u
      exact ⟨φ, hφ, g, hg, _, w, isBlend_apply le_rfl (fun _ => zero_le_one) le_rfl (), hw,
        fun a b hab => integral_le_of_tendsToPath (he := P.isLocalFrameOn t)
          (z := fun n r => y (ψ (φ n)) (r + u (φ n)))
          (P.datum t).contMDiff_field (P.datum t).field_ne_zero hφw hg
          (fun n => isSmoothFamily_shift (hy (ψ (φ n))) _) hw.1 (fun n a b hab => by
            simp only [timeDeriv_shift (y (ψ (φ n))) (u (φ n))]
            exact (intervalIntegral.integral_comp_add_right (fun r => fieldNorm (P.frame t) 0
              (timeDeriv 1 (y (ψ (φ n))) r) ^ 2) _).trans_le (hE _ _ _ (by linarith))) hab, hφw⟩)
      hy (fun n a b _ => hE n a b) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
      fun n r hr => (hyz (.inl (by linarith [hr.2, min_le_right (c n) (-2)])) _).2
        (hc n r (hr.2.trans (min_le_left _ _)))
  refine hm n m hml ?_
  filter_upwards [h1, eventually_gt_atTop 1] with r hr hr1 using
    not_not.2 ((hyz (.inr hr1) m).1 hr)

/-- **Near trajectories on moving cylinders** do not raise labels, if the exact ones do not. -/
theorem exists_exists_le_of_near [MeasurableSpace Y] [BorelSpace Y] {t s s' : V}
    (hlab : ∀ r ∈ ({t, s, s'} : Set V), IsLabelling (P.isLocalFrameOn r) (P.datum r).field lab)
    (hP : ∀ r ∈ ({s, s'} : Set V), ∀ m x, IsSmoothField x →
      (P.transfer r t x ∈ lab m ↔ x ∈ lab m)) {E : ℝ}
    (hk : ∀ r ∈ ({s, s'} : Set V), KeepsLabels (P.isLocalFrameOn r) (P.datum r).field lab
      (fun (_ : Unit) _ => (P.form r, 0)) (fun _ => 1) 0 0 (4 * E))
    (hC : ∀ r ∈ ({s, s'} : Set V), ∀ x, IsSmoothField x →
      fieldNorm (P.frame r) 0 x ≤ 2 * fieldNorm (P.frame t) 0 (P.transfer r t x))
    (hst : ∀ z l, (P.comp (TimeLine.step s s').contDiff).IsLineFlow
        (fun r _ => (P.form ((TimeLine.step s s').toFun r), 0)) univ z →
      (∀ a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0 (timeDeriv 1
        (fun r => P.transfer ((TimeLine.step s s').toFun r) t (z r)) r) ^ 2 ≤ E) →
      (∀ᶠ r in atBot, z r ∈ lab l) → ∃ m ≤ l, ∀ᶠ r in atTop, z r ∈ lab m)
    {q q' : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : (P.datum s).TendsToForm q (P.form s)) (hq' : (P.datum s').TendsToForm q' (P.form s'))
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) {ε : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0)) {b : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hb : ∀ n, ∀ r ∈ ({t, s, s'} : Set V), IsSmallForm (P.frame r) (ε n) ![-1, 0] (b n))
    {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, (P.comp (TimeLine.step s s').contDiff).IsLineFlow
      (P.stepPerturbation s s' (q (ψ n)) (q' (ψ n)) (b n)) univ (z n))
    (hE : ∀ n a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0 (timeDeriv 1
      (fun r => P.transfer ((TimeLine.step s s').toFun r) t (z n r)) r) ^ 2 ≤ E) {l : ℕ → Λ}
    (hl : ∀ n, ∀ᶠ r in atBot, z n r ∈ lab (l n)) :
    ∃ n, ∃ m ≤ l n, ∀ᶠ r in atTop, z n r ∈ lab m := by
  have hM := BorelSpace.measurable_eq (α := Y)
  subst hM
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  replace hq := hq.comp hψ
  replace hq' := hq'.comp hψ
  obtain ⟨φ, hφ, g, hg, w, hw, hφw⟩ := P.exists_tendsToPath_of_near t hq hq'
    (tendsto_nhdsWithin_iff.2 ⟨hε, .of_forall hε0⟩) (fun n => hb n t (by simp)) hz hE
  set L := TimeLine.step s s'
  let Z (n : ℕ) (r : ℝ) : MonopoleFloer.Field Y := P.transfer (L.toFun r) t (z (φ n) r)
  let W (r : ℝ) : MonopoleFloer.Field Y := P.transfer (L.toFun r) t (w r)
  have hZs (n : ℕ) : IsSmoothFamily (Z n) :=
    isSmoothFamily_transfer_comp L.contDiff contDiff_const (hz _).1
  have hWs : IsSmoothFamily W := isSmoothFamily_transfer_comp L.contDiff contDiff_const hw.1
  choose B hB using SeibergWitten.HeegaardPlug.exists_abs_iteratedDeriv_smoothTransition_le
  have hgZ (n : ℕ) : IsSmoothFamily fun r => gaugeField (P.isLocalFrameOn t) (P.datum t).field (g n)
      (Z n r) := isSmoothFamily_gaugeField (P.isLocalFrameOn t)
        (P.datum t).contMDiff_field (P.datum t).field_ne_zero (hZs n) (G := fun _ => g n)
        ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
  have hs : s ∈ ({s, s'} : Set V) := by simp
  have hs' : s' ∈ ({s, s'} : Set V) := by simp
  have hLs {r : ℝ} (hr : r < 0) : L.toFun =ᶠ[𝓝 r] fun _ => s := by
    filter_upwards [eventually_lt_nhds hr] with τ hτ
    simp [L, TimeLine.step, Real.smoothTransition.zero_of_nonpos hτ.le]
  have hLs' {r : ℝ} (hr : 1 < r) : L.toFun =ᶠ[𝓝 r] fun _ => s' := by
    filter_upwards [eventually_gt_nhds hr] with τ hτ
    simp [L, TimeLine.step, Real.smoothTransition.one_of_one_le hτ.le]
  -- energies in the frames at the ends
  have hE' {r : V} (hr : r ∈ ({s, s'} : Set V)) {z : ℝ → MonopoleFloer.Field Y}
      (hz : IsSmoothFamily z) {a b : ℝ} (hab : a ≤ b)
      (hL : ∀ τ ∈ Icc a b, L.toFun =ᶠ[𝓝 τ] fun _ => r)
      (hE : ∫ τ in a..b, fieldNorm (P.frame t) 0 (timeDeriv 1
        (fun τ => P.transfer (L.toFun τ) t (z τ)) τ) ^ 2 ≤ E) :
      ∫ τ in a..b, fieldNorm (P.frame r) 0 (timeDeriv 1 z τ) ^ 2 ≤ 4 * E := by
    have hd {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) (r : V) :
        IntervalIntegrable (fun τ => fieldNorm (P.frame r) 0 (timeDeriv 1 z τ) ^ 2) volume a b :=
      ((continuous_fieldNorm_family (P.isLocalFrameOn r)
        (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) 0).pow 2).intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on hab (hd hz r) ((hd (isSmoothFamily_transfer_comp
      (P := P) L.contDiff (contDiff_const (c := t)) hz) t).const_mul 4) fun τ hτ => ?_).trans
        ((intervalIntegral.integral_const_mul _ _).trans_le
          (mul_le_mul_of_nonneg_left hE (by norm_num)))
    have h1 : timeDeriv 1 (fun τ => P.transfer (L.toFun τ) t (z τ)) τ =
        P.transfer r t (timeDeriv 1 z τ) := by
      rw [← timeDeriv_transfer hz]
      have h2 : (fun τ => P.transfer (L.toFun τ) t (z τ)) =ᶠ[𝓝 τ] fun τ => P.transfer r t (z τ) :=
        (hL τ hτ).mono fun τ hτ => by simp only [hτ]
      rw [timeDeriv_one, timeDeriv_one]
      exact Prod.ext (funext fun y => (h2.fun_comp fun x => x.1 y).deriv_eq)
        (funext fun y => (h2.fun_comp fun x => x.2 y).deriv_eq)
    have h2 := hC r hr _ (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz 1) τ)
    rw [h1]
    calc _ ≤ (2 * fieldNorm (P.frame t) 0 (P.transfer r t (timeDeriv 1 z τ))) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
      _ = _ := by ring
  -- the labels of the paths are those of the limit
  choose σ hσ hσ' using fun n =>
    (hlab t (by simp)).exists_gaugeField_mem (inv_mem_gaugeGroup (hg n))
  have hback {n : ℕ} {r : ℝ} {m : Λ} (hr : L.toFun r ∈ ({s, s'} : Set V))
      (h : gaugeField (P.isLocalFrameOn t) (P.datum t).field (g n) (Z n r) ∈ lab m) :
      z (φ n) r ∈ lab (σ n m) := by
    have h1 := hσ' n m _ h (isSmoothField_slice (hgZ n) r)
    have h2 : gaugeField (P.isLocalFrameOn t) (P.datum t).field (fun y => (g n y)⁻¹)
        (gaugeField (P.isLocalFrameOn t) (P.datum t).field (g n) (Z n r)) = Z n r :=
      gaugeField_inv_gaugeField (P.datum t).field_ne_zero (hg n) _
    rw [h2] at h1
    exact (hP _ hr _ _ (isSmoothField_slice (hz _).1 r)).1 h1
  have hlim {a b : ℝ} {m : Λ} (hab : ∀ r ∈ Icc a b, L.toFun r ∈ ({s, s'} : Set V) ∧ w r ∈ lab m) :
      ∀ᶠ n in atTop, ∀ r ∈ Icc a b, z (φ n) r ∈ lab (σ n m) := by
    filter_upwards [(hlab t (by simp)).eventually_forall_mem hφw hgZ hWs (a := a) (b := b) (l := m)
      fun r hr => (hP _ (hab r hr).1 _ _ (isSmoothField_slice hw.1 r)).2 (hab r hr).2]
      with n hn r hr
    exact hback (hab r hr).1 (hn r hr)
  have hε' (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) : Tendsto (fun n => ε (ψ n)) atTop (𝓝 0) :=
    hε.comp hψ
  -- the weights
  have hB0 : 1 ≤ B 0 := by simpa [Real.smoothTransition.one_of_one_le] using hB 0 1
  have hf0 (r : ℝ) : Real.smoothTransition r ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hpl (n : ℕ) : IsBlend (P.frame s) ![fun _ => (P.form s, 0), q (ψ n)] B 3 (ε n) fun r x =>
      (P.form s, 0) + Real.smoothTransition (-22 - r) • (q (ψ n) x - (P.form s, 0)) + (b n r, 0) :=
    isBlend_pair (f := fun r => Real.smoothTransition (-22 - r))
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
      (fun r => hf0 _) hB0 (fun k r => by
        rw [iteratedDeriv_comp_const_sub]
        simpa [abs_mul] using hB k _) (c := -23) (fun r hr => by
        rw [deriv_comp_const_sub, deriv_smoothTransition (fun h => hr
          ⟨by linarith [h.2], by linarith [h.1]⟩), neg_zero]) (hb n s (by simp)) _ _
  have hpr (n : ℕ) : IsBlend (P.frame s') ![fun _ => (P.form s', 0), q' (ψ n)] B 3 (ε n)
      fun r x => (P.form s', 0) + Real.smoothTransition (r - 22) • (q' (ψ n) x - (P.form s', 0)) +
        (b n r, 0) :=
    isBlend_pair (f := fun r => Real.smoothTransition (r - 22))
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
      (fun r => hf0 _) hB0 (fun k r => by
        rw [iteratedDeriv_comp_sub_const]
        exact hB k _) (c := 22) (fun r hr => by
        rw [deriv_comp_sub_const, deriv_smoothTransition fun h => hr
          ⟨by linarith [h.1], by linarith [h.2]⟩]) (hb n s' (by simp)) _ _
  -- the flows before and after the step
  have hzl (n : ℕ) : IsFlowOn (P.isLocalFrameOn s) (P.datum s).field (fun r x =>
      (P.form s, 0) + Real.smoothTransition (-22 - r) • (q (ψ n) x - (P.form s, 0)) + (b n r, 0))
      (Iio 0) (z n) :=
    (IsLineFlow.isFlowOn ((hz n).mono (subset_univ _)) fun r hr => hLs hr).congr fun r hr =>
      funext fun x => P.stepPerturbation_of_nonpos (mem_Iio.1 hr).le
  have hzr (n : ℕ) : IsFlowOn (P.isLocalFrameOn s') (P.datum s').field (fun r x =>
      (P.form s', 0) + Real.smoothTransition (r - 22) • (q' (ψ n) x - (P.form s', 0)) + (b n r, 0))
      (Ioi 1) (z n) :=
    (IsLineFlow.isFlowOn ((hz n).mono (subset_univ _)) fun r hr => hLs' hr).congr fun r hr =>
      funext fun x => P.stepPerturbation_of_one_le (mem_Ioi.1 hr).le
  have hwl : IsFlowOn (P.isLocalFrameOn s) (P.datum s).field (fun _ _ => (P.form s, 0)) (Iio 0)
      w :=
    (IsLineFlow.isFlowOn (hw.mono (subset_univ _)) fun r hr => hLs hr).congr fun r hr =>
      funext fun x => congrArg (fun s => (P.form s, 0)) (hLs hr).eq_of_nhds
  have hwE (a b : ℝ) (hab : a ≤ b) :
      ∫ r in a..b, fieldNorm (P.frame t) 0 (timeDeriv 1 W r) ^ 2 ≤ E :=
    integral_le_of_tendsToPath (he := P.isLocalFrameOn t) (z := Z) (P.datum t).contMDiff_field
      (P.datum t).field_ne_zero hφw hg hZs hWs (fun n => hE (φ n)) hab
  -- early times
  choose c hc using fun n => eventually_atBot.1 (hl (φ n))
  obtain ⟨C, hC⟩ := (hq.comp hφ.tendsto_atTop).exists_frequently_mem (D := P.datum s)
    (hlab s (by simp)) (P.isTame s) (hk s hs) (fun n => hε0 (φ n)) (hε' _ hφ.tendsto_atTop)
    (fun n => hpl (φ n)) (z := fun n => z (φ n)) (l := fun n => l (φ n))
    (a := fun n => min (c n) (-1) - n) (c := fun n => min (c n) (-1))
    (by simpa using tendsto_natCast_atTop_atTop (R := ℝ))
    (fun n r hr => hc n r (hr.2.trans (min_le_left _ _))) (b := fun _ => -1)
    (fun n => (hzl (φ n)).mono fun r hr => by simpa using hr.2.trans_lt neg_one_lt_zero)
    (fun n => hE' hs (hz (φ n)).1 (by linarith [min_le_right (c n) (-1), n.cast_nonneg (α := ℝ)])
      (fun r hr => hLs (by linarith [hr.2])) (hE (φ n) _ _ (by
        linarith [min_le_right (c n) (-1), n.cast_nonneg (α := ℝ)]))) fun n => min_le_right _ _
  obtain ⟨m₀, hm₀⟩ := KeepsLabels.exists_eventually_mem (Y := Y) (he := P.isLocalFrameOn s)
    (P.datum s).contMDiff_field (P.datum s).field_ne_zero
    (fun _ => P.isTame s) (hlab s (by simp)) (hk s hs)
    (isBlend_apply le_rfl (fun _ => zero_le_one) le_rfl ())
    (hwl.mono (I' := Iic (-1)) fun r hr => mem_Iio.2 ((mem_Iic.1 hr).trans_lt neg_one_lt_zero))
    (fun a b hab hb => hE' hs hw.1 hab (fun r hr => hLs (by linarith [hr.2])) (hwE a b hab)) (by
      filter_upwards [eventually_le_atBot (-1 - C), eventually_le_atBot (-1)] with r hrC hr k δ hδ
      have hL : L.toFun r = s := (hLs (by linarith)).eq_of_nhds
      have h1 (k : ℕ) : Tendsto (fun n => fieldNorm (P.frame t) k (gaugeField (P.isLocalFrameOn t)
          (P.datum t).field (g n) (Z n r) - W r)) atTop (𝓝 0) := by
        simpa only [zero_add] using TendsToPath.tendsto_fieldNorm_gaugeField (P.isLocalFrameOn t)
          (P.datum t).contMDiff_field (P.datum t).field_ne_zero hg (τ := fun _ => 0) (z := Z)
          (by simpa only [zero_add] using hφw) hZs hWs (mem_univ (r - 1)) (mem_univ (r + 1))
          (by linarith) (t := r) ⟨by linarith, by linarith⟩ k
      have h2 := tendsto_fieldNorm_of_frame (P.isLocalFrameOn t) (P.isLocalFrameOn s)
        (fun n => isSmoothField_transfer (isSmoothField_slice (hgZ n) r))
        (isSmoothField_transfer (isSmoothField_slice hWs r))
        (tendsto_fieldNorm_transfer P (P.isLocalFrameOn t) (tendsto_const_nhds (x := t))
          (tendsto_const_nhds (x := s)) (fun n => isSmoothField_slice (hgZ n) r)
          (isSmoothField_slice hWs r) h1) k
      obtain ⟨n, ⟨m, hm, hmz⟩, h3⟩ := ((hC (-1 - r) (by linarith)).and_eventually
        (h2.eventually_lt_const hδ)).exists
      rw [sub_sub_cancel] at hmz
      obtain ⟨ς, -, hς⟩ := (hlab t (by simp)).exists_gaugeField_mem (hg n)
      have h4 := isSmoothField_transfer (P := P) (s := t) (t := s) (isSmoothField_slice (hgZ n) r)
      refine ⟨ς m, _, (hP s hs _ _ h4).1 ?_, h4, ?_⟩
      · rw [transfer_transfer, transfer_self]
        exact hς m _ ((hP _ (hL.symm ▸ hs) m _ (isSmoothField_slice (hz _).1 r)).2 hmz)
          (isSmoothField_slice (hZs n) r)
      · have h5 : P.transfer t s (W r) = w r := by
          show P.transfer t s (P.transfer (L.toFun r) t (w r)) = w r
          rw [transfer_transfer, hL, transfer_self]
        rwa [h5] at h3)
  obtain ⟨r₀, hr₀, hr₀', hr₀C⟩ := (hm₀.and ((eventually_le_atBot (-1)).and
    (eventually_le_atBot (-1 - C)))).exists
  -- late times
  obtain ⟨m₁, hm₁, hm₁'⟩ := hst w m₀ hw hwE hm₀
  obtain ⟨r₁, hr₁⟩ := eventually_atTop.1 (hm₁'.and (eventually_ge_atTop 2))
  have h1 (i : ℕ) : ∃ᶠ n in atTop, ∃ m ≤ l (φ n), ∀ r ∈ Icc r₁ (r₁ + i), z (φ n) r ∈ lab m := by
    refine ((hC (-1 - r₀) (by linarith)).and_eventually ((hlim (a := r₀) (b := r₀) (m := m₀) ?_).and
      (hlim (a := r₁) (b := r₁ + i) (m := m₁) ?_))).mono fun n hn => ?_
    · intro r hr
      obtain rfl : r = r₀ := le_antisymm hr.2 hr.1
      exact ⟨by simp [(hLs (r := r) (by linarith)).eq_of_nhds], hr₀⟩
    · intro r hr
      obtain ⟨h1, h2⟩ := hr₁ r hr.1
      exact ⟨by simp [(hLs' (r := r) (by linarith)).eq_of_nhds], h1⟩
    · obtain ⟨⟨m, hm, hmz⟩, h1, h2⟩ := hn
      rw [sub_sub_cancel] at hmz
      exact ⟨σ n m₁, (hσ n hm₁).trans (((hlab s (by simp)).eq_of_mem (h1 r₀ ⟨le_rfl, le_rfl⟩)
        hmz).trans_le hm), h2⟩
  choose n hn hni using fun i => ((h1 i).and_eventually (eventually_ge_atTop i)).exists
  choose m hm hmz using hn
  have hn' : Tendsto (fun i => φ (n i)) atTop atTop :=
    hφ.tendsto_atTop.comp (tendsto_atTop_mono hni tendsto_id)
  obtain ⟨i, m', hm', h2⟩ := (hq'.comp hn').exists_eventually_atTop (D := P.datum s')
    (hlab s' (by simp)) (P.isTame s') (hk s' hs') (fun i => hε0 (φ (n i))) (hε' _ hn')
    (fun i => hpr (φ (n i))) (z := fun i => z (φ (n i))) (l := m) (a := fun _ => r₁)
    (c := fun i => r₁ + i) (by simpa using tendsto_natCast_atTop_atTop (R := ℝ)) hmz
    (fun i => (hzr _).mono fun r hr => mem_Ioi.2 (by linarith [mem_Ici.1 hr, (hr₁ r₁ le_rfl).2]))
    fun i a b ha hab => hE' hs' (hz _).1 hab (fun r hr => hLs' (by
      linarith [hr.1, (hr₁ r₁ le_rfl).2])) (hE _ _ _ hab)
  exact ⟨φ (n i), m', hm'.trans (hm i), h2⟩

end DataPath

end FurtherProofs.MonopoleKnot
