/-
Limits of flows on moving cylinders, for perturbations near the one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Lines.FlowLocalLimits
import Canon.Lemmas.MonopoleFloer.Lines.MovingLimits
import Canon.Lemmas.MonopoleFloer.Lines.NearForms
import Canon.Lemmas.MonopoleFloer.Lines.PathLocalLimits
import Canon.Lemmas.MonopoleFloer.Lines.StepPerturbation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.TemporalPaths
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckJets

/-!
# Limits of flows for near perturbations

On the cylinder of a short step along a path of data we look at flows of bounded energy.  Before and
after the step perturbations act which tend to the one-forms of the data.  Then, up to gauge
transformations, some of the flows converge to a flow for the one-forms alone.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_tendsToPath_of_near`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff Quaternion Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The gradient depends on the value of the perturbation only. -/
private theorem gradient_congr {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    {x : MonopoleFloer.Field Y} (h : q x = q' x) :
    MonopoleFloer.gradient he u q x = MonopoleFloer.gradient he u q' x := by
  simp only [MonopoleFloer.gradient, h]

/-- Over an interval of length one the norm of a small one-form is small. -/
private theorem IsSmallForm.pathNormNat_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {N : ℕ} {ρ : ℝ} {c : Fin N → ℝ}
    {b : ℝ → Y → Fin 3 → ℝ} (h : IsSmallForm e ρ c b) (hρ : 0 < ρ) {k : ℕ} (hk : k ≤ ρ⁻¹) (s : ℝ) :
    pathNormNat e k (fun t => (b (t + s), 0)) ≤ √(k + 1) * ρ := by
  rw [← Real.sqrt_sq hρ.le, ← Real.sqrt_mul (by positivity), pathNormNat]
  refine Real.sqrt_le_sqrt ((Finset.sum_le_card_nsmul _ _ (ρ ^ 2) fun j hj => ?_).trans_eq ?_)
  · have h1 (t : ℝ) : fieldNorm e (k - j) (timeDeriv j (fun t => (b (t + s), 0)) t) ≤ ρ := by
      refine (h.shift s).fieldNorm_timeDeriv_le j (k - j) t ?_
      rw [← Nat.cast_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]
      exact hk
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (C := ρ ^ 2)
      (f := fun t => fieldNorm e (k - j) (timeDeriv j (fun t => (b (t + s), 0)) t) ^ 2)
      measure_Icc_lt_top fun t _ => by
        rw [norm_pow, fieldNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1 t) 2
    refine (le_abs_self _).trans (h2.trans_eq ?_)
    simp
  · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ]

/-- Small one-forms which tend to zero are paths that tend to zero. -/
private theorem tendsToPath_of_isSmallForm {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {N : ℕ} {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop (𝓝[>] 0)) {c : ℕ → Fin N → ℝ} {b : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hb : ∀ n, IsSmallForm e (ρ n) (c n) (b n)) (s : ℝ) :
    TendsToPath e (Icc s (s + 1)) (fun n t => (b n t, 0)) 0 := by
  have h0 : IsSmoothFamily (0 : ℝ → MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have hs (n : ℕ) : IsSmoothFamily fun t => ((b n t, 0) : MonopoleFloer.Field Y) :=
    ⟨(hb n).contMDiff, contMDiff_const⟩
  refine (tendsToPath_iff he hs h0).2 fun a ha a' ha' k => ?_
  obtain ⟨C, hC⟩ := exists_pathNormNat_le he k
  have h1 : Tendsto (fun n => ENNReal.ofReal (√(k + 1) * ρ n)) atTop (𝓝 0) := by
    have h1 := (tendsto_nhdsWithin_iff.1 hρ).1.const_mul √(k + 1)
    rw [mul_zero] at h1
    simpa using ENNReal.tendsto_ofReal h1
  refine tendsto_zero_of_le_mul (C := C) ENNReal.coe_ne_top h1 ?_
  filter_upwards [(tendsto_nhdsWithin_iff.1 hρ).2,
    (tendsto_inv_nhdsGT_zero.comp hρ).eventually_ge_atTop (k : ℝ)] with n hn hk
  rw [show cylinderField (0 : ℝ → MonopoleFloer.Field Y) = 0 from rfl, sub_zero]
  refine (sobolevSize_mono (prod_mono_left (Icc_subset_Icc ha.1 ha'.2))).trans ?_
  rw [← sobolevSize_cylinderField_shift he (hs n)]
  exact ((hC _ (isSmoothFamily_shift (hs n) s)).2).trans (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal ((hb n).pathNormNat_le hn hk s)) _)

namespace SliceDatum.TendsToForm

variable {D : SliceDatum} {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  {w : D.Slice → Fin 3 → ℝ} (h : D.TendsToForm q w)
include h

/-- Subsequences tend to the same one-form. -/
private theorem comp {φ : ℕ → ℕ} (hφ : StrictMono φ) : D.TendsToForm (fun n => q (φ n)) w := by
  obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := h
  exact ⟨E, _, _, ‹_›, Q, ε ∘ φ, hε.comp hφ.tendsto_atTop, fun n => hq (φ n)⟩

/-- Blends of the perturbations and the one-form are a tame family. -/
private theorem isTameFamily_blend (hw : IsTame D.isLocalFrameOn D.field fun _ => (w, 0))
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hB : ∀ k, ∃ B : ℝ, ∀ r, |iteratedDeriv k β r| ≤ B) :
    IsTameFamily D.isLocalFrameOn D.field ⊤ fun n r x => (w, 0) + β r • (q n x - (w, 0)) := by
  obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := h
  simp only [hq, add_sub_cancel_left]
  exact (isTameFamily_const _ D.contMDiff_field D.field_ne_zero hw).add D.contMDiff_field
    D.field_ne_zero ((Q.isTameFamily D.contMDiff_field D.field_ne_zero hε).smul D.contMDiff_field
      D.field_ne_zero (fun _ => hβ) (fun k => (hB k).imp fun _ h _ => h)
        fun _ _ hu _ => ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hu⟩)

/-- At pairs with bounded spinors the perturbations tend to the one-form. -/
private theorem tendsto_fieldNorm_smul_sub {x : ℕ → MonopoleFloer.Field D.Slice}
    (hx : ∀ n, IsSmoothField (x n)) {B : ℝ}
    (hB : ∀ᶠ n in atTop, √(∫ y, ‖(x n).2 y‖ ^ 2 ∂frameVolume D.frame) ≤ B) (c : ℝ) :
    Tendsto (fun n => fieldNorm D.frame 0 (c • (q n (x n) - (w, 0)))) atTop (𝓝 0) := by
  obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := h
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  have h1 := ((hε.norm.const_mul |C|).mul_const (B + 1)).const_mul |c|
  rw [norm_zero, mul_zero, zero_mul, mul_zero] at h1
  refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_ h1
  filter_upwards [hB] with n hn
  rw [hq, add_sub_cancel_left,
    fieldNorm_smul D.isLocalFrameOn 0 (isSmoothField_apply (Q.isTame _).smooth (hx n))]
  refine mul_le_mul_of_nonneg_left ((hC _ _ (hx n)).trans ?_) (abs_nonneg c)
  gcongr
  exact le_abs_self C

end SliceDatum.TendsToForm

end FurtherProofs.MonopoleKnot

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {P : DataPath Y V}

/-- **While the frames rest** flows for perturbations that tend to one-forms have local limits. -/
private theorem hasLocalLimit_of_isFlowOn (t : V) {s : V}
    {q : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hq : (P.datum s).TendsToForm q (P.form s)) {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hB : ∀ k, ∃ B : ℝ, ∀ r, |iteratedDeriv k β r| ≤ B) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    {x : ℝ × Y} (hz : ∀ n, IsFlowOn (P.isLocalFrameOn s) (P.datum s).field
      (fun r y => (P.form s, 0) + β r • (q n y - (P.form s, 0))) (Icc (x.1 - 2) (x.1 + 2)) (z n))
    {E : ℝ} (hE : ∀ n, ∫ r in (x.1 - 2)..(x.1 + 2), fieldNorm (P.datum t).frame 0
      (timeDeriv 1 (fun r => P.transfer s t (z n r)) r) ^ 2 ≤ E) :
    (P.datum t).spinc.HasLocalLimit
      (fun n => (P.datum t).pathEquiv (0, fun r => P.transfer s t (z n r))) x := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hu := (P.datum s).contMDiff_field
  have hu0 := (P.datum s).field_ne_zero
  have hp : IsTameFamily (P.isLocalFrameOn s) (P.datum s).field ⊤ fun n r y =>
      (P.form s, 0) + β r • (q n y - (P.form s, 0)) := hq.isTameFamily_blend (P.isTame s) hβ hB
  obtain ⟨C, hC⟩ := P.exists_fieldNorm_le_transfer s t
  have hc {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w) (r : V) :=
    ((continuous_fieldNorm_family (P.isLocalFrameOn r)
      (MonopoleFloer.isSmoothFamily_timeDeriv hw 1) 0).pow 2)
  have hE' (n : ℕ) {a b : ℝ} (ha : x.1 - 2 ≤ a) (hb : b ≤ x.1 + 2) (hab : a ≤ b) :
      ∫ r in a..b, fieldNorm (P.frame s) 0 (timeDeriv 1 (z n) r) ^ 2 ≤ C ^ 2 * E := by
    have h1 (r : ℝ) : fieldNorm (P.frame s) 0 (timeDeriv 1 (z n) r) ^ 2 ≤ C ^ 2 *
        fieldNorm (P.frame t) 0 (timeDeriv 1 (fun r => P.transfer s t (z n r)) r) ^ 2 := by
      rw [timeDeriv_transfer (hz n).1, ← mul_pow]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hC _ (isSmoothField_slice
        (MonopoleFloer.isSmoothFamily_timeDeriv (hz n).1 1) r)) 2
    have h2 := hc (isSmoothFamily_transfer (P := P) (hz n).1 s t) t
    refine (intervalIntegral.integral_mono_on hab ((hc (hz n).1 s).intervalIntegrable _ _)
      ((h2.const_mul (C ^ 2)).intervalIntegrable _ _) fun r _ => h1 r).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((intervalIntegral.integral_mono_interval ha hab hb
      (.of_forall fun _ => sq_nonneg _) (h2.intervalIntegrable _ _)).trans (hE n)) (sq_nonneg C)
  obtain ⟨φ, hφ, g, hg, w, hw, h⟩ := hp.exists_tendsToPath (P.isLocalFrameOn s) hu hu0
    (J := Icc (x.1 - 1) (x.1 + 1)) isClosed_Icc ordConnected_Icc ⟨x.1, by simp, by simp⟩
    (E := fun _ _ => C ^ 2 * E) (fun n => (hz n).1) fun a ha b hb hab => .of_forall fun n =>
      ⟨(hz n).mono (Icc_subset_Icc (by linarith [ha.1]) (by linarith [hb.2])),
        hE' n (by linarith [ha.1]) (by linarith [hb.2]) (by linarith)⟩
  have h1 := h.transfer (P := P) (fun n => isSmoothFamily_gaugeField (P.isLocalFrameOn s) hu hu0
    (hz (φ n)).1 (G := fun _ => g n) ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2) hw t
      (c := x.1 - 1 / 2) (d := x.1 + 1 / 2) (by linarith) (by linarith)
  simp only [transfer_gaugeField] at h1
  exact SpincBundle.HasLocalLimit.of_comp hφ ((P.datum t).hasLocalLimit_of_tendsToPath
    (fun n => isSmoothFamily_transfer (hz (φ n)).1 s t) hg (isSmoothFamily_transfer hw s t) h1
      (x := x) ⟨by linarith, by linarith⟩)

/-- The spinors of paths which converge up to gauge transformations are bounded. -/
private theorem exists_spinor_le [MeasurableSpace Y] [BorelSpace Y] (s : V) {t : V} {r : ℝ}
    {σ : ℝ → V} (hσ : ContDiff ℝ ∞ σ) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsSmoothFamily (z n)) {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    {w : ℝ → MonopoleFloer.Field Y} (hw : IsSmoothFamily w)
    (h : TendsToPath (P.frame t) univ (fun n r => gaugeField (P.isLocalFrameOn t) (P.datum t).field
      (g n) (P.transfer (σ r) t (z n r))) w) :
    ∃ B : ℝ, ∀ᶠ n in atTop, √(∫ y, ‖(z n r).2 y‖ ^ 2 ∂frameVolume (P.frame s)) ≤ B := by
  obtain ⟨C, hC⟩ := P.exists_fieldNorm_le_transfer s t
  have hu0 := (P.datum t).field_ne_zero
  have hgv (n : ℕ) := isSmoothFamily_gaugeField (P.isLocalFrameOn t) (P.datum t).contMDiff_field hu0
    (isSmoothFamily_transfer_comp (P := P) hσ (contDiff_const (c := t)) (hz n)) (G := fun _ => g n)
      ((hg n).1.comp contMDiff_snd) fun _ => (hg n).2
  refine ⟨|C| * (1 + fieldNorm (P.frame t) 0 (w r)), ?_⟩
  filter_upwards [h.eventually_fieldNorm_le (P.isLocalFrameOn t) hgv hw (mem_univ (r - 1))
    (mem_univ (r + 1)) (by linarith) 0 one_pos] with n hn
  have hs (ψ : Y → ℍ[ℝ]) (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y) :
      fieldNorm e 0 (0, ψ) = √(∫ y, ‖ψ y‖ ^ 2 ∂frameVolume e) :=
    (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans
      (congrArg Real.sqrt ((fieldNorm_zero_sq _).trans (by simp)))
  have h1 := hC (0, (z n r).2) ⟨contMDiff_const, (isSmoothField_slice (hz n) r).2⟩
  have h2 : P.transfer s t (0, (z n r).2) = (0, (z n r).2) :=
    Prod.ext (funext fun y => by simp [transfer]) rfl
  have h3 := isSmoothField_slice (hgv n) r
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  have h5 := fieldNorm_sub_le (P.isLocalFrameOn t) h3 (isSmoothField_slice hw r) h0 0
  rw [sub_zero, sub_zero] at h5
  have h6 := (hs _ _).trans_le (sqrt_integral_spinor_le (P.isLocalFrameOn t) h3)
  have h7 : fieldNorm (P.frame t) 0 (0, (z n r).2) ≤ 1 + fieldNorm (P.frame t) 0 (w r) :=
    ((fieldNorm_zero_turnField (he := P.isLocalFrameOn t) hu0 (hg n) (0, (z n r).2)).symm.trans_le
      h6).trans (h5.trans (add_le_add (hn r ⟨by linarith, by linarith⟩) le_rfl))
  rw [h2, hs] at h1
  exact h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans
    (mul_le_mul_of_nonneg_left h7 (abs_nonneg C)))

omit [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] in
/-- Away from the step the small one-forms are zero. -/
private theorem eq_zero_of_isSmallForm [MeasurableSpace Y] [BorelSpace Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {ρ r : ℝ} {b : ℝ → Y → Fin 3 → ℝ}
    (hb : IsSmallForm e ρ ![-1, 0] b) (hr : 1 < |r|) : b r = 0 := by
  refine hb.eq_zero fun j hj => ?_
  fin_cases j <;> simp at hj <;> rcases lt_abs.1 hr with h | h <;> linarith

/-- Before and after a step the line rests. -/
private theorem step_eq {s s' : V} {r : ℝ} :
    (r < -1 → (TimeLine.step s s').toFun r = s ∧ deriv (TimeLine.step s s').toFun r = 0) ∧
      (1 < r → (TimeLine.step s s').toFun r = s' ∧ deriv (TimeLine.step s s').toFun r = 0) := by
  constructor <;> intro hr
  · have h : (TimeLine.step s s').toFun =ᶠ[𝓝 r] fun _ => s := (gt_mem_nhds hr).mono
      fun τ hτ => (TimeLine.step s s').eq_left τ hτ
    exact ⟨h.self_of_nhds, by rw [h.deriv_eq, deriv_const]⟩
  · have h : (TimeLine.step s s').toFun =ᶠ[𝓝 r] fun _ => s' := (lt_mem_nhds hr).mono
      fun τ hτ => (TimeLine.step s s').eq_right τ hτ
    exact ⟨h.self_of_nhds, by rw [h.deriv_eq, deriv_const]⟩

/-- The derivatives of a transition are bounded. -/
private theorem exists_iteratedDeriv_transition_le (c : ℝ) (k : ℕ) : ∃ B : ℝ, ∀ r,
    |iteratedDeriv k (fun r => smoothTransition (r - c)) r| ≤ B ∧
      |iteratedDeriv k (fun r => smoothTransition (-c - r)) r| ≤ B := by
  obtain ⟨B, hB⟩ := SeibergWitten.HeegaardPlug.exists_abs_iteratedDeriv_smoothTransition_le k
  refine ⟨B, fun r => ⟨?_, ?_⟩⟩
  · rw [iteratedDeriv_comp_sub_const]
    exact hB _
  · rw [iteratedDeriv_comp_const_sub]
    simpa [abs_mul] using hB (-c - r)

section Step

variable {t s s' : V} {q q' : ℕ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hq : (P.datum s).TendsToForm q (P.form s)) (hq' : (P.datum s').TendsToForm q' (P.form s'))
  {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) {b : ℕ → ℝ → Y → Fin 3 → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} (hz : ∀ n, (P.comp (TimeLine.step s s').contDiff).IsLineFlow
    (P.stepPerturbation s s' (q n) (q' n) (b n)) univ (z n))
include hq hq' hε hz

/-- Flows for near perturbations on one step have local limits. -/
private theorem hasLocalLimit_of_near [MeasurableSpace Y] [BorelSpace Y]
    (hb : ∀ n, IsSmallForm (P.frame t) (ε n) ![-1, 0] (b n)) {E : ℝ}
    (hE : ∀ n a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0 (timeDeriv 1
      (fun r => P.transfer ((TimeLine.step s s').toFun r) t (z n r)) r) ^ 2 ≤ E) (x : ℝ × Y) :
    (P.datum t).spinc.HasLocalLimit (fun n => (P.datum t).pathEquiv
      (0, fun r => P.transfer ((TimeLine.step s s').toFun r) t (z n r))) x := by
  have hM := BorelSpace.measurable_eq (α := Y)
  subst hM
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hσ := (TimeLine.step s s').contDiff
  rcases lt_or_ge |x.1| 20 with hx | hx
  · obtain ⟨h1, h2⟩ := abs_lt.1 hx
    refine P.hasLocalLimit_of_isLineFlow t (Λ := ℝ) (σ := fun _ => (TimeLine.step s s').toFun)
      (hσ.comp contDiff_snd) (fun _ => hσ) (l := fun _ => 0) tendsto_const_nhds
      (a := x.1 - 1 / 2) (c := x.1 - 1 / 2 + 1) (b := b) (fun n => (hb n).contMDiff)
      (tendsToPath_of_isSmallForm (P.isLocalFrameOn t) hε hb _) (fun n => (hz n).1)
      (.of_forall fun n => ⟨(hz n).1, fun r hr => ((hz n).2 r trivial).trans ?_⟩)
      (.of_forall fun n => hE n _ _ (by linarith)) ⟨by linarith, by linarith⟩
    have h3 : |r| ≤ 22 := abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩
    exact congrArg ((0, fun y => rateTerm ((P.comp hσ).rate r y) * (z n r).2 y) -
      (P.comp hσ).slope r (z n r) ·) (P.stepPerturbation_of_abs_le h3)
  have h1 (c : V) (n : ℕ) : (fun r => P.transfer c t (P.transfer ((TimeLine.step s s').toFun r) c
      (z n r))) = fun r => P.transfer ((TimeLine.step s s').toFun r) t (z n r) :=
    funext fun r => transfer_transfer
  rcases le_abs.1 hx with hx | hx
  · have h2 (n : ℕ) := ((hz n).mono (subset_univ (Icc (x.1 - 2) (x.1 + 2)))).isFlowOn_transfer
      (s := s') fun r hr => step_eq.2 (by linarith [hr.1])
    have h3 := hasLocalLimit_of_isFlowOn t hq' (β := fun r => smoothTransition (r - 22))
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
      (fun k => (exists_iteratedDeriv_transition_le 22 k).imp fun _ h r => (h r).1)
      (z := fun n r => P.transfer ((TimeLine.step s s').toFun r) s' (z n r)) (x := x)
      (fun n => ⟨(h2 n).1, fun r hr =>
        ((h2 n).2 r hr).trans (congrArg Neg.neg (gradient_congr ?_))⟩)
      (E := E) fun n => ?_
    · simpa only [h1] using h3
    · rw [P.stepPerturbation_of_one_le (by linarith [hr.1]),
        eq_zero_of_isSmallForm (hb n) (lt_abs.2 (.inl (by linarith [hr.1])))]
      exact add_zero _
    · have h4 := hE n (x.1 - 2) (x.1 + 2) (by linarith)
      rw [← h1 s' n] at h4
      exact h4
  · have h2 (n : ℕ) := ((hz n).mono (subset_univ (Icc (x.1 - 2) (x.1 + 2)))).isFlowOn_transfer
      (s := s) fun r hr => step_eq.1 (by linarith [hr.2])
    have h3 := hasLocalLimit_of_isFlowOn t hq (β := fun r => smoothTransition (-22 - r))
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
      (fun k => (exists_iteratedDeriv_transition_le 22 k).imp fun _ h r => (h r).2)
      (z := fun n r => P.transfer ((TimeLine.step s s').toFun r) s (z n r)) (x := x)
      (fun n => ⟨(h2 n).1, fun r hr =>
        ((h2 n).2 r hr).trans (congrArg Neg.neg (gradient_congr ?_))⟩)
      (E := E) fun n => ?_
    · simpa only [h1] using h3
    · rw [P.stepPerturbation_of_nonpos (by linarith [hr.2]),
        eq_zero_of_isSmallForm (hb n) (lt_abs.2 (.inr (by linarith [hr.2])))]
      exact add_zero _
    · have h4 := hE n (x.1 - 2) (x.1 + 2) (by linarith)
      rw [← h1 s n] at h4
      exact h4

/-- At the pairs of converging paths the perturbations tend to the one-forms. -/
private theorem tendsto_stepPerturbation [MeasurableSpace Y] [BorelSpace Y]
    (hb : ∀ n, IsSmallForm (P.frame t) (ε n) ![-1, 0] (b n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y) {w : ℝ → MonopoleFloer.Field Y}
    (hw : IsSmoothFamily w) (h : TendsToPath (P.frame t) univ (fun n r => gaugeField
      (P.isLocalFrameOn t) (P.datum t).field (g n)
        (P.transfer ((TimeLine.step s s').toFun r) t (z (φ n) r))) w) (r : ℝ) :
    Tendsto (fun n => fieldNorm (P.frame ((TimeLine.step s s').toFun r)) 0
      (P.stepPerturbation s s' (q (φ n)) (q' (φ n)) (b (φ n)) r (z (φ n) r) -
        (P.form ((TimeLine.step s s').toFun r), 0))) atTop (𝓝 0) := by
  have hM := BorelSpace.measurable_eq (α := Y)
  subst hM
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hs (c : V) := exists_spinor_le (P := P) c (r := r) (TimeLine.step s s').contDiff
    (fun n => (hz (φ n)).1) hg hw h
  have hzr (n : ℕ) := isSmoothField_slice (hz (φ n)).1 r
  rcases le_or_gt |r| 22 with hr | hr
  · have hv (n : ℕ) : IsSmoothFamily fun r => ((b (φ n) r, 0) : MonopoleFloer.Field Y) :=
      ⟨(hb _).contMDiff, contMDiff_const⟩
    have h1 (k : ℕ) : Tendsto (fun n => fieldNorm (P.frame t) k ((b (φ n) r, 0) - 0)) atTop
        (𝓝 0) := by
      have h2 := hε.comp hφ.tendsto_atTop
      refine squeeze_zero' (.of_forall fun _ => Real.sqrt_nonneg _) ?_
        (tendsto_nhdsWithin_iff.1 h2).1
      filter_upwards [(tendsto_inv_nhdsGT_zero.comp h2).eventually_ge_atTop (k : ℝ)] with n hn
      have h3 := (hb (φ n)).fieldNorm_timeDeriv_le 0 k r (by simpa using hn)
      simp only [timeDeriv, iteratedDeriv_zero] at h3
      exact (congrArg _ (sub_zero _)).trans_le h3
    refine (tendsto_fieldNorm_of_frame (P.isLocalFrameOn t) (P.isLocalFrameOn
      ((TimeLine.step s s').toFun r)) (fun n => isSmoothField_slice (hv n) r)
        ⟨contMDiff_const, contMDiff_const⟩ h1 0).congr fun n => congrArg _ ?_
    rw [P.stepPerturbation_of_abs_le hr, sub_zero, Prod.mk_sub_mk, add_sub_cancel_left, sub_zero]
  · rcases lt_abs.1 hr with hr' | hr'
    · obtain ⟨B, hB⟩ := hs s'
      refine ((hq'.comp hφ).tendsto_fieldNorm_smul_sub hzr hB (smoothTransition (r - 22))).congr
        fun n => ?_
      rw [P.stepPerturbation_of_one_le (by linarith), (step_eq.2 (by linarith)).1,
        eq_zero_of_isSmallForm (hb _) (by linarith)]
      exact congrArg _ (eq_sub_of_add_eq' (add_zero _).symm)
    · obtain ⟨B, hB⟩ := hs s
      refine ((hq.comp hφ).tendsto_fieldNorm_smul_sub hzr hB (smoothTransition (-22 - r))).congr
        fun n => ?_
      rw [P.stepPerturbation_of_nonpos (by linarith), (step_eq.1 (by linarith)).1,
        eq_zero_of_isSmallForm (hb _) (by linarith)]
      exact congrArg _ (eq_sub_of_add_eq' (add_zero _).symm)

end Step

variable (P)

theorem exists_tendsToPath_of_near [MeasurableSpace Y] [BorelSpace Y] (t : V) {s s' : V} {q q'}
    (hq : (P.datum s).TendsToForm q (P.form s)) (hq' : (P.datum s').TendsToForm q' (P.form s'))
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝[>] 0)) {b : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hb : ∀ n, IsSmallForm (P.frame t) (ε n) ![-1, 0] (b n)) {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, (P.comp (TimeLine.step s s').contDiff).IsLineFlow
      (P.stepPerturbation s s' (q n) (q' n) (b n)) univ (z n)) {E : ℝ}
    (hE : ∀ n a b, a ≤ b → ∫ r in a..b, fieldNorm (P.frame t) 0 (timeDeriv 1
      (fun r => P.transfer ((TimeLine.step s s').toFun r) t (z n r)) r) ^ 2 ≤ E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℕ → Y → ℂ, (∀ n, g n ∈ gaugeGroup Y) ∧
      ∃ w, (P.comp (TimeLine.step s s').contDiff).IsLineFlow
        (fun r _ => (P.form ((TimeLine.step s s').toFun r), 0)) univ w ∧
        TendsToPath (P.frame t) univ (fun n r => gaugeField (P.isLocalFrameOn t) (P.datum t).field
          (g n) (P.transfer ((TimeLine.step s s').toFun r) t (z (φ n) r)))
            (fun r => P.transfer ((TimeLine.step s s').toFun r) t (w r)) := by
  have hM := BorelSpace.measurable_eq (α := Y)
  subst hM
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have hσ := (TimeLine.step s s').contDiff
  have hv (n : ℕ) : IsSmoothFamily fun r => P.transfer ((TimeLine.step s s').toFun r) t (z n r) :=
    isSmoothFamily_transfer_comp hσ contDiff_const (hz n).1
  obtain ⟨φ, hφ, g, hg, w, hw, h⟩ := (P.datum t).exists_tendsToPath_of_hasLocalLimit hv
    fun φ hφ x => hasLocalLimit_of_near (hq.comp hφ) (hq'.comp hφ)
      (hε.comp hφ.tendsto_atTop) (fun n => hz (φ n)) (fun n => hb (φ n)) (fun n => hE (φ n)) x
  refine ⟨φ, hφ, g, hg, fun r => P.transfer t ((TimeLine.step s s').toFun r) (w r),
    isLineFlow_of_tendsToPath (fun n => hz (φ n)) hg hw h
      (tendsto_stepPerturbation hq hq' hε hz hb hφ hg hw h), ?_⟩
  · have h1 : w = fun r => P.transfer ((TimeLine.step s s').toFun r) t
        (P.transfer t ((TimeLine.step s s').toFun r) (w r)) :=
      funext fun r => ((transfer_transfer (P := P)).trans transfer_self).symm
    exact (congrArg (TendsToPath (P.frame t) univ _) h1).mp h

end FurtherProofs.MonopoleKnot.DataPath
