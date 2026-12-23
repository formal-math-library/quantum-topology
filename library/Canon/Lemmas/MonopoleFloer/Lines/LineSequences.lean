/-
The perturbations of sequences of lines that tend to a moving one-form.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LateFamilies
import Canon.Lemmas.MonopoleFloer.Lines.PlaceSequences
import Canon.Lemmas.MonopoleFloer.Lines.WeightedPaths

/-!
# Sequences of lines

The perturbations of a line lead from those of one datum to those of another one, and a one-form
moves. They are a weighted path. If the data tend to the one-forms at the ends of the line, then all
these perturbations are tame at once, and they tend to the moving one-form. So they are a sequence
that moves at one place only.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isWeightedPath_linePerturbation`: one line.
* `FurtherProofs.MonopoleKnot.SliceDatum.TendsToForm.isTameFamily_linePerturbation`,
  `FurtherProofs.MonopoleKnot.SliceDatum.TendsToForm.eventually_linePerturbation_sub_le`: late
  lines.
* `FurtherProofs.MonopoleKnot.DataPath.IsLineSequence.isPlaceSequence`: lines move at one place.
-/

open Filter Manifold MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

namespace DataPath

section Rest

variable {Y : Type} {w θ : ℝ → Y → Fin 3 → ℝ} {S : ℝ}
  {q q' : MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hS : 0 ≤ S)
  (hθS : ∀ t, S ≤ |t| → θ t = 0)
include hS hθS

/-- The perturbations of a line long before it moves. -/
theorem linePerturbation_eq_left (hwS : ∀ t ≤ -S, w t = w (-S)) {t : ℝ} (ht : t ≤ -(S + 1)) :
    linePerturbation w θ S q q' t = q := by
  funext x
  rw [linePerturbation, hwS t (by linarith), hθS t (le_abs.2 (.inr (by linarith))),
    smoothTransition.one_of_one_le (by linarith), smoothTransition.zero_of_nonpos (by linarith)]
  simp

/-- The perturbations of a line long after it has moved. -/
theorem linePerturbation_eq_right (hwS : ∀ t ≥ S, w t = w S) {t : ℝ} (ht : S + 1 ≤ t) :
    linePerturbation w θ S q q' t = q' := by
  funext x
  rw [linePerturbation, hwS t (by linarith), hθS t (le_abs.2 (.inl (by linarith))),
    smoothTransition.one_of_one_le (x := t - S) (by linarith),
    smoothTransition.zero_of_nonpos (by linarith)]
  simp

end Rest

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- **The perturbations of a line** are a weighted path. -/
theorem isWeightedPath_linePerturbation {X X' : (P.datum s).LabelledDatum lab a}
    {w θ : ℝ → Y → Fin 3 → ℝ} (hw : IsSmoothFunctionFamily w) (hθ : IsSmoothFunctionFamily θ)
    {S : ℝ} (hS : 1 ≤ S) (hwS : ∀ t ≤ -S, w t = w (-S)) (hwS' : ∀ t ≥ S, w t = w S)
    (hθS : ∀ t, S ≤ |t| → θ t = 0) :
    IsWeightedPath X X' (S + 1) (linePerturbation w θ S X.perturbation X'.perturbation) where
  one_le := by linarith
  eq_left t ht := linePerturbation_eq_left (by linarith) hθS hwS (by linarith)
  eq_right t ht := linePerturbation_eq_right (by linarith) hθS hwS' (by linarith)
  exists_eq_sum := by
    have h0 {t : ℝ} (ht : t ≤ 0) := smoothTransition.zero_of_nonpos ht
    have hl : ContDiff ℝ ∞ fun t => smoothTransition (-t - S) :=
      smoothTransition.contDiff.comp (by fun_prop)
    have hr : ContDiff ℝ ∞ fun t => smoothTransition (t - S) :=
      smoothTransition.contDiff.comp (by fun_prop)
    have hc (t : ℝ) : IsSmoothFunctionFamily fun _ : ℝ => w t :=
      hw.comp (contMDiff_const.prodMk contMDiff_snd)
    refine ⟨Bool, inferInstance, fun b => bif b then X.perturbation else X'.perturbation,
      fun b t => bif b then smoothTransition (-t - S) else smoothTransition (t - S),
      fun t => w t + θ t - (smoothTransition (-t - S) • w (-S) + smoothTransition (t - S) • w S),
      by simpa using ⟨X'.isTame, X.isTame⟩, by simpa using ⟨hr, hl⟩, ?_, ?_, fun t x => ?_⟩
    · simp only [Bool.forall_bool, cond_false, cond_true]
      exact ⟨fun t ht => h0 (by linarith [ht.2]), fun t ht => h0 (by linarith [ht.1])⟩
    · exact (ContMDiff.add hw hθ).sub (((hl.contMDiff.comp contMDiff_fst).smul (hc (-S))).add
        ((hr.contMDiff.comp contMDiff_fst).smul (hc S)))
    · have h1 (a b : ℝ) (u v : MonopoleFloer.Field Y) :
          (w t + θ t, 0) + (a • (u - (w (-S), 0)) + b • (v - (w S, 0))) =
            a • u + b • v + (w t + θ t - (a • w (-S) + b • w S), 0) := by
        refine Prod.ext ?_ (by simp)
        simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
        module
      rw [Fintype.sum_bool]
      exact h1 _ _ _ _

end DataPath

namespace SliceDatum

open DataPath

variable {D : SliceDatum} {w : ℝ → D.Slice → Fin 3 → ℝ} {S : ℝ}
  {q q' : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
  (h : D.TendsToForm q (w (-S))) (h' : D.TendsToForm q' (w S))
  {θ : ℕ → ℝ → D.Slice → Fin 3 → ℝ} (hθ : ∀ n, IsSmoothFunctionFamily (θ n))
  (hθS : ∀ n t, S ≤ |t| → θ n t = 0) (hθ0 : TendsToPath D.frame univ (fun n t => (θ n t, 0)) 0)
include h h' hθ hθS hθ0

/-- **The perturbations of late lines** are tame all at once. -/
theorem TendsToForm.isTameFamily_linePerturbation (hS : 0 ≤ S) (hw : IsSmoothFunctionFamily w)
    (hwS : ∀ t ≤ -S, w t = w (-S)) (hwS' : ∀ t ≥ S, w t = w S) :
    IsTameFamily D.isLocalFrameOn D.field ⊤ fun n => linePerturbation w (θ n) S (q n) (q' n) := by
  have hu := D.contMDiff_field
  have hu0 := D.field_ne_zero
  have h0 {t : ℝ} (ht : t ≤ 0) := smoothTransition.zero_of_nonpos ht
  have h1 {t : ℝ} (ht : 1 ≤ t) := smoothTransition.one_of_one_le ht
  obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := h
  obtain ⟨E', _, _, _, Q', ε', hε', hq'⟩ := h'
  convert ((isTameFamily_form_of_eq hu hu0 (Λ := ℝ) (tendsto_const_nhds (x := 0)) (b := fun _ => w)
    (hw.comp ((contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)) hS (fun _ => hwS)
      fun _ => hwS').add hu hu0 (isTameFamily_form_of_tendsToPath hθ hθS hθ0)).add hu hu0
        (((Q.isTameFamily (m := ⊤) hu hu0 hε).smul_of_eq hu hu0
          (β := fun t => smoothTransition (-t - S)) (R := S + 1) (a := 1) (b := 0)
            (smoothTransition.contDiff.comp (contDiff_neg.sub contDiff_const))
              (fun t ht => h1 (by linarith)) fun t ht => h0 (by linarith)).add hu hu0
                ((Q'.isTameFamily (m := ⊤) hu hu0 hε').smul_of_eq hu hu0
                  (β := fun t => smoothTransition (t - S)) (R := S + 1) (a := 0) (b := 1)
                    (smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
                      (fun t ht => h0 (by linarith)) fun t ht => h1 (by linarith))) using 1
  funext n t x
  rw [linePerturbation, hq, hq', add_sub_cancel_left, add_sub_cancel_left]
  exact congrArg (· + _) (Prod.ext rfl (add_zero _).symm)

/-- **The perturbations of late lines** are near the moving one-form, at all times. -/
theorem TendsToForm.eventually_linePerturbation_sub_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ n in atTop, ∀ t x, IsSmoothField x →
      fieldNorm D.frame 0 (linePerturbation w (θ n) S (q n) (q' n) t x - (w t, 0)) ≤
        ρ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1) := by
  have he := D.isLocalFrameOn
  obtain ⟨E, _, _, _, Q, ε, hε, hq⟩ := h
  obtain ⟨E', _, _, _, Q', ε', hε', hq'⟩ := h'
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_le
  obtain ⟨C', hC'⟩ := Q'.exists_fieldNorm_le
  have hθs (n : ℕ) : IsSmoothFamily fun t => ((θ n t, 0) : MonopoleFloer.Field D.Slice) :=
    ⟨hθ n, contMDiff_const⟩
  have h1 : Tendsto (fun n => |C| * ‖ε n‖ + |C'| * ‖ε' n‖) atTop (𝓝 0) := by
    simpa using (hε.norm.const_mul |C|).add (hε'.norm.const_mul |C'|)
  filter_upwards [h1.eventually_lt_const (half_pos hρ),
    hθ0.eventually_fieldNorm_le he hθs ⟨contMDiff_const, contMDiff_const⟩
      (mem_univ (-(|S| + 1))) (mem_univ (|S| + 1)) (by linarith [abs_nonneg S]) 0 (half_pos hρ)]
    with n hn hn' t x hx
  have hr0 : 0 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) := Real.sqrt_nonneg _
  set r := √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume D.frame) + 1
  have h2 : fieldNorm D.frame 0 (θ n t, 0) ≤ ρ / 2 := by
    by_cases ht : t ∈ Icc (-(|S| + 1)) (|S| + 1)
    · simpa using hn' t ht
    · rw [hθS n t]
      · exact (fieldNorm_zero_right 0).trans_le (half_pos hρ).le
      · by_contra! h3
        exact ht (abs_le.1 (by linarith [le_abs_self S]))
  have h3 {τ C ν : ℝ} {v : MonopoleFloer.Field D.Slice} (hv : IsSmoothField v)
      (h : fieldNorm D.frame 0 v ≤ C * ν * r) (hν : 0 ≤ ν) :
      fieldNorm D.frame 0 (smoothTransition τ • v) ≤ |C| * ν * r := by
    rw [fieldNorm_smul he 0 hv, abs_of_nonneg (smoothTransition.nonneg τ)]
    refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) (smoothTransition.le_one τ)).trans
      (h.trans ?_)
    gcongr
    exact le_abs_self C
  have h4 := Q.isSmoothField (ε n) hx
  have h5 := Q'.isSmoothField (ε' n) hx
  have h6 := isSmoothField_smul h4 (smoothTransition (-t - S))
  rw [linePerturbation, hq, hq', add_sub_cancel_left, add_sub_cancel_left, add_sub_right_comm,
    Prod.mk_sub_mk, add_sub_cancel_left, sub_zero]
  have h7 := fieldNorm_add_le he 0 (isSmoothField_slice (hθs n) t)
    (isSmoothField_add_smul h6 h5 (smoothTransition (t - S)))
  have h8 := fieldNorm_add_le he 0 h6 (isSmoothField_smul h5 (smoothTransition (t - S)))
  have h9 := h3 (τ := -t - S) h4 (hC (ε n) x hx) (norm_nonneg _)
  have h10 := h3 (τ := t - S) h5 (hC' (ε' n) x hx) (norm_nonneg _)
  nlinarith

end SliceDatum

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- **Sequences of lines** move at one place. -/
theorem IsLineSequence.isPlaceSequence {X X' : ℕ → (P.datum s).LabelledDatum lab a}
    {w : ℝ → Y → Fin 3 → ℝ} {S : ℝ} {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (h : IsLineSequence X X' w S p) (hS : 0 ≤ S) (hw : IsSmoothFunctionFamily w)
    (hwS : ∀ t ≤ -S, w t = w (-S)) (hwS' : ∀ t ≥ S, w t = w S) {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) (hc0 : ∀ n, 0 ≤ c n) {S' : ℝ} (hS' : S + 1 ≤ S') :
    IsPlaceSequence X X' w (fun _ => w S) S' c p := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨θ, hθ, hθ0, hp⟩ := h.exists_eq
  obtain rfl : p = fun n => linePerturbation w (θ n) S (X n).perturbation (X' n).perturbation :=
    funext₂ fun n t => funext (hp n t)
  have hr (n : ℕ) (t : ℝ) (ht : S' ≤ t) := linePerturbation_eq_right hS (hθ n).2 hwS'
    (q := (X n).perturbation) (q' := (X' n).perturbation) (t := t) (by linarith)
  have htame := h.tendsToForm_left.isTameFamily_linePerturbation h.tendsToForm_right
    (fun n => (hθ n).1) (fun n => (hθ n).2) hθ0 hS hw hwS hwS'
  exact {
    tendsToForm_left := by
      rw [hwS _ (by linarith)]
      exact h.tendsToForm_left
    tendsToForm_right := by
      rw [hwS' _ (by linarith), add_sub_cancel_right]
      exact h.tendsToForm_right
    isTameFamily := htame
    isTameFamily_shift := htame.shift_of_eventually_eq
      (htame.of_forall_eq (r := S' + 1) (q := fun n => (X' n).perturbation) fun n t ht =>
        hr n t (by linarith [ht.1])) fun a b => by
          filter_upwards [hc.eventually_ge_atTop (S' - a)] with n hn t ht
          exact hr n _ (by linarith [ht.1])
    tendsto_atTop := hc
    eventually_le {ρ} hρ := by
      simp only [add_sub_cancel_right]
      exact h.tendsToForm_left.eventually_linePerturbation_sub_le h.tendsToForm_right
        (fun n => (hθ n).1) (fun n => (hθ n).2) hθ0 hρ
    eq_left n t ht := linePerturbation_eq_left hS (hθ n).2 hwS (by linarith)
    eq_middle n t ht _ := (hr n t ht).trans (hr n S' le_rfl).symm
    isTame_middle n := (congrArg (IsTame _ _) (hr n S' le_rfl)).mpr (X' n).isTame
    eq_right n t ht := hr n t (by linarith [hc0 n]) }

end DataPath

end FurtherProofs.MonopoleKnot
