/-
Two paths of perturbations, one after the other, at later and later times.
-/
import Canon.Lemmas.MonopoleFloer.Lines.BlendLimits
import Canon.Lemmas.MonopoleFloer.Lines.LineSequences

/-!
# Joined lines

Paths of perturbations which tend to moving one-forms may be joined, one after the other. If the
second one comes later and later, the joined paths move at two places.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.IsLineSequence.isPlaceSequence_joinPath`
-/

open Filter Manifold MeasureTheory MonopoleFloer Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- Tame families at other times. -/
private theorem IsTameFamily.shift {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {m : ℕ∞}
    {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (hp : IsTameFamily he u m p)
    (r : ℝ) : IsTameFamily he u m fun n t => p n (t + r) where
  smooth n _ := hp.isSmoothFamily_shift n r
  apply_gaugeField n t := hp.apply_gaugeField n (t + r)
  linear_bound := hp.linear_bound.imp fun _ hB n t => hB n (t + r)
  covariant_bound R := (hp.covariant_bound R).imp fun C hC n s c z hc hz hR => by
    simpa only [add_assoc] using hC n (s + r) c z hc hz hR
  cauchy j s l z hj hjm hl hz h := by
    simpa only [add_assoc] using hp.cauchy j (s + r) l z hj hjm hl hz h

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {s : ℝ}
  {Λ : Type*} {A : Λ → ℝ} {lab : GradedLabel A → Set (MonopoleFloer.Field Y)} {a : ℝ}

/-- **Joined lines** move at two places. -/
theorem IsLineSequence.isPlaceSequence_joinPath [MeasurableSpace Y] [BorelSpace Y]
    {X X' X'' : ℕ → (P.datum s).LabelledDatum lab a} {w w' : ℝ → Y → Fin 3 → ℝ} {S S' : ℝ}
    {p p' : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (h : IsLineSequence X X' w S p) (h' : IsLineSequence X' X'' w' S' p') (hS : 0 ≤ S)
    (hS' : 0 ≤ S') (hw : IsSmoothFunctionFamily w) (hwS : ∀ t ≤ -S, w t = w (-S))
    (hwS' : ∀ t ≥ S, w t = w S) (hw' : IsSmoothFunctionFamily w')
    (hwS₁ : ∀ t ≤ -S', w' t = w' (-S')) (hwS₁' : ∀ t ≥ S', w' t = w' S') {c : ℕ → ℝ}
    (hc : Tendsto c atTop atTop) {T : ℝ} (hT : S + 1 < T) (hcT : ∀ n, T + S' + 1 < c n)
    {ε : ℕ → ℝ} (hε₀ : ∀ n, ε n ∈ Ioc 0 1) (hε : Tendsto ε atTop (𝓝 0))
    {ζ : ℕ → ℝ → Y → Fin 3 → ℝ}
    (hζ : ∀ n, IsSmallForm (P.frame s) (ε n) (fun _ : Fin 1 => 0) (ζ n)) {S₁ : ℝ}
    (hS₁ : S + S' + 1 ≤ S₁) (hcS : ∀ n, S₁ + S' + 1 ≤ c n) :
    IsPlaceSequence X X'' w w' S₁ c
      fun n t x => joinPath (p n) (p' n) T (c n) t x + (ζ n t, 0) := by
  borelize Y
  have he := (P.datum s).isLocalFrameOn
  have hu := (P.datum s).contMDiff_field
  have hu0 := (P.datum s).field_ne_zero
  have hc0 (n : ℕ) : 0 ≤ c n := by linarith [hcT n]
  have hp := h.isPlaceSequence hS hw hwS hwS' hc hc0 le_rfl
  have hp' := h'.isPlaceSequence hS' hw' hwS₁ hwS₁' hc hc0 le_rfl
  have hend {X X' : ℕ → (P.datum s).LabelledDatum lab a} {w : ℝ → Y → Fin 3 → ℝ} {S : ℝ}
      {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y} (h : IsLineSequence X X' w S p)
      (hS : 0 ≤ S) (hw : ∀ t ≥ S, w t = w S) (n : ℕ) {t : ℝ} (ht : S + 1 ≤ t) :
      p n t = (X' n).perturbation := by
    obtain ⟨θ, hθ, -, hp⟩ := h.exists_eq
    exact (funext (hp n t)).trans (linePerturbation_eq_right hS (hθ n).2 hw ht)
  have hl (n : ℕ) {t : ℝ} (ht : S + 1 ≤ t) := hend h hS hwS' n ht
  have hr (n : ℕ) {t : ℝ} (ht : t ≤ -(S' + 1)) := hp'.eq_left n t ht
  have hwt (t : ℝ) : IsSmoothField ((w t, 0) : MonopoleFloer.Field Y) :=
    ⟨hw.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
  have hwt' (t : ℝ) : IsSmoothField ((w' t, 0) : MonopoleFloer.Field Y) :=
    ⟨hw'.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
  have h0 : IsSmoothField (0 : MonopoleFloer.Field Y) := ⟨contMDiff_const, contMDiff_const⟩
  -- the end of the first line is the beginning of the second one
  have hww : w' (-S') = w S := by
    refine congrArg Prod.fst (eq_of_fieldNorm_sub_le_zero he (hwt' (-S')) (hwt S) (k := 0)
      (le_of_forall_pos_le_add fun ρ hρ => ?_))
    obtain ⟨n, h1, h2⟩ :=
      ((hp.eventually_le (half_pos hρ)).and (hp'.eventually_le (half_pos hρ))).exists
    have h3 := h1 (S + 1) 0 h0
    have h4 := h2 (-(S' + 1)) 0 h0
    have h5 := hp.isTameFamily.isSmoothField n (S + 1) h0
    rw [hl n le_rfl] at h3 h5
    rw [hr n le_rfl, hwS₁ _ (by linarith)] at h4
    rw [hwS' _ (by linarith)] at h3
    have h7 (y : (P.datum s).Slice) : ‖(0 : MonopoleFloer.Field Y).2 y‖ ^ 2 = 0 :=
      sq_eq_zero_iff.2 norm_zero
    simp only [h7, integral_zero, Real.sqrt_zero, zero_add, mul_one, add_sub_cancel_right] at h3 h4
    have h6 := fieldNorm_sub_le he (hwt' (-S')) h5 (hwt S) 0
    rw [fieldNorm_sub_comm he (hwt' (-S')) h5] at h6
    exact h6.trans ((add_le_add h4 h3).trans_eq ((add_halves ρ).trans (zero_add ρ).symm))
  have hζ0 (n : ℕ) {t : ℝ} (ht : 1 ≤ t) : ζ n t = 0 := funext fun y => by
    have h1 : IsClosed {t | ζ n t y = 0} := isClosed_eq ((hζ n).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const)) continuous_const
    exact h1.closure_subset_iff.2 (fun t ht => congrFun ((hζ n).eq_zero fun _ h =>
      (h.2.trans_eq (zero_add 1)).not_gt ht) y) (closure_Ioi (1 : ℝ) ▸ ht)
  have hζl (n : ℕ) (t : ℝ) : fieldNorm (P.datum s).frame 0 (ζ n t, 0) ≤ ε n := by
    have h1 := (hζ n).fieldNorm_timeDeriv_le 0 0 t (by simpa using (hε₀ n).1.le)
    have h2 : timeDeriv 0 (fun s => ((ζ n s, 0) : MonopoleFloer.Field Y)) t = (ζ n t, 0) := by
      simp only [timeDeriv, iteratedDeriv_zero]
    rwa [h2] at h1
  have hmid (n : ℕ) {t : ℝ} (ht : S₁ ≤ t) (ht' : t ≤ c n - (S' + 1)) :
      (fun x => joinPath (p n) (p' n) T (c n) t x + (ζ n t, 0)) = (X' n).perturbation := by
    have h1 : joinPath (p n) (p' n) T (c n) t = (X' n).perturbation := by
      unfold joinPath
      split_ifs
      exacts [hl n (by linarith), hr n (by linarith)]
    rw [h1, hζ0 n (by linarith)]
    exact funext fun x => add_zero _
  have hP : IsTameFamily he (P.datum s).field ⊤
      fun n t x => joinPath (p n) (p' n) T (c n) t x + (ζ n t, 0) := by
    have h1 (n : ℕ) (t : ℝ) : joinPath (p n) (p' n) T (c n) t =
        if t ≤ T then p n t else p' n (t - (c n + (S - S')) + (S - S')) := by
      rw [joinPath, sub_add_eq_sub_sub, sub_add_cancel]
    simp only [h1]
    exact (hp.isTameFamily.join hu hu0 (hp'.isTameFamily.shift (S - S')) (R := S + 1)
      (c := fun n => c n + (S - S')) hT (fun n => by linarith [hcT n])
        (tendsto_atTop_add_const_right _ _ hc) fun n t ht t' ht' =>
          (hl n ht.le).trans (hr n (by linarith)).symm).add hu hu0
            (isTameFamily_of_isSmallForm hu hu0 (fun n => (hε₀ n).1) (fun n => (hε₀ n).2) hε hζ)
  refine ⟨?_, ?_, hP, hP.shift_of_eventually_eq hp'.isTameFamily fun a b => ?_, hc,
    fun {ρ} hρ => ?_, fun n t ht => ?_, fun n t ht ht' => ?_, fun n => ?_, fun n t ht => ?_⟩
  · rw [hwS _ (by linarith)]
    exact h.tendsToForm_left
  · rw [hwS' S₁ (by linarith), hwS₁' S₁ (by linarith), hwS₁ (-S₁) (by linarith), hww,
      add_sub_cancel_left]
    exact h'.tendsToForm_right
  · filter_upwards [hc.eventually_gt_atTop (max T 1 - a)] with n hn t ht
    obtain ⟨h1, h2⟩ := max_lt_iff.1 (show max T 1 < t + c n by linarith [ht.1])
    funext x
    rw [joinPath, if_neg h1.not_ge, hζ0 n h2.le, add_sub_cancel_right]
    exact add_zero _
  · filter_upwards [hp.eventually_le (half_pos hρ), hp'.eventually_le (half_pos hρ),
      hε.eventually_le_const (half_pos hρ)] with n h1 h2 h3 t x hx
    have key {y : MonopoleFloer.Field Y} {v : Y → Fin 3 → ℝ} {r : ℝ} (hy : IsSmoothField y)
        (hv : IsSmoothField ((v, 0) : MonopoleFloer.Field Y)) (hr : 1 ≤ r)
        (h : fieldNorm (P.datum s).frame 0 (y - (v, 0)) ≤ ρ / 2 * r) :
        fieldNorm (P.datum s).frame 0 (y + (ζ n t, 0) - (v, 0)) ≤ ρ * r := by
      have h4 : IsSmoothField (y - (v, 0)) := ⟨hy.1.sub hv.1, hy.2.sub hv.2⟩
      have h5 : IsSmoothField ((ζ n t, 0) : MonopoleFloer.Field Y) :=
        ⟨(hζ n).contMDiff.comp (contMDiff_const.prodMk contMDiff_id), contMDiff_const⟩
      refine (congrArg (fieldNorm (P.datum s).frame 0) (add_sub_right_comm y _ _)).trans_le
        ((fieldNorm_add_le he 0 h4 h5).trans ((add_le_add h ((hζl n t).trans (h3.trans
          (le_mul_of_one_le_right (half_pos hρ).le hr)))).trans_eq ?_))
      rw [← add_mul, add_halves]
    have hr1 : 1 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.datum s).frame) + 1 :=
      le_add_of_nonneg_left (Real.sqrt_nonneg _)
    have h4 := h1 t x hx
    have h5 := h2 (t - c n) x hx
    rw [add_sub_cancel_right] at h4 h5
    unfold joinPath
    split_ifs with ht
    · rw [hwS₁ (t - c n) (by linarith [hcT n]), hwS₁ (-S₁) (by linarith), add_sub_cancel_right]
      exact key (hp.isTameFamily.isSmoothField n t hx) (hwt t) hr1 h4
    · rw [hwS₁ (-S₁) (by linarith), hww, hwS' t (by linarith), add_sub_cancel_left]
      exact key (hp'.isTameFamily.isSmoothField n _ hx) (hwt' _) hr1 h5
  · funext x
    rw [joinPath, if_pos (by linarith), hp.eq_left n t (by linarith), (hζ n).eq_zero fun _ h =>
      h.1.not_gt (by linarith)]
    exact add_zero _
  · exact (hmid n ht (by linarith)).trans (hmid n le_rfl (by linarith)).symm
  · exact (hmid n le_rfl (by linarith [hcS n])) ▸ (X' n).isTame
  · funext x
    rw [joinPath, if_neg (by linarith [hcT n]), hend h' hS' hwS₁' n (by linarith),
      hζ0 n (by linarith [hcT n])]
    exact add_zero _

end DataPath

end FurtherProofs.MonopoleKnot
