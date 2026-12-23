/-
The linearised monopole equations on short slow moving cylinders.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TransferBounds
import Canon.Lemmas.MonopoleFloer.Lines.GradedLabels
import Canon.Lemmas.MonopoleFloer.Lines.Moving
import Canon.Lemmas.MonopoleFloer.Stable.BoundedDerivatives
import Canon.Lemmas.MonopoleFloer.Stable.NearDerivatives
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Linear.TermNorm
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.FieldOperators

/-!
# The linearised equations on short slow lines

The perturbations at the ends of a moving cylinder may tend to one-forms.  Their derivatives are
then small operators at all fields whose slices are bounded up to gauge transformations.  So if the
metric moves little and slowly, then the linearised equations at a field near a nondegenerate
monopole are near the constant operator of this monopole.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.eventually_exists_isTermDeriv`: the perturbations.
* `FurtherProofs.MonopoleKnot.DataPath.exists_norm_fieldOperator_sub_le`: the linearised
  equations.
-/

open scoped ContDiff Manifold NNReal
open Filter MonopoleFloer

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.MonopoleKnot.DataPath

open InstantonKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] (P : DataPath Y)
  {s s' : ℝ} (L : TimeLine s s') (c : (P.datum s).Change) (c' : (P.datum s').Change)

private theorem symm_pathEquiv_translate (u : ℝ × Y → PairSpace) (r a t : ℝ) :
    ((P.datum r).pathEquiv.symm fun p => u (translate Y a p)).2 t =
      (P.comp L.contDiff).slice u (t + a) := by
  rw [pathEquiv_datum (P := P.comp L.contDiff) (Q := P) rfl r 0]
  exact congrArg (fun z => z.2 t) (((P.comp L.contDiff).datum 0).pathEquiv_symm_translate u a)

/-- The slices at the first end are those of the moving cylinder. -/
theorem slice_endTerm_inl (u : ℝ × Y → PairSpace) (t : ℝ) :
    (((P.toLine L).change c c').ends.endTerm (.inl ())).slice u t =
      (P.comp L.contDiff).slice u (t + -(L.bound + 20)) := by
  refine Eq.trans (congrArg (fun v => ((P.datum s).pathEquiv.symm v).2 t) (funext fun p => ?_))
    (symm_pathEquiv_translate P L u s (-(L.bound + 20)) t)
  exact congrArg u (Prod.ext (show p.1 + -1 * 20 + -1 * L.bound = p.1 + -(L.bound + 20) by ring)
    rfl)

/-- The slices at the second end are those of the moving cylinder. -/
theorem slice_endTerm_inr (u : ℝ × Y → PairSpace) (t : ℝ) :
    (((P.toLine L).change c c').ends.endTerm (.inr ())).slice u t =
      (P.comp L.contDiff).slice u (t + (L.bound + 20)) := by
  refine Eq.trans (congrArg (fun v => ((P.datum s').pathEquiv.symm v).2 t) (funext fun p => ?_))
    (symm_pathEquiv_translate P L u s' (L.bound + 20) t)
  exact congrArg u (Prod.ext (show p.1 + 1 * 20 + 1 * L.bound = p.1 + (L.bound + 20) by ring) rfl)

/-- The derivatives of perturbations which tend to a one-form are small on bounded sets. -/
theorem eventually_fieldNorm_fieldDerivative_le {r : ℝ} {w : Y → Fin 3 → ℝ}
    {q : ℕ → MonopoleFloer.Field (P.datum r).Slice → MonopoleFloer.Field (P.datum r).Slice}
    (hq : (P.datum r).TendsToForm q w) (t R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ x : MonopoleFloer.Field (P.datum r).Slice, IsSmoothField x →
      (∃ g ∈ gaugeGroup Y, fieldNorm (P.datum t).frame 7 (gaugeField (P.datum t).isLocalFrameOn
        (P.datum t).field g (P.transfer r t x)) ≤ R) → ∀ v, IsSmoothField v →
          fieldNorm (P.datum r).frame 0 (fieldDerivative (q n) ![v] x) ≤
            η * fieldNorm (P.datum r).frame 0 v := by
  obtain ⟨E, _, _, _, Q, ε, hε, hqε⟩ := hq
  obtain ⟨A, hA⟩ := P.exists_supSize_transfer_le t r 3
  obtain ⟨B, hB⟩ := exists_supSize_le_fieldNorm (P.datum t).isLocalFrameOn 3
  obtain ⟨C, hC⟩ := Q.exists_fieldNorm_fieldDerivative_le_of_supSize (A * (B * R.toNNReal))
  have h1 := hε.norm.const_mul C
  rw [norm_zero, mul_zero] at h1
  filter_upwards [h1.eventually_le_const hη] with n hn x hx ⟨g, hg, hgx⟩ v hv
  have h2 : fieldDerivative (q n) ![v] x = fieldDerivative (Q.map (ε n)) ![v] x := by
    rw [funext (hqε n)]
    exact Prod.ext (funext fun _ => deriv_const_add _) (funext fun _ => deriv_const_add _)
  have hd := SeibergWitten.contMDiff_direction (P.datum r).isLocalFrameOn (P.datum r).field
    (P.datum r).contMDiff_field (P.datum r).field_ne_zero
  have hy := isSmoothField_gaugeField (he := (P.datum r).isLocalFrameOn) hd hg hx
  refine (congrArg (fieldNorm (P.datum r).frame 0) h2).trans_le
    (fieldNorm_fieldDerivative_le_of_gaugeField (Q.isTame _) (P.datum r).contMDiff_field
      (P.datum r).field_ne_zero hg hx (fun v hv => (hC _ hy ?_ _ v hv).trans
        (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _))) hv)
  have h3 := P.transfer_gaugeField (s := r) (t := t) (x := x) g
  have h4 := isSmoothField_transfer (P := P) (s := r) (t := t)
    (x := gaugeField (P.isLocalFrameOn r) (P.datum r).field g x) hy
  have h5 := hA _ h4
  rw [transfer_transfer, transfer_self] at h5
  refine h5.trans ?_
  rw [ENNReal.coe_mul, ENNReal.coe_mul]
  exact mul_le_mul_right ((hB _ h4).1.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal
    ((congrArg (fieldNorm (P.datum t).frame 7) h3).trans_le hgx)) _)) _

/-- Bounds up to gauge transformations do not depend on the gauge. -/
private theorem exists_fieldNorm_gaugeField_le {r t R : ℝ}
    {x y : MonopoleFloer.Field (P.datum r).Slice} {g : Y → ℂ} (hg : g ∈ gaugeGroup Y)
    (hy : y = gaugeField (P.datum r).isLocalFrameOn (P.datum r).field g x)
    (h : ∃ g ∈ gaugeGroup Y, fieldNorm (P.datum t).frame 7 (gaugeField (P.datum t).isLocalFrameOn
      (P.datum t).field g (P.transfer r t y)) ≤ R) :
    ∃ g ∈ gaugeGroup Y, fieldNorm (P.datum t).frame 7 (gaugeField (P.datum t).isLocalFrameOn
      (P.datum t).field g (P.transfer r t x)) ≤ R := by
  obtain ⟨g', hg', h⟩ := h
  have h1 := P.transfer_gaugeField (s := r) (t := t) (x := x) g
  rw [hy] at h
  exact ⟨_, mul_mem_gaugeGroup hg hg', (congrArg (fieldNorm (P.datum t).frame 7)
    ((gaugeField_gaugeField (he := (P.datum t).isLocalFrameOn) (P.datum t).field_ne_zero hg' hg
      _).symm.trans (congrArg (gaugeField _ _ g') h1.symm))).trans_le h⟩

/-- **The derivatives of perturbations near one-forms** at the ends of moving cylinders are small
operators, at all fields whose slices are bounded up to gauge transformations. -/
theorem eventually_exists_isTermDeriv {w w' : Y → Fin 3 → ℝ}
    {q : ℕ → MonopoleFloer.Field (P.datum s).Slice → MonopoleFloer.Field (P.datum s).Slice}
    (hq : (P.datum s).TendsToForm q w)
    {q' : ℕ → MonopoleFloer.Field (P.datum s').Slice → MonopoleFloer.Field (P.datum s').Slice}
    (hq' : (P.datum s').TendsToForm q' w') (t R : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ (L : TimeLine s s') (c : (P.datum s).Change) (c' : (P.datum s').Change),
      c.perturbation = q n → c'.perturbation = q' n → ∀ {F : (P.line L).Family Unit}
        {ζ : ℝ × Y → PairSpace},
        F.equation () = (((P.toLine L).change c c').equation 1).add (fun _ => ζ) →
        ∀ {u v : ℝ × Y → PairSpace}, (P.line L).theory.IsField u →
          IsGaugeEquivalent (P.lineFrame L) u v →
          (∀ τ, L.bound < |τ| → ∃ g ∈ gaugeGroup Y, fieldNorm (P.datum t).frame 7
            (gaugeField (P.datum t).isLocalFrameOn (P.datum t).field g
              (P.transfer (L.toFun τ) t ((P.comp L.contDiff).slice v τ))) ≤ R) →
          ∃ B, F.IsTermDeriv () u B ∧ ‖B‖ ≤ η := by
  have hη4 : 0 < η / 4 := by positivity
  filter_upwards [P.eventually_fieldNorm_fieldDerivative_le hq t R hη4,
    P.eventually_fieldNorm_fieldDerivative_le hq' t R hη4]
    with n h1 h2 L c c' hc hc' F ζ hF u v hu ⟨g, hg, hg1, hgv⟩ hR
  let W := ((P.toLine L).change c c').ends
  have h3 (v : ℝ × Y → PairSpace) : F.term () v = (P.toLine L).base + ζ +
      ∑ k, (W.endTerm k).term (W.endTerm k).weight v :=
    (congrFun (congrArg Equation.term hF) v).trans ((add_assoc _ _ _).trans (add_comm _ _))
  have h4 (k : Unit ⊕ Unit) (τ : ℝ) (hτ : τ ∈ (W.endTerm k).times) (x) (hx : IsSmoothField x) :
      |(W.endTerm k).weight τ| * fieldNorm (W.endTerm k).datum.frame 0 (fieldDerivative
        (W.endTerm k).datum.perturbation ![x] ((W.endTerm k).slice u τ)) ≤
          η / 4 * fieldNorm (W.endTerm k).datum.frame 0 x := by
    refine (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      ((abs_of_nonneg (Real.smoothTransition.nonneg _)).trans_le
        (Real.smoothTransition.le_one _))).trans ?_
    have h5 := (W.endTerm k).isSmoothField_slice hu.1 hτ
    have hs := (congrArg (fun v => (W.endTerm k).slice v τ) hgv).symm.trans
      ((W.endTerm k).slice_gauge (u := u) hg hτ)
    have hgs := (W.endTerm k).mem_gaugeGroup hg hg1 hτ
    have h6 := ((W.toEnd k).mem_times τ).1 hτ
    have h0 := L.one_le_bound
    rcases k with k | k
    · have h7 : τ + -(L.bound + 20) < -L.bound := by linarith [show 0 < -1 * τ from h6]
      have h8 := hR (τ + -(L.bound + 20)) (lt_abs.2 (.inr (by linarith)))
      rw [L.eq_left _ h7, ← P.slice_endTerm_inl L c c'] at h8
      exact (congrArg (fun q => fieldNorm (P.datum s).frame 0 (fieldDerivative q ![x] _))
        hc).trans_le (h1 _ h5 (P.exists_fieldNorm_gaugeField_le hgs hs h8) x hx)
    · have h7 : L.bound < τ + (L.bound + 20) := by linarith [show 0 < 1 * τ from h6]
      have h8 := hR (τ + (L.bound + 20)) (lt_abs.2 (.inl h7))
      rw [L.eq_right _ h7, ← P.slice_endTerm_inr L c c'] at h8
      exact (congrArg (fun q => fieldNorm (P.datum s').frame 0 (fieldDerivative q ![x] _))
        hc').trans_le (h2 _ h5 (P.exists_fieldNorm_gaugeField_le hgs hs h8) x hx)
  obtain ⟨B, hB, hB'⟩ := SpincBundle.Family.exists_isTermDeriv_norm_le_card (P := F)
    (c := ⟨η / 4, hη4.le⟩) _ h3 hu.1 h4
  refine ⟨B, hB, hB'.trans_eq ?_⟩
  rw [Fintype.card_sum, Fintype.card_unit]
  show ((1 + 1 : ℕ) : ℝ) * (2 * (η / 4)) = η
  push_cast
  ring

/-- **The linearised equations on short slow lines** near a nondegenerate monopole are near the
constant operator of this monopole. -/
theorem exists_norm_fieldOperator_sub_le (t : ℝ) {x : MonopoleFloer.Field (P.datum t).Slice}
    (hx : (P.datum t).IsNondegenerate x) {η : ℝ} (hη : 0 < η) : ∃ ρ > (0 : ℝ), ∀ {s s' : ℝ}
      {w w' : Y → Fin 3 → ℝ}
      {q : ℕ → MonopoleFloer.Field (P.datum s).Slice → MonopoleFloer.Field (P.datum s).Slice}
      {q' : ℕ → MonopoleFloer.Field (P.datum s').Slice → MonopoleFloer.Field (P.datum s').Slice},
      (P.datum s).TendsToForm q w → (P.datum s').TendsToForm q' w' → ∀ R : ℝ, ∀ᶠ n in atTop,
      ∀ (L : TimeLine s s') (c : (P.datum s).Change) (c' : (P.datum s').Change),
      c.perturbation = q n → c'.perturbation = q' n → ∀ {F : (P.line L).Family Unit}
        {ζ : ℝ × Y → PairSpace},
        F.equation () = (((P.toLine L).change c c').equation 1).add (fun _ => ζ) →
        ∀ {δ : ℝ≥0} (h : (P.datum t).spinc.pairs.IsNear (P.line L).pairs δ), δ ≤ ρ →
        ∀ {u v : ℝ × Y → PairSpace}, (P.line L).theory.IsField u →
          (∀ p, ‖u p - (P.datum t).pathEquiv (0, fun _ => x) p‖ ≤ ρ) →
          IsGaugeEquivalent (P.lineFrame L) u v →
          (∀ τ, L.bound < |τ| → ∃ g ∈ gaugeGroup Y, fieldNorm (P.datum t).frame 7
            (gaugeField (P.datum t).isLocalFrameOn (P.datum t).field g
              (P.transfer (L.toFun τ) t ((P.comp L.contDiff).slice v τ))) ≤ R) →
          ‖(h.lpEquiv PairSpace).symm.toContinuousLinearMap ∘L
            (F.problem fun _ _ => ()).fieldOperator ((), u) ∘L
              h.jetEquiv.toContinuousLinearMap -
                (P.datum t).line (.const ℝ ((P.datum t).limitTerm hx.1.smooth))‖ ≤ η := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * ‖symbolMap pairSymbol‖ +
    ‖pairProduct.toContinuousBilinearMap‖ + 4 := ⟨_, rfl⟩
  have hK0 : 0 < K := hK ▸ by positivity
  refine ⟨min 1 (η / K), lt_min one_pos (by positivity), fun {s s' w w' q q'} hq hq' R => ?_⟩
  filter_upwards [P.eventually_exists_isTermDeriv hq hq' t R (lt_min one_pos (div_pos hη hK0))]
    with n hn L c c' hc hc' F ζ hF δ h hδ u v hu hux huv hR
  obtain ⟨B, hB, hBη⟩ := hn L c c' hc hc' hF hu huv hR
  have hF1 : F.metric () = 1 := congrArg Equation.metric hF
  refine (SliceDatum.norm_fieldOperator_sub_le rfl hx h hu (fun p => by rw [hF1]; rfl) hB
    hux).trans ?_
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = min 1 (η / K) := ⟨_, rfl⟩
  have hρ1 : ρ ≤ 1 := hρ ▸ min_le_left _ _
  rw [← hρ] at hδ hBη ⊢
  have h1 : (1 + (δ : ℝ)) ^ 2 ≤ 4 := by nlinarith [δ.coe_nonneg]
  refine (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hδ (by positivity)) _)
    (mul_le_mul h1 hBη (norm_nonneg B) (by norm_num))).trans ?_
  rw [← add_mul, ← add_mul, ← hK, ← mul_div_cancel₀ η hK0.ne', hρ]
  exact mul_le_mul_of_nonneg_left (min_le_right _ _) hK0.le

end FurtherProofs.MonopoleKnot.DataPath
