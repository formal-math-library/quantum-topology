/-
The continuation maps of short steps along a path of exact one-forms.
-/
import Canon.Lemmas.MonopoleFloer.Lines.Composite
import Canon.Lemmas.MonopoleFloer.Lines.ConstantFrames
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData
import Canon.Lemmas.MonopoleFloer.Lines.LineMaps
import Canon.Lemmas.MonopoleFloer.Lines.MovingEquations
import Canon.Lemmas.MonopoleFloer.Lines.NearEnergy
import Canon.Lemmas.MonopoleFloer.Lines.ShortSteps
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.FormRanges
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.MapOfEquation

/-!
# Maps of short steps

A short step leads from one exact one-form to another one.  It joins data with perturbations near
these one-forms.  The metric does not change, so the entries of the continuation map come from
trajectories.  The perturbation of such a trajectory depends on the time.  It is a convex
combination of the one-forms and of the perturbations at both ends, up to a small one-form.

## Main result

* `FurtherProofs.MonopoleKnot.DataPath.exists_isMapOf_step`: **the map of a short step.**
-/

open Filter Finsupp Manifold MeasureTheory MonopoleFloer Set
open Real (smoothTransition)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-! ### Weights -/

/-- The smooth transition does not change outside the unit interval. -/
private theorem deriv_smoothTransition {t : ℝ} (ht : t ∉ Icc (0 : ℝ) 1) :
    deriv smoothTransition t = 0 := by
  rcases not_and_or.1 ht with h | h
  · have h1 : smoothTransition =ᶠ[𝓝 t] fun _ => 0 := (eventually_lt_nhds (not_le.1 h)).mono
      fun τ hτ => smoothTransition.zero_of_nonpos hτ.le
    rw [h1.deriv_eq, deriv_const]
  · have h1 : smoothTransition =ᶠ[𝓝 t] fun _ => 1 := (eventually_gt_nhds (not_le.1 h)).mono
      fun τ hτ => smoothTransition.one_of_one_le hτ.le
    rw [h1.deriv_eq, deriv_const]

/-- The smooth transition is symmetric. -/
private theorem one_sub_smoothTransition (t : ℝ) :
    1 - smoothTransition t = smoothTransition (1 - t) := by
  rw [smoothTransition, smoothTransition, sub_sub_cancel, sub_eq_iff_eq_add,
    add_comm (expNegInvGlue (1 - t)), ← add_div, add_comm (expNegInvGlue (1 - t)), div_self]
  exact (smoothTransition.pos_denom t).ne'

variable {B : ℕ → ℝ} (hB : ∀ k τ, |iteratedDeriv k smoothTransition τ| ≤ B k)
include hB

/-- Functions which are smooth transitions near each time, forwards or backwards, are weights. -/
private theorem isWeightFamily_of_eventuallyEq {κ : Type*} [Fintype κ] {n : ℕ} {c : Fin n → ℝ}
    {w : κ → ℝ → ℝ} (h : ∀ i t, ∃ j, w i =ᶠ[𝓝 t] (fun τ => smoothTransition (τ - c j)) ∨
      w i =ᶠ[𝓝 t] fun τ => smoothTransition (c j + 1 - τ)) (h1 : ∀ t, ∑ i, w i t = 1) :
    IsWeightFamily B c w where
  contDiff i := contDiff_iff_contDiffAt.2 fun t => by
    obtain ⟨j, h | h⟩ := h i t
    · exact (smoothTransition.contDiff.comp
        (contDiff_id.sub contDiff_const)).contDiffAt.congr_of_eventuallyEq h
    · exact (smoothTransition.contDiff.comp
        (contDiff_const.sub contDiff_id)).contDiffAt.congr_of_eventuallyEq h
  nonneg i t := by
    obtain ⟨j, h | h⟩ := h i t <;> exact h.eq_of_nhds ▸ smoothTransition.nonneg _
  sum_eq_one := h1
  abs_iteratedDeriv_le i k t := by
    obtain ⟨j, h | h⟩ := h i t
    · rw [h.iteratedDeriv_eq, iteratedDeriv_comp_sub_const]
      exact hB k _
    · rw [h.iteratedDeriv_eq, iteratedDeriv_comp_const_sub]
      simpa [abs_mul] using hB k _
  deriv_eq_zero i {t} ht := by
    obtain ⟨j, h | h⟩ := h i t
    · rw [h.deriv_eq, deriv_comp_sub_const, deriv_smoothTransition fun h2 => ht j
        ⟨by linarith [h2.1], by linarith [h2.2]⟩]
    · rw [h.deriv_eq, deriv_comp_const_sub, deriv_smoothTransition (fun h2 => ht j
        ⟨by linarith [h2.2], by linarith [h2.1]⟩), neg_zero]

/-- The times when the equations of a short step begin to change. -/
private def stepTimes : Fin 5 → ℝ := ![-23, -1, 0, 22, 22]

/-- The weights of the one-forms and of the perturbations at both ends in the equations of a short
step. -/
private def stepWeights : Fin 4 → ℝ → ℝ :=
  ![fun τ => 1 - smoothTransition τ - smoothTransition (-22 - τ),
    fun τ => smoothTransition τ - smoothTransition (τ - 22),
    fun τ => smoothTransition (-22 - τ), fun τ => smoothTransition (τ - 22)]

private theorem isWeightFamily_step : IsWeightFamily B stepTimes stepWeights := by
  refine isWeightFamily_of_eventuallyEq hB (fun i t => ?_) fun t => ?_
  · fin_cases i
    · rcases lt_or_ge t 0 with h | h
      · refine ⟨0, .inl ((eventually_lt_nhds h).mono fun τ hτ => ?_)⟩
        show 1 - smoothTransition τ - smoothTransition (-22 - τ) = smoothTransition (τ - -23)
        rw [smoothTransition.zero_of_nonpos hτ.le, sub_zero, one_sub_smoothTransition]
        ring_nf
      · refine ⟨2, .inr ((eventually_gt_nhds (show -1 < t by linarith)).mono fun τ hτ => ?_)⟩
        show 1 - smoothTransition τ - smoothTransition (-22 - τ) = smoothTransition (0 + 1 - τ)
        rw [smoothTransition.zero_of_nonpos (x := -22 - τ) (by linarith), sub_zero,
          one_sub_smoothTransition, zero_add]
    · rcases lt_or_ge t 22 with h | h
      · refine ⟨2, .inl ((eventually_lt_nhds h).mono fun τ hτ => ?_)⟩
        show smoothTransition τ - smoothTransition (τ - 22) = smoothTransition (τ - 0)
        rw [smoothTransition.zero_of_nonpos (x := τ - 22) (by linarith), sub_zero, sub_zero]
      · refine ⟨3, .inr ((eventually_gt_nhds (show 1 < t by linarith)).mono fun τ hτ => ?_)⟩
        show smoothTransition τ - smoothTransition (τ - 22) = smoothTransition (22 + 1 - τ)
        rw [smoothTransition.one_of_one_le hτ.le, one_sub_smoothTransition]
        ring_nf
    · exact ⟨0, .inr (.of_forall fun τ => congrArg smoothTransition
        (show -22 - τ = -23 + 1 - τ by ring))⟩
    · exact ⟨3, .inl .rfl⟩
  · simp only [stepWeights, Fin.sum_univ_four, Matrix.cons_val]
    ring

omit hB

/-! ### Small one-forms -/

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : ℕ} {ρ : ℝ} {c : Fin n → ℝ}
include he

private theorem convex_isSmallForm : Convex ℝ {b | IsSmallForm e ρ c b} := by
  intro b hb b' hb' r a hr ha hra
  obtain rfl : r = 1 - a := by linarith
  have h := hb.combine he ⟨ha, by linarith⟩ hb'
  refine ⟨h.contMDiff, h.fieldNorm_timeDeriv_le, fun ht => h.eq_zero fun j => ?_⟩
  exact Fin.addCases (fun i => (Fin.append_left c c i).symm ▸ ht i)
    (fun i => (Fin.append_right c c i).symm ▸ ht i) j

/-- Small multiples of one-forms are small. -/
private theorem eventually_isSmallForm_smul {w : ℝ → Y → Fin 3 → ℝ}
    (hw : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => w p.1 p.2)
    (h0 : ∀ t, (∀ j, t ∉ Icc (c j) (c j + 1)) → w t = 0) (hρ : 0 < ρ) :
    ∀ᶠ r in 𝓝 (0 : ℝ), IsSmallForm e ρ c (r • w) := by
  let z (s : ℝ) : MonopoleFloer.Field Y := (w s, 0)
  have hz : IsSmoothFamily z := ⟨hw, contMDiff_const⟩
  have hK : IsCompact (⋃ j, Icc (c j) (c j + 1)) := isCompact_iUnion fun _ => isCompact_Icc
  have h1 (j k : ℕ) : ∃ C, ∀ t, fieldNorm e k (timeDeriv j z t) ≤ C := by
    obtain ⟨C, hC⟩ := (continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv hz j)
      k).bounded_above_of_compact_support (.intro hK fun t ht => by
        have h1 : ∀ᶠ s in 𝓝 t, z s = 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds ht] with s hs
          exact Prod.ext (h0 s fun j hj => hs (mem_iUnion.2 ⟨j, hj⟩)) rfl
        rw [timeDeriv_eq_zero h1, fieldNorm_zero_right])
    exact ⟨C, fun t => (le_abs_self _).trans (hC t)⟩
  choose C hC using h1
  have h2 (j k : ℕ) : ∀ᶠ r in 𝓝 (0 : ℝ), |r| * C j k ≤ ρ := by
    have h3 : Continuous fun r : ℝ => |r| * C j k := by fun_prop
    exact (h3.tendsto 0).eventually_le_const (by simpa using hρ)
  filter_upwards [(Finset.range (⌊ρ⁻¹⌋₊ + 1)).eventually_all.2 fun j _ =>
    (Finset.range (⌊ρ⁻¹⌋₊ + 1)).eventually_all.2 fun k _ => h2 j k] with r hr
  refine ⟨(r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hw, fun j k t hjk => ?_,
    fun {t} ht => by rw [Pi.smul_apply, h0 t ht, smul_zero]⟩
  have h4 : timeDeriv j (fun s => (((r • w) s, 0) : MonopoleFloer.Field Y)) t =
      r • timeDeriv j z t := by
    rw [show (fun s => (((r • w) s, 0) : MonopoleFloer.Field Y)) = r • z from
      funext fun s => Prod.ext rfl (smul_zero r).symm]
    exact Prod.ext (funext fun _ => iteratedDeriv_fun_const_smul_field r _)
      (funext fun _ => iteratedDeriv_fun_const_smul_field r _)
  have h5 {i : ℕ} (hi : (i : ℝ) ≤ ρ⁻¹) : i ∈ Finset.range (⌊ρ⁻¹⌋₊ + 1) :=
    Finset.mem_range_succ_iff.2 (Nat.le_floor hi)
  rw [h4, fieldNorm_smul he k (isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz j) t)]
  exact (mul_le_mul_of_nonneg_left (hC j k t) (abs_nonneg r)).trans (hr j
    (h5 (by linarith [k.cast_nonneg (α := ℝ)])) k (h5 (by linarith [j.cast_nonneg (α := ℝ)])))

end

/-- The halves of the forms in a range are in it. -/
theorem mem_of_two_smul_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {T : InstantonKnot.MetricFrame I M 4} {S : SpincBundle T} {K : Set M} {B : Set (M → PairSpace)}
    (hB : S.IsFormRange K B) {ζ : M → PairSpace} (hζ : (2 : ℝ) • ζ ∈ B) : ζ ∈ B := by
  have h0 := (hB.eventually_smul_mem (hB.isForm hζ) (hB.tsupport_subset hζ)).self_of_nhds
  rw [zero_smul] at h0
  simpa [smul_smul] using hB.convex.smul_mem_of_zero_mem h0 hζ (t := 1 / 2) (by norm_num)

namespace DataPath

open SpincBundle.Continuation (IsMapOf Keeps)

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]

section

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] (P : DataPath Y T) {s s' : T}
  (L : TimeLine s s')

/-- A path of one-forms on the slices is a form on the moving cylinder. -/
def formPath : (ℝ → Y → Fin 3 → ℝ) →ₗ[ℝ] (ℝ × Y → PairSpace) :=
  ((P.comp L.contDiff).datum 0).pathLinear.toLinearMap ∘ₗ .inr ℝ _ _ ∘ₗ
    .pi fun τ => .inl ℝ _ _ ∘ₗ .proj τ

variable {P L} [MeasurableSpace Y] [BorelSpace Y]

/-- The forms on the moving cylinder in a range which are small one-forms on the slices are a range
of forms, too. -/
theorem isFormRange_inter_image {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {n : ℕ} {c : Fin n → ℝ}
    {K : Set (ℝ × Y)} (hK : K ⊆ (⋃ i, Icc (c i) (c i + 1)) ×ˢ univ) {B}
    (hB : (P.line L).IsFormRange K B) {ρ : ℝ} (hρ : 0 < ρ) :
    (P.line L).IsFormRange K (B ∩ formPath P L '' {b | IsSmallForm e ρ c b}) where
  convex := hB.convex.inter ((convex_isSmallForm he).linear_image _)
  isForm hη := hB.isForm hη.1
  tsupport_subset hη := hB.tsupport_subset hη.1
  eventually_smul_mem {η} hη hs := by
    obtain ⟨w, h1, hw, h2⟩ := exists_eq_pathEquiv hη
    have h3 (t : ℝ) (ht : ∀ j, t ∉ Icc (c j) (c j + 1)) : w t = 0 := funext fun y => by
      have h3 : η (t, y) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        (mem_iUnion.1 (hK (hs h)).1).elim ht
      exact norm_le_zero_iff.1 ((h2 t y).trans_eq
        ((congrArg (fun x : PairSpace => 2 * ‖x‖) h3).trans (by simp)))
    filter_upwards [hB.eventually_smul_mem hη hs, eventually_isSmallForm_smul he hw h3 hρ]
      with r hr hr'
    exact ⟨hr, _, hr', (map_smul ..).trans (congrArg (r • ·) h1.symm)⟩

end

/-! ### The map -/

variable [MeasurableSpace Y] [BorelSpace Y] (P : DataPath Y) (s : ℝ) {ξ ξ' : Y → Fin 3 → ℝ}
  (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
  (hξ' : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ')

omit [ConnectedSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
private theorem form_exactLine (r : ℝ) : (P.exactLine s hξ hξ').form r =
    exactForm (P.isLocalFrameOn s) ξ + r • exactForm (P.isLocalFrameOn s) ξ' :=
  funext₂ fun y k => SeibergWitten.Cylinder.frameCurl_add_smul hξ hξ' r k y

variable {P s hξ hξ'} {u u' : ℝ}

omit [ConnectedSpace Y] in
/-- Pairs near one of the one-forms are near another one at a near time. -/
private theorem exists_fieldNorm_sub_le (t : ℝ) {ρ : ℝ} (hρ : 0 < ρ) : ∃ ρ₀ > 0, ρ₀ ≤ ρ ∧ ∀ {r},
    |r - t| ≤ ρ₀ → ∀ {y : MonopoleFloer.Field Y}, IsSmoothField y → ∀ {R : ℝ}, 1 ≤ R →
      fieldNorm (P.frame s) 0 (y - ((P.exactLine s hξ hξ').form r, 0)) ≤ ρ₀ * R →
        fieldNorm (P.frame s) 0 (y - ((P.exactLine s hξ hξ').form t, 0)) ≤ ρ * R := by
  let E := P.exactLine s hξ hξ'
  let w : MonopoleFloer.Field Y := (exactForm (P.isLocalFrameOn s) ξ', 0)
  have hw : IsSmoothField w := ⟨contMDiff_exactForm hξ', contMDiff_const⟩
  set K := fieldNorm (P.frame s) 0 w
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have h1 : ρ / (1 + K) * (1 + K) = ρ := div_mul_cancel₀ _ (by positivity)
  refine ⟨ρ / (1 + K), by positivity, div_le_self hρ.le (by linarith),
    fun {r} hr {y} hy {R} hR h => ?_⟩
  have h2 : y - (E.form t, 0) = y - (E.form r, 0) + (r - t) • w := by
    have h2 : ((E.form r, 0) : MonopoleFloer.Field Y) - (E.form t, 0) = (r - t) • w := by
      refine Prod.ext (show E.form r - E.form t =
        (r - t) • exactForm (P.isLocalFrameOn s) ξ' from ?_) (by simp [w])
      rw [form_exactLine, form_exactLine]
      module
    rw [← h2]
    abel
  have h3 := E.isSmoothField_form r
  have h4 := fieldNorm_add_le (P.isLocalFrameOn s) 0 (x := y - (E.form r, 0))
    ⟨hy.1.sub h3.1, hy.2.sub h3.2⟩ (isSmoothField_smul hw (r - t))
  rw [fieldNorm_smul (P.isLocalFrameOn s) 0 hw] at h4
  refine (congrArg (fieldNorm (P.frame s) 0) h2).trans_le (h4.trans ?_)
  have h5 := mul_le_mul_of_nonneg_right hr hK
  have h6 : 0 ≤ ρ / (1 + K) := by positivity
  nlinarith [mul_nonneg h6 hK]

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The equation of a short step: its perturbation is a blend. -/
private theorem add_formPath_apply {c c' : (P.datum s).Change} (b : ℝ → Y → Fin 3 → ℝ)
    (v : ℝ × Y → PairSpace) :
    let E := P.exactLine s hξ hξ'
    let L : TimeLine u u' := .step u u'
    let q : Fin 4 → MonopoleFloer.Field Y → MonopoleFloer.Field Y :=
      ![exactPerturbation (P.isLocalFrameOn s) (ξ + u • ξ'),
        exactPerturbation (P.isLocalFrameOn s) (ξ + u' • ξ'), c.perturbation, c'.perturbation]
    (((E.toLine L).change (P.onLine hξ hξ' u c) (P.onLine hξ hξ' u' c')).equation 1).term v +
      formPath E L b = ((E.comp L.contDiff).datum 0).pathEquiv (0, fun τ =>
        ∑ i, stepWeights i τ • q i ((E.comp L.contDiff).slice v τ) + (b τ, 0)) := by
  intro E L q
  have h1 (τ : ℝ) (x : MonopoleFloer.Field Y) : ∑ i, stepWeights i τ • q i x =
      (E.form (L.toFun τ), 0) +
        (smoothTransition (-(L.bound + 21) - τ) • (q 2 x - (E.form u, 0)) +
          smoothTransition (τ - (L.bound + 21)) • (q 3 x - (E.form u', 0))) := by
    have h1 : ((E.form (L.toFun τ), 0) : MonopoleFloer.Field Y) =
        (1 - smoothTransition τ) • (E.form u, 0) + smoothTransition τ • (E.form u', 0) := by
      refine Prod.ext (show E.form (u + smoothTransition τ * (u' - u)) =
        (1 - smoothTransition τ) • E.form u + smoothTransition τ • E.form u' from ?_) (by simp)
      rw [form_exactLine, form_exactLine, form_exactLine]
      module
    have h2 : L.bound + 21 = 22 := by norm_num [L, TimeLine.step]
    rw [Fin.sum_univ_four, h1, h2]
    show (1 - smoothTransition τ - smoothTransition (-22 - τ)) •
      ((E.form u, 0) : MonopoleFloer.Field Y) +
        (smoothTransition τ - smoothTransition (τ - 22)) • (E.form u', 0) +
          smoothTransition (-22 - τ) • q 2 x + smoothTransition (τ - 22) • q 3 x = _
    module
  exact (congrArg (· + _) (term_equation (c := P.onLine hξ hξ' u c) (c' := P.onLine hξ hξ' u' c')
    rfl rfl h1 v)).trans ((map_add ((E.comp L.contDiff).datum 0).pathLinear _ _).symm.trans
      (congrArg ((E.comp L.contDiff).datum 0).pathLinear (Prod.ext (add_zero _) rfl)))

variable (P s hξ hξ')

/-- **The map of a short step** comes from trajectories. -/
theorem exists_isMapOf_step (t : ℝ) (hB : ∀ k τ, |iteratedDeriv k Real.smoothTransition τ| ≤ B k) :
    ∃ ρ₀ > 0, ∀ {u u'}, |u - t| ≤ ρ₀ → |u' - t| ≤ ρ₀ → ∀ {c c' : (P.datum s).Change},
      (P.exactLine s hξ hξ').IsNearChange ρ₀ (P.onLine hξ hξ' u c) →
      (P.exactLine s hξ hξ').IsNearChange ρ₀ (P.onLine hξ hξ' u' c') →
      ∀ (hr : c.datum.IsRegular) d (hr' : c'.datum.IsRegular) d' {ρ}, 0 < ρ → ρ ≤ ρ₀ →
        let V := ((P.exactLine s hξ hξ').toLine (.step u u')).change (P.onLine hξ hξ' u c)
          (P.onLine hξ hξ' u' c')
        let S := {ζ | V.bundle.IsForm ζ ∧ tsupport ζ ⊆ V.core ∧ ∀ x, ‖ζ x‖ ≤ ρ}
        (∀ ζ ∈ S, Keeps (N := hr.counted d) (N' := hr'.counted d') V.ends univ
          ((V.equation 1).add fun _ => ζ)) →
        ∃ F, IsMapOf (N := hr.counted d) (N' := hr'.counted d') V.ends (V.equation 1) S F ∧
          ∀ g g', F (single g 1) g' ≠ 0 →
            let q : Fin 4 → MonopoleFloer.Field Y → MonopoleFloer.Field Y :=
              ![exactPerturbation (P.isLocalFrameOn s) (ξ + u • ξ'),
                exactPerturbation (P.isLocalFrameOn s) (ξ + u' • ξ'), c.perturbation,
                c'.perturbation]
            c.AreJoined c' q B 5 ρ 0 g g' := by
  borelize Y
  let E := P.exactLine s hξ hξ'
  obtain ⟨ρ₁, hρ₁, h₁⟩ := (E.datum t).exists_forall_integral_sq_le_of_isBlend (c := E.form t) rfl 5
  obtain ⟨ρ₀, hρ₀, hρ₀₁, h₀⟩ := exists_fieldNorm_sub_le (P := P) (s := s) (hξ := hξ) (hξ' := hξ') t
    hρ₁
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro u u' hu hu' c c' hc hc' hr d hr' d' ρ hρ hρρ V S hS
  -- the map for small one-forms on the slices
  have hK : V.core ⊆ (⋃ i, Icc (stepTimes i) (stepTimes i + 1)) ×ˢ univ := by
    rintro x ⟨hx : x.1 ∈ Icc (-1) 1, -⟩
    refine ⟨mem_iUnion.2 ?_, trivial⟩
    rcases le_total x.1 0 with h | h
    · exact ⟨1, hx.1, h.trans_eq (neg_add_cancel 1).symm⟩
    · exact ⟨2, h, hx.2.trans_eq (zero_add 1).symm⟩
  have hS₀ := isFormRange_inter_image (P := E) (L := .step u u') (P.isLocalFrameOn s) hK
    (V.bundle.isFormRange_norm_le V.core hρ) hρ
  obtain ⟨F, hF⟩ := SliceDatum.Line.exists_isMapOf (N := hr.counted d) (N' := hr'.counted d')
    (V := V) (C := univ) hS₀.two_smul fun ζ hζ => hS _ hζ.1
  refine ⟨F, hF.mono fun ζ hζ => (mem_of_two_smul_mem hS₀ (mem_of_two_smul_mem hS₀ hζ)).1,
    fun g g' hg => ?_⟩
  intro q
  -- the trajectory
  obtain ⟨Q, hQ, -, ⟨ζ, hζ, h1⟩, rfl⟩ := hF
  obtain ⟨-, b, hb, rfl⟩ := mem_of_two_smul_mem hS₀ (mem_of_two_smul_mem hS₀ hζ)
  have := (hr'.counted d').isRegular.finite_criticalClass
  obtain ⟨l, v, hv, hz, hd⟩ := SpincBundle.Continuation.exists_isSolution_of_entries_ne_zero
    (hP := hQ.hasRegularEnds.toIsCylindrical) (U := univ) (a := g) (b := g') fun h2 => hg
      ((AdmissibleFloer.mapOfMatrix_single_apply _ _ _ _).trans ((one_mul _).trans h2))
  obtain ⟨z, x, y, hzp, hzx, hzy, hx, hy, hxy⟩ := E.exists_isFlowOn (fun _ => rfl) (.step u u') hr d
    hr' d' (F := Q) (congrArg Equation.metric h1) hQ.hasRegularEnds.toIsCylindrical
      (p := fun τ x => ∑ i, stepWeights i τ • q i x + (b τ, 0)) (fun v _ =>
        (congrFun (congrArg Equation.term h1) v).trans (add_formPath_apply b v)) hv hz
  have hp : IsBlend (P.frame s) q B 5 ρ fun τ x => ∑ i, stepWeights i τ • q i x + (b τ, 0) :=
    ⟨_, _, b, isWeightFamily_step hB, hb, fun _ _ => rfl⟩
  refine ⟨_, z, x, y, hp, hzp, hzx, hzy, hx, hy, fun k => hxy (j := 0) (by rwa [neg_zero]), ?_⟩
  -- the energy
  have hq (i) : IsTame (P.isLocalFrameOn s) (P.datum s).field (q i) := by
    fin_cases i
    exacts [E.isTame u, E.isTame u', c.isTame, c'.isTame]
  refine h₁ (q := q) hq (fun i x hx => ?_) hρ (hρρ.trans hρ₀₁) hp hzp (i := 2) (j := 3)
    hx.isMonopole.toIsStationary hy.isMonopole.toIsStationary hzx hzy
  have h2 : 1 ≤ √(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1 :=
    le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have h3 (r : ℝ) : fieldNorm (P.frame s) 0 (((E.form r, 0) : MonopoleFloer.Field Y) -
      (E.form r, 0)) ≤ ρ₀ * (√(∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame s)) + 1) := by
    rw [sub_self, fieldNorm_zero_right]
    positivity
  fin_cases i
  exacts [h₀ hu (E.isSmoothField_form u) h2 (h3 u), h₀ hu' (E.isSmoothField_form u') h2 (h3 u'),
    h₀ hu (isSmoothField_apply c.isTame.smooth hx) h2 (hc x hx),
    h₀ hu' (isSmoothField_apply c'.isTame.smooth hx) h2 (hc' x hx)]

end DataPath

end FurtherProofs.MonopoleKnot
