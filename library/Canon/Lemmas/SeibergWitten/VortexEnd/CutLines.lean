/-
Solutions of the linearised equation along lines that are cut off.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.LineMean

/-!
# Lines that are cut off

Functions on the manifold cut off the zeros of a still set. A surface beside the still set contains
lines that end at its zeros. Near the ends of the lines a bounded solution of the linearised
equation along the surface is small in mean square, compared with the solution where the functions
cut off the zeros.

## Main definition

* `SeibergWitten.VortexEnd.StillSet.cutPart`: the part of a line where the functions cut it off.

## Main results

* `SeibergWitten.VortexEnd.StillSet.HasSurface.exists_lineFunction`: solutions along the lines.
* `SeibergWitten.VortexEnd.StillSet.HasSurface.normalMean_line_le`: they are small in mean square.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.MovingPath
open SeibergWitten.VortexLine SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {J ι : Type*} {N : StillSet he u J}
  {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ}
  {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V : Set Y} {Z : Set (ℝ × Y)}
  {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ} {σ : ℝ → Y → ℍ[ℝ]}
  {δ : ℝ} {χ : J → Y → ℝ}

/-- Near the points of the set one of the functions is one. -/
theorem StillSet.AreCutoffs.eventually_eq_one (hχ : N.AreCutoffs δ χ) {j : J} {y : Y}
    (hy : y ∈ tsupport (χ j)) (hN : y ∈ N.carrier) (hc : y ∉ interior N.core) :
    ∀ᶠ z in 𝓝 y, χ j z = 1 := by
  obtain ⟨i, hi⟩ := hχ.exists_eventually_eq y hN hc
  obtain ⟨p, hp, hpy⟩ := hχ.tsupport_subset i (subset_tsupport _ (by
    rw [Function.mem_support, hi.self_of_nhds]
    exact one_ne_zero))
  obtain ⟨q, hq, hqy⟩ := hχ.tsupport_subset j hy
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (N.disjoint hij) ⟨p, (N.chart i).closure_subset (subset_closure hp), hpy⟩
      ⟨q, (N.chart j).closure_subset (subset_closure hq), hqy⟩
  exact hi

variable (N) in
/-- Numbers that are not zero only near one of the zeros: at most one of them is not zero. -/
theorem StillSet.sum_eq [Fintype J] {y : Y} {f : J → ℝ}
    (hf : ∀ j, f j ≠ 0 → y ∈ (N.chart j).toFun '' (N.chart j).region) :
    (∑ j, f j = 0 ∨ ∃ j, ∑ i, f i = f j) ∧
      ∀ F : ℝ → ℝ, F 0 = 0 → ∑ j, F (f j) = F (∑ j, f j) := by
  by_cases h : ∃ j, f j ≠ 0
  · obtain ⟨j, hj⟩ := h
    have h1 (F : ℝ → ℝ) (hF : F 0 = 0) : ∑ i, F (f i) = F (f j) := by
      refine Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij => ?_
      rw [not_not.1 fun hi : f i ≠ 0 => ?_, hF]
      obtain ⟨p, hp, hpy⟩ := hf i hi
      obtain ⟨q, hq, hqy⟩ := hf j hj
      exact disjoint_left.1 (N.disjoint hij)
        ⟨p, (N.chart i).closure_subset (subset_closure hp), hpy⟩
        ⟨q, (N.chart j).closure_subset (subset_closure hq), hqy⟩
    have h2 : ∑ i, f i = f j := h1 (fun x => x) rfl
    exact ⟨.inr ⟨j, h2⟩, fun F hF => h2 ▸ h1 F hF⟩
  · simp only [not_exists, not_not] at h
    exact ⟨.inl (by simp [h]), fun F hF => by simp [h, hF]⟩

/-- The part of the line where a function cuts off the zero of the field. -/
def StillSet.cutPart (N : StillSet he u J) (χ : J → Y → ℝ) (j : J) : Set ℝ :=
  {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x} ∩
    {x | (N.chart j).toFun (x, 0) ∈ tsupport (χ j) ∧
      ¬∀ᶠ y in 𝓝 ((N.chart j).toFun (x, 0)), χ j y = 1}

/-- This part is off the set of `N`. -/
theorem StillSet.AreCutoffs.notMem_carrier (hχ : N.AreCutoffs δ χ) {j : J} {x : ℝ}
    (hx : x ∈ N.cutPart χ j) : (N.chart j).toFun (x, 0) ∉ N.carrier := fun h =>
  hx.2.2 (hχ.eventually_eq_one hx.2.1 h fun h1 => N.notMem_core hx.1.1 hx.1.2 (interior_subset h1))

/-- This part is compact. -/
theorem StillSet.HasSurface.isCompact_cutPart (h : N.HasSurface v μ T k m m' ν V Z a a' σ)
    (hχ : N.AreCutoffs δ χ) (j : J) : IsCompact (N.cutPart χ j) := by
  have hL := (N.chart j).isFlatLine
  let s : Set ℝ := {x | (x, 0) ∈ closure (N.chart j).region ∧ 0 ≤ (N.chart j).length x}
  have hs : IsClosed s := (isClosed_closure.preimage (by fun_prop)).inter
    (isClosed_le continuous_const hL.contDiff.continuous)
  have hf : ContinuousOn (fun x : ℝ => (N.chart j).toFun (x, 0)) s :=
    hL.isFlatRegion.contMDiffOn.continuousOn.comp (by fun_prop) fun x hx =>
      (N.chart j).closure_subset hx.1
  have h1 : N.cutPart χ j = s ∩ (fun x : ℝ => (N.chart j).toFun (x, 0)) ⁻¹'
      (tsupport (χ j) ∩ {y | ∀ᶠ z in 𝓝 y, χ j z = 1}ᶜ) := by
    refine Set.ext fun x => ⟨fun hx => ⟨⟨subset_closure hx.1.1, hx.1.2.le⟩, hx.2⟩, fun hx => ?_⟩
    have h2 := (N.chart j).closure_subset hx.1.1
    obtain ⟨q, hq, hqy⟩ := hχ.tsupport_subset j hx.2.1
    obtain rfl := hL.injOn ((N.chart j).closure_subset (subset_closure hq)) h2 hqy
    refine ⟨⟨hq, hx.1.2.lt_of_ne' fun h3 => hx.2.2 ?_⟩, hx.2⟩
    have h4 : N.field ((N.chart j).toFun (x, 0)) = 0 := by
      rw [hL.field_apply _ h2]
      simp [h3, ZeroLine.acrossField]
    have h5 : (N.chart j).toFun (x, 0) ∈ N.carrier := by
      by_contra h5
      exact h.field_ne_zero (.inr (mem_iUnion.2 ⟨j, _, hx.1.1, rfl⟩))
        (fun h6 => h5 (interior_subset (h.subset_interior h6))) h4
    refine hχ.eventually_eq_one hx.2.1 h5 fun h6 => ?_
    obtain ⟨v, l, -, hl, -, hv, h7, -⟩ :=
      (N.eventually_eq_smul j).self_of_nhdsSet _ (interior_subset h6) ⟨_, h2, rfl⟩
    rw [(smul_eq_zero.1 (h7.symm.trans h4)).resolve_left hl.ne', zero_dotProduct] at hv
    exact zero_ne_one hv
  rw [h1]
  exact ((N.chart j).isCompact_closure.image continuous_fst).of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hs ((isClosed_tsupport _).inter
      isOpen_setOfPred_eventually_nhds.isClosed_compl)) fun x hx => ⟨_, hx.1.1, rfl⟩

/-- The part of a bounded vector field across a line is bounded. -/
theorem FlatChart.norm_le_of_frame_eq {F : Y → Fin 3 → ℝ} (C : FlatChart he u F)
    {X : ℝ × Y → ℍ[ℝ]} {M : ℝ} (hM : ∀ p, ‖X p‖ ≤ M) {g : ℝ × ℝ → ℂ}
    (hg : ∀ t x, ∃ c, C.frame (c, g (t, x)) = X (t, C.toFun (x, 0))) (z : ℝ × ℝ) : ‖g z‖ ≤ M := by
  obtain ⟨c, hc⟩ := hg z.1 z.2
  have h1 := (C.norm_frame_bounds (c, g z)).1
  rw [hc] at h1
  exact (norm_snd_le _).trans (h1.trans (hM _))

/-- Bounded functions along a line, times functions of the time. -/
private theorem FlatChart.integrableOn {F : Y → Fin 3 → ℝ} (C : FlatChart he u F) {g : ℝ × ℝ → ℂ}
    (hg : ContinuousOn g (univ ×ˢ {x | (x, 0) ∈ C.region ∧ 0 < C.length x})) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) {β : ℝ → ℝ} (hβ : Continuous β) (hβi : Integrable fun t => β t ^ 2)
    {χ : Y → ℝ} (hχ : Continuous χ) (hχ1 : ∀ y, χ y ∈ Icc 0 1) :
    IntegrableOn (fun z : ℝ × ℝ => (χ (C.toFun (z.2, 0)) * β z.1 * ‖g z‖) ^ 2)
      (univ ×ˢ {x | (x, 0) ∈ C.region ∧ 0 < C.length x}) := by
  set U := {x | (x, 0) ∈ C.region ∧ 0 < C.length x}
  have hU : MeasurableSet U := ((C.isOpen_region.preimage (by fun_prop)).inter
    (isOpen_lt continuous_const C.isFlatLine.contDiff.continuous)).measurableSet
  have h1 : IsFiniteMeasure (volume.restrict U) := ⟨by
    simpa using ((C.isCompact_closure.image continuous_fst).isBounded.subset fun x hx =>
      ⟨_, subset_closure hx.1, rfl⟩ : Bornology.IsBounded U).measure_lt_top⟩
  have h2 : Integrable (fun z : ℝ × ℝ => M ^ 2 * β z.1 ^ 2) (volume.prod (volume.restrict U)) :=
    (hβi.const_mul _).comp_fst _
  rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.restrict_restrict hU, inter_univ,
    Measure.prod_restrict, ← Measure.volume_eq_prod] at h2
  refine h2.mono' (ContinuousOn.aestronglyMeasurable (.pow (((hχ.comp_continuousOn
    (C.isFlatLine.isFlatRegion.contMDiffOn.continuousOn.comp (by fun_prop) fun z hz =>
      C.closure_subset (subset_closure hz.2.1))).mul (hβ.comp continuous_fst).continuousOn).mul
        hg.norm) 2) (MeasurableSet.univ.prod hU)) (.of_forall fun z => ?_)
  have h3 := hχ1 (C.toFun (z.2, 0))
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, mul_pow, mul_comm (M ^ 2)]
  exact mul_le_mul (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h3.1 h3.2))
    (pow_le_pow_left₀ (norm_nonneg _) (hM z) 2) (sq_nonneg _) (sq_nonneg _)

/-- Such a function is zero if its mean square is, where it is not cut off. -/
theorem FlatChart.eq_zero_of_integral_le {F : Y → Fin 3 → ℝ} (C : FlatChart he u F)
    {g : ℝ × ℝ → ℂ} (hg : ContinuousOn g (univ ×ˢ {x | (x, 0) ∈ C.region ∧ 0 < C.length x})) {M : ℝ}
    (hM : ∀ z, ‖g z‖ ≤ M) {β : ℝ → ℝ} (hβ : Continuous β) (hβi : Integrable fun t => β t ^ 2)
    {χ : Y → ℝ} (hχ : Continuous χ) (hχ1 : ∀ y, χ y ∈ Icc 0 1)
    (h : ∫ z in univ ×ˢ {x | (x, 0) ∈ C.region ∧ 0 < C.length x},
      (χ (C.toFun (z.2, 0)) * β z.1 * ‖g z‖) ^ 2 ≤ 0) {t x : ℝ} (hx : (x, 0) ∈ C.region)
    (hl : 0 < C.length x) (h0 : χ (C.toFun (x, 0)) * β t ≠ 0) : g (t, x) = 0 := by
  have hU : IsOpen (univ ×ˢ {x | (x, 0) ∈ C.region ∧ 0 < C.length x} : Set (ℝ × ℝ)) :=
    isOpen_univ.prod ((C.isOpen_region.preimage (by fun_prop)).inter
      (isOpen_lt continuous_const C.isFlatLine.contDiff.continuous))
  have h1 := Measure.eqOn_open_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun _ => sq_nonneg _) (C.integrableOn hg hM hβ hβi hχ hχ1)).1
      (h.antisymm (integral_nonneg fun _ => sq_nonneg _))) hU (.pow (((hχ.comp_continuousOn
        (C.isFlatLine.isFlatRegion.contMDiffOn.continuousOn.comp (by fun_prop) fun z hz =>
          C.closure_subset (subset_closure hz.2.1))).mul (hβ.comp continuous_fst).continuousOn).mul
            hg.norm) 2) continuousOn_const (show (t, x) ∈ _ from ⟨trivial, hx, hl⟩)
  simpa [h0] using h1

/-- Integrals over half planes are iterated integrals. -/
private theorem integral_prod_univ {U : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f (univ ×ˢ U)) : ∫ z in univ ×ˢ U, f z = ∫ x in U, ∫ t, f (t, x) := by
  have h1 : (volume : Measure (ℝ × ℝ)).restrict (univ ×ˢ U) = volume.prod (volume.restrict U) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [IntegrableOn, h1] at hf
  rw [h1, integral_prod_symm _ hf]

/-- **Bounded solutions along the lines** are functions on half planes. Most of their mass is where
the zeros are cut off. -/
theorem StillSet.HasSurface.exists_lineFunction (h : N.HasSurface v μ T k m m' ν V Z a a' σ)
    (hN : N.IsSlow (1 / 10)) (hχ : N.AreCutoffs δ χ) {X : ℝ × Y → ℍ[ℝ]} (hM : ∃ M, ∀ p, ‖X p‖ ≤ M)
    (hX : IsNormalSolutionOver he (N.unitField v) (N.surface V Z) (N.offZeros T) X) (j : J) :
    let U := {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x}
    ∃ g : ℝ × ℝ → ℂ, ContinuousOn g (univ ×ˢ U) ∧
      (∀ t x, ∃ c, (N.chart j).frame (c, g (t, x)) = X (t, (N.chart j).toFun (x, 0))) ∧
      ∃ γ > 0, ∀ β : ℝ → ℝ, ContDiff ℝ ∞ β → (∀ t, |deriv β t| ≤ γ * β t) →
        (Integrable fun t => β t ^ 2) →
        ∫ z in univ ×ˢ U, (χ j ((N.chart j).toFun (z.2, 0)) * β z.1 * ‖g z‖) ^ 2 ≤
          δ ^ 2 * ∫ z in univ ×ˢ N.cutPart χ j, (β z.1 * ‖g z‖) ^ 2 := by
  intro U
  have hL := (N.chart j).isFlatLine
  have h0 (x : ℝ) (hx : (x, 0) ∈ (N.chart j).region) (hl : 0 < (N.chart j).length x) :
      (N.chart j).toFun (x, 0) ∈ N.offZeros T ∧
        ∀ t : ℝ, (t, (N.chart j).toFun (x, 0)) ∈ N.surface V Z := by
    refine ⟨⟨fun _ h1 => ?_, fun i t h1 => ?_⟩, fun t => .inr ⟨j, x, hx, hl, rfl⟩⟩
    · have h2 := (N.chart j).direction_line ((N.chart j).closure_subset (subset_closure hx)) hl
      rw [h1, smul_zero] at h2
      have h3 := hL.isFlatRegion.dotProduct_line
      rw [← h2, zero_dotProduct] at h3
      exact zero_ne_one h3
    · exact disjoint_left.1 (h.disjoint_domain i)
        (.inr (.inr (mem_iUnion.2 ⟨j, _, subset_closure hx, rfl⟩)))
        ⟨(t, 0), by simpa using (T i).radius_pos, h1⟩
  obtain ⟨g, hgX, hg, -⟩ := N.exists_lineFunction hX j h0
  obtain ⟨γ, hγ, h1⟩ := N.integral_line_le hN hχ hM hX j h0
  obtain ⟨M₀, hM₀⟩ := hM
  refine ⟨g, hg.continuousOn, hgX, γ, hγ, fun β hβ hβγ hβi => ?_⟩
  have h2 := h1 β hβ hβγ hβi
  have hf (x t : ℝ) : (β t * ‖X (t, (N.chart j).toFun (x, 0)) + imQ (N.chart j).line *
      X (t, (N.chart j).toFun (x, 0)) * imQ (N.chart j).line‖) ^ 2 =
        4 * (β t * ‖g (t, x)‖) ^ 2 := by
    obtain ⟨c, hc⟩ := hgX t x
    rw [← hc, (N.chart j).norm_frame_add]
    ring
  dsimp only at h2
  simp only [hf] at h2
  have hgM := (N.chart j).norm_le_of_frame_eq hM₀ hgX
  have h3 := (N.chart j).integrableOn hg.continuousOn hgM hβ.continuous hβi
    (hχ.contMDiff j).continuous (hχ.mem_Icc j)
  have h4 := (N.chart j).integrableOn hg.continuousOn hgM hβ.continuous hβi (χ := fun _ => 1)
    continuous_const fun _ => by simp
  simp only [one_mul] at h4
  rw [integral_prod_univ h3, StillSet.cutPart, integral_prod_univ (h4.mono_set (prod_mono subset_rfl
    inter_subset_left))]
  have h5 (x t : ℝ) : χ j ((N.chart j).toFun (x, 0)) ^ 2 * (4 * (β t * ‖g (t, x)‖) ^ 2) =
      4 * (χ j ((N.chart j).toFun (x, 0)) * β t * ‖g (t, x)‖) ^ 2 := by ring
  simp only [h5, integral_const_mul] at h2
  rw [mul_left_comm] at h2
  exact le_of_mul_le_mul_left h2 four_pos

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {Ω G : Set (ℝ × Y)} {σ' P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y}
  {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {X : ℝ × Y → ℍ[ℝ]}

/-- **Lines.** -/
theorem StillSet.HasSurface.normalMean_line_le [Fintype J]
    (h : N.HasSurface v μ T k m m' ν V Z a a' σ)
    (hN : N.IsSlow 1) (hS : IsCurveSetting he u v Ω σ' P B d foot R)
    (hX : IsNormalSolutionOver he (N.unitField v) (N.surface V Z) (N.offZeros T) X)
    (hX' : ∃ M, ∀ p, ‖X p‖ ≤ M)
    (hG : IsSurfacePart v (N.unitField v) Ω σ' (N.surface V Z) (N.offZeros T) G)
    (hGV : ∀ p ∈ G, p.2 ∉ V) (hδ : 0 ≤ δ) (hχ : N.AreCutoffs δ χ)
    (hGl : ∀ j, ∀ x ∈ N.cutPart χ j, ∀ t, (t, (N.chart j).toFun (x, 0)) ∈ G)
    {g : J → ℝ × ℝ → ℂ} (hg : ∀ j, ContinuousOn (g j)
      (univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x}))
    (hgX : ∀ j t x, ∃ c, (N.chart j).frame (c, g j (t, x)) = X (t, (N.chart j).toFun (x, 0)))
    {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hβ0 : ∀ t, 0 ≤ β t) (hβi : Integrable fun t => β t ^ 2)
    (hl : ∀ j, ∫ z in univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x},
      (χ j ((N.chart j).toFun (z.2, 0)) * β z.1 * ‖g j z‖) ^ 2 ≤
        δ ^ 2 * ∫ z in univ ×ˢ N.cutPart χ j, (β z.1 * ‖g j z‖) ^ 2)
    {M : ℝ} (hM : ∀ ψ : ℝ → Y → ℝ, IsTestField G ψ → (∀ t y, ψ t y ∈ Icc 0 1) →
      normalMean e σ' foot X (fun t y => ψ t y * β t) ≤ M) :
    (∀ j, ∫ z in univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x},
      (χ j ((N.chart j).toFun (z.2, 0)) * β z.1 * ‖g j z‖) ^ 2 ≤ (δ * M) ^ 2) ∧
    ∀ ψ : ℝ → Y → ℝ, IsTestField G ψ → (∀ t y, ψ t y ∈ Icc 0 1) →
      normalMean e σ' foot X (fun t y => ψ t y * ((∑ j, χ j y) * β t)) ≤ δ * M := by
  obtain ⟨M₀, hM₀⟩ := hX'
  have hgM (j : J) := (N.chart j).norm_le_of_frame_eq hM₀ (hgX j)
  have hCc (j : J) := h.isCompact_cutPart hχ j
  have hCi (j : J) : IntegrableOn (fun z : ℝ × ℝ => (β z.1 * ‖g j z‖) ^ 2)
      (univ ×ˢ N.cutPart χ j) := by
    have h1 := (N.chart j).integrableOn (hg j) (hgM j) hβ.continuous hβi (χ := fun _ => 1)
      continuous_const fun _ => by simp
    simp only [one_mul] at h1
    exact h1.mono_set (prod_mono subset_rfl inter_subset_left)
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM (fun _ _ => 0)
    ⟨contMDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩ fun _ _ => by simp)
  -- the mass where the zeros are cut off
  have key : ∑ j, ∫ z in univ ×ˢ N.cutPart χ j, (β z.1 * ‖g j z‖) ^ 2 ≤ M ^ 2 := by
    have h1 (n : ℕ) : ∑ j, ∫ z in Icc (-(n : ℝ)) n ×ˢ N.cutPart χ j, (β z.1 * ‖g j z‖) ^ 2 ≤
        M ^ 2 := by
      have h2 (j : J) : IsCompact (Icc (-(n : ℝ)) n ×ˢ
          ((fun x : ℝ => (N.chart j).toFun (x, 0)) '' N.cutPart χ j)) :=
        isCompact_Icc.prod ((hCc j).image_of_continuousOn
          ((N.chart j).isFlatLine.isFlatRegion.contMDiffOn.continuousOn.comp (by fun_prop)
            fun x hx => (N.chart j).closure_subset (subset_closure hx.1.1)))
      have h3 (j : J) : IsOpen ((N.chart j).toFun '' (N.chart j).region) :=
        (N.chart j).isFlatLine.isFlatRegion.isOpen_image he (N.chart j).isOpen_region
          (subset_closure.trans (N.chart j).closure_subset)
      choose ψ hψs hψ01 hψ1 L hL hLG hL0 using fun j => LargeField.exists_cutoff
        (hG.isOpen.inter ((h3 j).preimage continuous_snd)) (h2 j) (by
          rintro ⟨t, _⟩ ⟨-, x, hx, rfl⟩
          exact ⟨hGl j x hx t, _, hx.1.1, rfl⟩)
      have h4 (j : J) : (tsupport fun p : ℝ × Y => ψ j p.1 p.2) ⊆ L j :=
        closure_minimal (fun p hp => by_contra fun h => hp (hL0 j p h)) (hL j).isClosed
      have h5 (j : J) : IsTestField G (ψ j) := ⟨hψs j, (hL j).of_isClosed_subset isClosed_closure
        (h4 j), (h4 j).trans fun p hp => (hLG j hp).1⟩
      have h6 (t : ℝ) (y : Y) := N.sum_eq (y := y) (f := fun j => ψ j t y) fun j hj =>
        (hLG j (h4 j (subset_tsupport (fun p : ℝ × Y => ψ j p.1 p.2) (a := (t, y)) hj))).2
      have h7 := hM (fun t y => ∑ j, ψ j t y) (.sum h5) fun t y => by
        rcases (h6 t y).1 with h7 | ⟨j, h7⟩
        exacts [h7.symm ▸ ⟨le_rfl, zero_le_one⟩, h7.symm ▸ hψ01 j t y]
      refine le_trans ?_ (pow_le_pow_left₀ (Real.sqrt_nonneg _) h7 2)
      have hβs : IsSmoothFunctionFamily fun t (_ : Y) => β t := hβ.contMDiff.comp contMDiff_fst
      have h8 := sum_normalMean_sq_le hS hX hG ⟨M₀, hM₀⟩ (fun j => (h5 j).mul_of_contMDiff hβs)
        (ψ := fun _ : Unit => fun t y => (∑ j, ψ j t y) * β t)
        (fun _ => (IsTestField.sum h5).mul_of_contMDiff hβs) fun t y _ => by
          simp [(h6 t y).2 (fun x => (x * β t) ^ 2) (by simp)]
      simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at h8
      refine le_trans (Finset.sum_le_sum fun j _ => ?_) h8
      obtain ⟨h9, h10⟩ := h.normalMean_sq_eq_line hN hS hX ⟨M₀, hM₀⟩ hG hGV (hg j) (hgX j)
        ((h5 j).mul_of_contMDiff hβs) fun p hp => (hLG j (h4 j (tsupport_mul_subset_left hp))).2
      rw [h10]
      refine le_trans (le_of_eq ?_) (setIntegral_mono_set
        (s := Icc (-(n : ℝ)) n ×ˢ N.cutPart χ j) h9 (.of_forall fun _ => sq_nonneg _)
        (LE.le.eventuallyLE (prod_mono (subset_univ _) inter_subset_left)))
      refine setIntegral_congr_fun (measurableSet_Icc.prod (hCc j).measurableSet) fun z hz => ?_
      have h11 := hψ1 j (z.1, (N.chart j).toFun (z.2, 0)) ⟨hz.1, z.2, hz.2, rfl⟩
      simp only [show ψ j z.1 ((N.chart j).toFun (z.2, 0)) = 1 from h11, one_mul]
    have h2 (j : J) : ⋃ n : ℕ, Icc (-(n : ℝ)) n ×ˢ N.cutPart χ j = univ ×ˢ N.cutPart χ j := by
      rw [← iUnion_prod_const]
      refine congrArg (· ×ˢ _) (eq_univ_of_forall fun t => mem_iUnion.2 ?_)
      obtain ⟨n, hn⟩ := exists_nat_ge |t|
      exact ⟨n, abs_le.1 hn⟩
    refine le_of_tendsto' (x := atTop) (tendsto_finsetSum _ fun j _ => ?_) h1
    have h3 := tendsto_setIntegral_of_monotone (μ := volume)
      (s := fun n : ℕ => Icc (-(n : ℝ)) n ×ˢ N.cutPart χ j)
      (fun n => measurableSet_Icc.prod (hCc j).measurableSet)
      (fun n n' h => prod_mono (Icc_subset_Icc (by simpa using h) (by simpa using h)) subset_rfl)
      ((h2 j).symm ▸ hCi j)
    rwa [h2 j] at h3
  have key' (j : J) : ∫ z in univ ×ˢ {x | (x, 0) ∈ (N.chart j).region ∧ 0 < (N.chart j).length x},
      (χ j ((N.chart j).toFun (z.2, 0)) * β z.1 * ‖g j z‖) ^ 2 ≤ (δ * M) ^ 2 := by
    rw [mul_pow]
    refine (hl j).trans (mul_le_mul_of_nonneg_left (le_trans ?_ key) (sq_nonneg δ))
    exact Finset.single_le_sum (f := fun j => ∫ z in univ ×ˢ N.cutPart χ j, (β z.1 * ‖g j z‖) ^ 2)
      (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j)
  refine ⟨key', fun ψ hψ hψ1 => ?_⟩
  have hχβ {f : Y → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
      IsSmoothFunctionFamily fun t y => f y * β t :=
    (hf.comp contMDiff_snd).mul (hβ.contMDiff.comp contMDiff_fst)
  have h1 := sum_normalMean_sq_le hS hX hG ⟨M₀, hM₀⟩
    (χ := fun _ : Unit => fun t y => ψ t y * ((∑ j, χ j y) * β t))
    (fun _ => hψ.mul_of_contMDiff (hχβ (.sum fun j _ => hχ.contMDiff j)))
    (fun j => hψ.mul_of_contMDiff (hχβ (hχ.contMDiff j))) fun t y _ => by
      have h1 := (N.sum_eq (y := y) (f := fun j => χ j y) fun j hj =>
        hχ.tsupport_subset j (subset_tsupport _ hj)).2 (fun x => (ψ t y * (x * β t)) ^ 2) (by simp)
      simp [h1]
  simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul] at h1
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg hδ hM0)).1 (h1.trans ?_)
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left key (sq_nonneg δ))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => le_trans ?_ (hl j)
  have h0 : (tsupport fun p : ℝ × Y => ψ p.1 p.2 * (χ j p.2 * β p.1)) ⊆
      Prod.snd ⁻¹' tsupport (χ j) := by
    refine closure_minimal (fun p hp => subset_tsupport _ fun h => hp ?_)
      ((isClosed_tsupport _).preimage continuous_snd)
    simp only [h, zero_mul, mul_zero]
  obtain ⟨h2, h3⟩ := h.normalMean_sq_eq_line hN hS hX ⟨M₀, hM₀⟩ hG hGV (hg j) (hgX j)
    (hψ.mul_of_contMDiff (hχβ (hχ.contMDiff j))) fun p hp => hχ.tsupport_subset j (h0 hp)
  rw [h3]
  refine setIntegral_mono h2 ((N.chart j).integrableOn (hg j) (hgM j) hβ.continuous hβi
    (hχ.contMDiff j).continuous (hχ.mem_Icc j)) fun z => ?_
  have h4 := hχ.mem_Icc j ((N.chart j).toFun (z.2, 0))
  have h5 := hψ1 z.1 ((N.chart j).toFun (z.2, 0))
  have h6 := mul_nonneg (mul_nonneg h4.1 (hβ0 z.1)) (norm_nonneg (g j z))
  dsimp only
  rw [mul_assoc (ψ _ _)]
  exact pow_le_pow_left₀ (mul_nonneg h5.1 h6) (mul_le_of_le_one_left h6 h5.2) 2

end SeibergWitten.VortexEnd
