import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.SaddleArc
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Cancellation.Push
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Equivariant
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Charts at the two ends of a branch

A branch from a source to a saddle of index one has a linear chart at each end, and moving the
saddle chart along the flow makes them meet at a common point of the branch. The points of the
axis at the saddle on either side of it come from the sources of the two branches.

## Main results

* `LinearZeroFlow.exists_linearCharts_common_point`: linear charts meeting on the branch;
* `LinearZeroFlow.IsBranchCharts.tendsto_neg`: the other side comes from the other source.
-/

noncomputable section

open Set Filter Metric Real
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon

open MorseDynamics

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A linear chart moved along the flow is a linear chart. -/
theorem IsLinearChart.trans_time {n i : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {X : M → EuclideanSpace ℝ (Fin n)} {p : M}
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))} {φ : ℝ → M → M}
    (hc : IsLinearChart X p i e) (hφ : IsFlowOf φ X) {t : ℝ} (hp : φ t p = p) :
    IsLinearChart X p i
      ((hφ.timeDiffeo t).toHomeomorph.toOpenPartialHomeomorph.trans e) := by
  set e' := (hφ.timeDiffeo t).toHomeomorph.toOpenPartialHomeomorph.trans e
  have hat : e' ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M :=
    e'.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hc.mem_atlas).comp
        (hφ.contMDiff_time t).contMDiffOn fun x hx => hx.2)
      ((hφ.contMDiff_time (-t)).comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hc.mem_atlas).mono fun y hy => hy.1))
  refine ⟨hat, ⟨trivial, ?_⟩, ?_, fun x hx l => ?_⟩
  · change φ t p ∈ e.source
    rw [hp]; exact hc.mem_source
  · change e (φ t p) = 0
    rw [hp]; exact hc.map_center
  · have hx' : φ t x ∈ e.source := hx.2
    have h1 := hφ.hasDerivAt_chart (t := 0) hat (x := x) (by rwa [hφ.map_zero])
    have h2 := hφ.hasDerivAt_chart (t := 0) hc.mem_atlas (x := φ t x) (by rwa [hφ.map_zero])
    have hfun : (fun r => e' (φ r x)) = fun r => e (φ r (φ t x)) := funext fun r => by
      change e (φ t (φ r x)) = _
      rw [← hφ.map_add, ← hφ.map_add, add_comm]
    rw [hfun] at h1
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v l) (h1.unique h2)
    simp only [chartVelocity, hφ.map_zero, e'.left_inv hx, e.left_inv hx'] at h
    exact h.trans (hc.differential_apply _ hx' l)

namespace MorseDynamics

/-- The linear flow of index one on a vector, split along the first axis. -/
theorem linFlow_one_eq (t : ℝ) (a : Space) :
    linFlow 1 t a = EuclideanSpace.single 0 (exp (-t) * a 0) + exp t • perp a := by
  ext l
  fin_cases l <;> simp [linFlow_apply, morseSign, perp]

end MorseDynamics

namespace LinearZeroFlow

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {p q : M.carrier}

variable (H) in
/-- Linear charts at a source and at a saddle of index one, each containing a large cube, in both
of which one point of a branch between them is the first basis vector. -/
structure IsBranchCharts (p q : M.carrier)
    (e f : OpenPartialHomeomorph M.carrier Space) : Prop where
  source : IsLinearChart H.field p 0 e
  saddle : IsLinearChart H.field q 1 f
  box_source : coordBox 4 ⊆ e.target
  box_saddle : coordBox 4 ⊆ f.target
  common : e.symm (EuclideanSpace.single 0 1) = f.symm (EuclideanSpace.single 0 1)

/-- Linear charts at the ends of a branch, each containing a large cube, in both of which one
point of the branch is the first basis vector. -/
theorem exists_linearCharts_common_point {x : M.carrier} (hp : p ∈ H.zeros 0)
    (hq : q ∈ H.zeros 1) (hxp : Tendsto (fun t => H.flow t x) atBot (𝓝 p))
    (hxq : Tendsto (fun t => H.flow t x) atTop (𝓝 q)) :
    ∃ e f, IsBranchCharts H p q e f := by
  have hpq : p ≠ q := fun h => LinearZeroFlow.ne_of_mem_zeros_zero_of_mem_zeros_one hp (h ▸ hq) rfl
  have hmove : ∀ {i z}, z ∈ H.zeros i → ∀ s, H.flow s x = z → x = z := fun {i z} hz s h => by
    rw [← H.isFlow.neg_apply s x, h, H.flow_zero_eq hz]
  have hxne : x ≠ q := fun h => hpq
    (tendsto_nhds_unique hxp (by simp [h, H.flow_zero_eq hq]))
  have hxnp : x ≠ p := fun h => hpq.symm
    (tendsto_nhds_unique hxq (by simp [h, H.flow_zero_eq hp]))
  -- the chart at the saddle
  obtain ⟨φ, hφ, r, hr, hsub⟩ := H.exists_chart_box hq
  obtain ⟨t₁, ht₁, hb₁, hz₁⟩ := (hφ.tendsto_atTop_iff H.isFlow H.contMDiff_field
    (r := r / 4) (by linarith) fun y hy => hsub fun l => (hy l).trans (by linarith)).1 hxq
  set u := φ (H.flow t₁ x) 0
  have haxis : φ (H.flow t₁ x) = EuclideanSpace.single 0 u := by
    ext l
    fin_cases l
    · simp [u]
    · simpa using hz₁ 1 (by simp [morseSign])
    · simpa using hz₁ 2 (by simp [morseSign])
  have hu : u ≠ 0 := fun h => hxne (hmove hq t₁ (φ.injOn ht₁ hφ.mem_source (by
    rw [haxis, h, hφ.map_center]
    ext l; simp)))
  have hcu : (u⁻¹ : ℝ) ≠ 0 := inv_ne_zero hu
  set L : Space ≃L[ℝ] Space := ContinuousLinearEquiv.smulLeft (Units.mk0 u⁻¹ hcu)
  have hL : ∀ y, L y = u⁻¹ • y := fun y => rfl
  have hLs : ∀ y, L.symm y = u • y := fun y => L.injective (by
    rw [L.apply_symm_apply, hL, smul_smul, inv_mul_cancel₀ hu, one_smul])
  have hf₀ := GraphSplitting.isLinearChart_transHomeomorph hφ (L := L) fun y => by
    ext l; simp [rateMap, hL]; ring
  set f₀ := φ.transHomeomorph L.toHomeomorph
  have hf₀box : coordBox 4 ⊆ f₀.target := fun y hy => hsub fun l => by
    change |L.symm y l| ≤ r
    rw [hLs, PiLp.smul_apply, smul_eq_mul, abs_mul]
    nlinarith [hy l, hb₁ 0, abs_nonneg (y l), abs_nonneg u]
  set x₀ := H.flow t₁ x
  have hx₀ : f₀ x₀ = EuclideanSpace.single 0 1 := by
    change L (φ x₀) = _
    rw [haxis, hL]
    ext l
    fin_cases l <;> simp [hu]
  -- the chart at the source
  obtain ⟨χ, hχ⟩ := (H.isLinearZero 0 p hp).exists_chart
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 χ.open_target 0
    (hχ.map_center ▸ χ.map_source hχ.mem_source)
  obtain ⟨r', hr', hsub'⟩ := exists_coordBox_subset
    (Filter.inter_mem (χ.open_target.mem_nhds (hχ.map_center ▸ χ.map_source hχ.mem_source))
      (Metric.ball_mem_nhds (0 : Space) (show (0 : ℝ) < ε / 16 by positivity)))
  obtain ⟨t₂, ht₂, hb₂, -⟩ := (hχ.tendsto_atBot_iff H.isFlow H.contMDiff_field hr'
    fun y hy => (hsub' hy).1).1 ((H.tendsto_atBot_flow_iff t₁).2 hxp)
  set y := χ (H.flow t₂ x₀)
  have hy0 : y ≠ 0 := fun h => hxnp (hmove hp (t₂ + t₁) (by
    rw [H.isFlow.map_add]
    exact χ.injOn ht₂ hχ.mem_source (h.trans hχ.map_center.symm)))
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
  have hyε : ‖y‖ < ε / 16 := by simpa using (hsub' hb₂).2
  set R := Submodule.reflection (ℝ ∙ (‖y‖⁻¹ • y - EuclideanSpace.single 0 1))ᗮ
  have hR : R (‖y‖⁻¹ • y) = EuclideanSpace.single 0 1 :=
    Submodule.reflection_sub (by simp [norm_smul, hny.ne'])
  set A : Space ≃L[ℝ] Space := (ContinuousLinearEquiv.smulLeft
    (Units.mk0 ‖y‖⁻¹ (inv_ne_zero hny.ne'))).trans R.toContinuousLinearEquiv
  have hA : ∀ z, A z = R (‖y‖⁻¹ • z) := fun z => rfl
  have he := GraphSplitting.isLinearChart_transHomeomorph hχ (L := A) fun z => by
    have hid : ∀ w : Space, rateMap 0 w = w := fun w => by ext l; simp [rateMap, morseSign]
    rw [hid, hid]
  have hebox : coordBox 4 ⊆ (χ.transHomeomorph A.toHomeomorph).target := fun z hz => by
    refine hball (mem_ball_zero_iff.2 ?_)
    change ‖A.symm z‖ < ε
    have hAs : ‖A.symm z‖ = ‖y‖ * ‖z‖ := by
      have h := congrArg norm (A.apply_symm_apply z)
      rw [hA, LinearIsometryEquiv.norm_map, norm_smul, norm_inv, norm_norm] at h
      rw [← h]
      field_simp
    have hz12 : ‖z‖ ≤ 12 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      simp only [Fin.sum_univ_three, Real.norm_eq_abs]
      nlinarith [hz 0, hz 1, hz 2, abs_nonneg (z 0), abs_nonneg (z 1), abs_nonneg (z 2)]
    rw [hAs]
    nlinarith [norm_nonneg z]
  set e := χ.transHomeomorph A.toHomeomorph
  set y₀ := H.flow t₂ x₀
  have hey : e y₀ = EuclideanSpace.single 0 1 := (hA y).trans hR
  set f := ((H.isFlow.timeDiffeo (-t₂)).toHomeomorph.toOpenPartialHomeomorph.trans f₀)
  have hf := hf₀.trans_time H.isFlow (H.flow_zero_eq hq (-t₂))
  have hfy : f y₀ = EuclideanSpace.single 0 1 := by
    change f₀ (H.flow (-t₂) (H.flow t₂ x₀)) = _
    rw [H.isFlow.neg_apply, hx₀]
  have hys : y₀ ∈ f.source := ⟨trivial, by
    change H.flow (-t₂) (H.flow t₂ x₀) ∈ f₀.source
    rw [H.isFlow.neg_apply]
    exact ht₁⟩
  have hes : e.symm (EuclideanSpace.single 0 1) = y₀ := by
    rw [← hey, e.left_inv ht₂]
  refine ⟨e, f, he, hf, hebox, fun z hz => ⟨hf₀box hz, trivial⟩, ?_⟩
  rw [hes, ← hfy, f.left_inv hys]

/-- Axis points of the large cube. -/
theorem single_mem_coordBox {c : ℝ} (hc : |c| ≤ 4) :
    (EuclideanSpace.single 0 c : Space) ∈ coordBox 4 := fun l => by
  fin_cases l <;> simp [hc]

namespace IsBranchCharts

variable {e f : OpenPartialHomeomorph M.carrier Space} (hc : IsBranchCharts H p q e f)
include hc

/-- Axis points at the saddle on the same side lie on one orbit. -/
theorem flow_axis {a c : ℝ} (ha : |a| ≤ 4) (hc' : |c| ≤ 4) (hac : 0 < c / a) :
    H.flow (log (c / a)) (f.symm (EuclideanSpace.single 0 c)) =
      f.symm (EuclideanSpace.single 0 a) := by
  have hl : linFlow 1 (log (c / a)) (EuclideanSpace.single 0 c : Space) =
      EuclideanSpace.single 0 a := by
    have hc0 : c ≠ 0 := fun h => by simp [h] at hac
    rw [linFlow_one_eq, exp_neg, exp_log hac, inv_div]
    simp [hc0]
  have hm : linFlow 1 (log (c / a)) (EuclideanSpace.single 0 c : Space) ∈ coordBox 4 := by
    rw [hl]; exact single_mem_coordBox ha
  rw [hc.saddle.flow_symm H.isFlow H.contMDiff_field hc.box_saddle (single_mem_coordBox hc') hm,
    hl]

/-- The points of the cube at the source come from the source. -/
theorem tendsto_source {y : Space} (hy : y ∈ coordBox 4) :
    Tendsto (fun t => H.flow t (e.symm y)) atBot (𝓝 p) :=
  (hc.source.tendsto_atBot_iff H.isFlow H.contMDiff_field (by norm_num) hc.box_source).2 ⟨0, by
    rw [H.isFlow.map_zero, e.right_inv (hc.box_source hy)]
    exact ⟨e.map_target (hc.box_source hy), hy, fun l hl =>
      absurd (morseSign_eq_neg_one_iff.1 hl) (by omega)⟩⟩

/-- The saddle is the centre of its chart. -/
theorem symm_saddle_zero : f.symm (EuclideanSpace.single 0 (0 : ℝ)) = q := by
  rw [show (EuclideanSpace.single 0 (0 : ℝ) : Space) = 0 by ext l; simp, ← hc.saddle.map_center,
    f.left_inv hc.saddle.mem_source]

/-- The axis at the saddle on the side of the branch comes from the source. -/
theorem tendsto_pos {a : ℝ} (ha : 0 < a) (ha4 : a ≤ 4) :
    Tendsto (fun t => H.flow t (f.symm (EuclideanSpace.single 0 a))) atBot (𝓝 p) := by
  rw [← hc.flow_axis (a := a) (c := 1) (by rw [abs_of_pos ha]; exact ha4) (by norm_num)
    (by positivity), ← hc.common]
  exact (H.tendsto_atBot_flow_iff _).2 (hc.tendsto_source (single_mem_coordBox (by norm_num)))

/-- The axis at the saddle on the other side comes from the source of the other branch. -/
theorem tendsto_neg {p' x' : M.carrier} (hne : p ≠ p') (hp' : p' ∈ H.zeros 0) (hq : q ∈ H.zeros 1)
    (hx'p : Tendsto (fun t => H.flow t x') atBot (𝓝 p'))
    (hx'q : Tendsto (fun t => H.flow t x') atTop (𝓝 q)) {a : ℝ} (ha : a < 0) (ha4 : -4 ≤ a) :
    Tendsto (fun t => H.flow t (f.symm (EuclideanSpace.single 0 a))) atBot (𝓝 p') := by
  obtain ⟨t', ht', hb', hz'⟩ := (hc.saddle.tendsto_atTop_iff H.isFlow H.contMDiff_field
    (by norm_num) hc.box_saddle).1 hx'q
  set c := f (H.flow t' x') 0
  have hax : f (H.flow t' x') = EuclideanSpace.single 0 c := by
    ext l
    fin_cases l
    · simp [c]
    · simpa using hz' 1 (by simp [morseSign])
    · simpa using hz' 2 (by simp [morseSign])
  have hx'' : f.symm (EuclideanSpace.single 0 c) = H.flow t' x' := by
    rw [← hax, f.left_inv ht']
  have hlim : Tendsto (fun t => H.flow t (H.flow t' x')) atBot (𝓝 p') :=
    (H.tendsto_atBot_flow_iff t').2 hx'p
  rw [← hx''] at hlim
  have hc0 : c < 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · exact h
    · exfalso
      rw [h, hc.symm_saddle_zero] at hlim
      have hqq : Tendsto (fun t => H.flow t q) atBot (𝓝 q) := by simp [H.flow_zero_eq hq]
      exact ne_of_mem_zeros_zero_of_mem_zeros_one hp' hq (tendsto_nhds_unique hlim hqq)
    · exact absurd (tendsto_nhds_unique (hc.tendsto_pos h ((le_abs_self c).trans (hb' 0))) hlim)
        hne
  rw [← hc.flow_axis (a := a) (c := c) (abs_le.2 ⟨ha4, by linarith⟩) (hb' 0)
    (div_pos_of_neg_of_neg hc0 ha)]
  exact (H.tendsto_atBot_flow_iff _).2 hlim

/-- The axis at the source up to `1` and the axis at the saddle short of `1` are disjoint. -/
theorem disjoint_axes {p' x' : M.carrier} (hne : p ≠ p') (hp : p ∈ H.zeros 0)
    (hp' : p' ∈ H.zeros 0) (hq : q ∈ H.zeros 1)
    (hx'p : Tendsto (fun t => H.flow t x') atBot (𝓝 p'))
    (hx'q : Tendsto (fun t => H.flow t x') atTop (𝓝 q)) :
    Disjoint ((fun z : ℝ => e.symm (EuclideanSpace.single 0 z)) '' Icc (-1) 1)
      ((fun z : ℝ => f.symm (EuclideanSpace.single 0 z)) '' Icc (-1) (4 / 5)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨z, hz, rfl⟩ ⟨a, ha, haz⟩
  have hz4 : |z| ≤ 4 := abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hlim := hc.tendsto_source (single_mem_coordBox hz4)
  rw [← show f.symm (EuclideanSpace.single 0 a) = e.symm (EuclideanSpace.single 0 z) from haz]
    at hlim
  rcases lt_trichotomy a 0 with h | h | h
  · exact hne (tendsto_nhds_unique hlim
      (hc.tendsto_neg hne hp' hq hx'p hx'q h (by linarith [ha.1])))
  · refine (fun h => ne_of_mem_zeros_zero_of_mem_zeros_one hp h rfl) ?_
    rw [h, hc.symm_saddle_zero] at hlim
    have hqq : Tendsto (fun t => H.flow t q) atBot (𝓝 q) := by simp [H.flow_zero_eq hq]
    rwa [← tendsto_nhds_unique hqq hlim]
  · have hflow := hc.flow_axis (a := 1) (c := a) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith [ha.2]⟩) (by positivity)
    rw [div_one, ← hc.common, show f.symm (EuclideanSpace.single 0 a) =
      e.symm (EuclideanSpace.single 0 z) from haz] at hflow
    have hl : linFlow 0 (log a) (EuclideanSpace.single 0 z : Space) =
        EuclideanSpace.single 0 (a * z) := by
      ext l; fin_cases l <;> simp [morseSign, exp_log h]
    have hm : linFlow 0 (log a) (EuclideanSpace.single 0 z : Space) ∈ coordBox 4 := by
      rw [hl]
      refine single_mem_coordBox ?_
      rw [abs_mul, abs_of_pos h]
      nlinarith [abs_nonneg z, ha.2]
    rw [hc.source.flow_symm H.isFlow H.contMDiff_field hc.box_source
      (single_mem_coordBox hz4) hm, hl] at hflow
    have h1 := congrArg e hflow
    rw [e.right_inv (hl ▸ hc.box_source hm),
      e.right_inv (hc.box_source (single_mem_coordBox (by norm_num)))] at h1
    have h2 := congrArg (fun w : Space => w 0) h1
    simp at h2
    nlinarith [hz.2, ha.2]

end IsBranchCharts

end LinearZeroFlow

end Canon
