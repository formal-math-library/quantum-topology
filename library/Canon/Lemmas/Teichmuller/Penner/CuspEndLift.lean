/-
The lift of a punctured disc at a puncture of a surface of finite area.
-/
import Canon.Lemmas.Teichmuller.Penner.CuspArea
import Canon.Lemmas.Teichmuller.Penner.CuspNormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Convex.PathConnected

/-!
# Lifts of punctured discs

Let a punctured disc at the puncture `v` of a hyperbolic surface be given by the coordinate
`exp z`. A lift `Φ : ℂ → ℍ` of it turns `z ↦ z + 2 π i` into an element `g` of the group. If the
surface has finite area, `g` is a translation in suitable coordinates, and in these coordinates
the image of each left half-plane contains a horoball and is, far to the left, as high as one
likes.

* `Teichmuller.IsEndLift`: the data.
* `Teichmuller.IsEndLift.closure_image_subset`: the image of a left half-plane has its frontier
  in the image of the boundary line.
* `Teichmuller.IsEndLift.exists_re_lt_notMem`: the lift leaves the translates of compact sets.
* `Teichmuller.IsEndLift.exists_horoball`: the horoballs.
-/

open UpperHalfPlane Topology MeasureTheory Set Filter
open scoped MatrixGroups

namespace Teichmuller

/-- The map `Φ` lifts to the upper half-plane the punctured disc `z ↦ E (exp z)` at the puncture
`v`, and `g` is the element of the group by which it changes after one turn. -/
structure IsEndLift {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
    (Δ : Subgroup SL(2, ℝ)) (p : ℍ → S) (ι : S → Sbar) (v : Sbar) (E : ℂ → Sbar)
    (g : SL(2, ℝ)) (Φ : ℂ → ℍ) : Prop where
  /-- The projection uniformises the surface. -/
  uniformization : IsUniformization Δ p
  /-- The inclusion is continuous. -/
  continuous_incl : Continuous ι
  /-- The point is a puncture. -/
  notMem_range : v ∉ range ι
  /-- The chart of the closed surface is an open embedding. -/
  isOpenEmbedding_chart : IsOpenEmbedding E
  /-- The chart is centred at the puncture. -/
  chart_zero : E 0 = v
  /-- The element of one turn belongs to the group. -/
  mem : g ∈ Δ
  /-- The lift is continuous. -/
  continuous_lift : Continuous Φ
  /-- The lift is open. -/
  isOpenMap_lift : IsOpenMap Φ
  /-- One turn is `g`. -/
  apply_add : ∀ z : ℂ, Φ (z + 2 * Real.pi * Complex.I) = g • Φ z
  /-- The lift lies over the punctured disc. -/
  proj_apply : ∀ z : ℂ, ι (p (Φ z)) = E (Complex.exp z)

namespace IsEndLift

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]
  {Δ : Subgroup SL(2, ℝ)} {p : ℍ → S} {ι : S → Sbar} {v : Sbar} {E : ℂ → Sbar}
  {g : SL(2, ℝ)} {Φ : ℂ → ℍ}

/-- Several turns are a power of `g`. -/
theorem apply_add_int (L : IsEndLift Δ p ι v E g Φ) (n : ℤ) (z : ℂ) :
    Φ (z + n * (2 * Real.pi * Complex.I)) = g ^ n • Φ z := by
  induction n using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, mul_smul, ← L.apply_add, ← ih]
    congr 1
    push_cast
    ring
  | pred k ih =>
    have h := L.apply_add (z - 2 * Real.pi * Complex.I)
    rw [sub_add_cancel] at h
    rw [zpow_sub_one, mul_smul, h, inv_smul_smul, ← ih]
    congr 1
    push_cast
    ring

/-- Points of the lift with the same image differ by whole turns. -/
theorem exists_zpow_smul_eq (L : IsEndLift Δ p ι v E g Φ) {u u' : ℍ} {a : ℝ}
    (hu : u ∈ Φ '' {z | z.re < a}) (hu' : u' ∈ range Φ) (h : p u = p u') :
    ∃ n : ℤ, u' = g ^ n • u := by
  obtain ⟨z, -, rfl⟩ := hu
  obtain ⟨w, rfl⟩ := hu'
  have he : Complex.exp w = Complex.exp z := L.isOpenEmbedding_chart.injective
    (by rw [← L.proj_apply, ← L.proj_apply, h])
  obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  exact ⟨n, L.apply_add_int n z⟩

/-- A part of the image of a left half-plane in which the powers of `g` move no point to another
one injects into the surface. -/
theorem injOn (L : IsEndLift Δ p ι v E g Φ) {a : ℝ} {A : Set ℍ} (hA : A ⊆ Φ '' {z | z.re < a})
    (h : ∀ n : ℤ, ∀ u ∈ A, g ^ n • u ∈ A → g ^ n • u = u) : InjOn p A := by
  intro u hu u' hu' he
  obtain ⟨n, rfl⟩ := L.exists_zpow_smul_eq (hA hu) (image_subset_range _ _ (hA hu')) he
  exact (h n u hu hu').symm

/-- The closure of the image of a left half-plane adds only points of the image of the boundary
line. -/
theorem closure_image_subset [T2Space Sbar] (L : IsEndLift Δ p ι v E g Φ) (a : ℝ) :
    closure (Φ '' {z | z.re < a}) ⊆ Φ '' {z | z.re ≤ a} := by
  intro q hq
  have := L.uniformization.1
  obtain ⟨K, hK, hqK⟩ := exists_compact_mem_nhds q
  -- near `v` the lift avoids the orbit of `K`
  have hC : IsClosed ((fun u => ι (p u)) '' K) :=
    (hK.image (L.continuous_incl.comp L.uniformization.2.1.continuous)).isClosed
  have h0 : E ⁻¹' ((fun u => ι (p u)) '' K)ᶜ ∈ 𝓝 (0 : ℂ) := by
    refine L.isOpenEmbedding_chart.continuous.continuousAt.preimage_mem_nhds
      (hC.isOpen_compl.mem_nhds ?_)
    rw [L.chart_zero]
    rintro ⟨u, -, hu⟩
    exact L.notMem_range ⟨_, hu⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  -- the rest of a period is compact
  set Q : Set ℂ := Icc (Real.log ε) a ×ℂ Icc (0 : ℝ) (2 * Real.pi)
  have hQ : IsCompact (Φ '' Q) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image L.continuous_lift
  have hfin : Set.Finite {γ : Δ | ((γ • ·) '' (Φ '' Q) ∩ K).Nonempty} :=
    ProperlyDiscontinuousSMul.finite_disjoint_inter_image hQ hK
  set F := {γ : Δ | ((γ • ·) '' (Φ '' Q) ∩ K).Nonempty ∧ ∃ n : ℤ, g ^ n = γ}
  have hF : F.Finite := hfin.subset fun γ hγ => hγ.1
  set C := ⋃ γ ∈ F, (γ • ·) '' (Φ '' Q)
  have hCclosed : IsClosed C :=
    hF.isClosed_biUnion fun γ _ => (hQ.image (continuous_const_smul γ)).isClosed
  have hsub : K ∩ Φ '' {z | z.re < a} ⊆ C := by
    rintro _ ⟨hzK, z, hz, rfl⟩
    have hre : Real.log ε ≤ z.re := by
      by_contra hlt
      have hmem : Complex.exp z ∈ Metric.ball (0 : ℂ) ε := by
        rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_log hε]
        exact Real.exp_lt_exp.2 (not_le.1 hlt)
      exact hball hmem ⟨Φ z, hzK, L.proj_apply z⟩
    set n := ⌊z.im / (2 * Real.pi)⌋
    set z' : ℂ := z + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
    have hz' : z' ∈ Q := by
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
      · simp [z', hre]
      · simpa [z'] using hz.le
      all_goals
        have e : z'.im = 2 * Real.pi * Int.fract (z.im / (2 * Real.pi)) := by
          rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity)]
          simp [z', n]
          ring
        rw [e]
      · exact mul_nonneg (by positivity) (Int.fract_nonneg _)
      · exact mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le
    have e : g ^ n • Φ z' = Φ z := by
      rw [← L.apply_add_int]
      congr 1
      simp only [z']
      push_cast
      ring
    refine mem_biUnion (x := (⟨g ^ n, Δ.zpow_mem L.mem n⟩ : Δ)) ⟨?_, n, rfl⟩
      ⟨Φ z', mem_image_of_mem Φ hz', e⟩
    exact ⟨Φ z, ⟨Φ z', mem_image_of_mem Φ hz', e⟩, hzK⟩
  have hqC : q ∈ C := by
    refine closure_minimal hsub hCclosed ?_
    rw [mem_closure_iff_nhds] at hq ⊢
    intro U hU
    obtain ⟨x, ⟨hxU, hxK⟩, hx⟩ := hq (U ∩ K) (inter_mem hU hqK)
    exact ⟨x, hxU, hxK, hx⟩
  obtain ⟨γ, ⟨-, n, hn⟩, _, ⟨z, hz, rfl⟩, rfl⟩ := mem_iUnion₂.1 hqC
  refine ⟨z + n * (2 * Real.pi * Complex.I), ?_, ?_⟩
  · simpa using hz.1.2
  · rw [L.apply_add_int, hn]
    rfl

/-- A connected set off the image of the boundary line that meets the image of a left half-plane
lies in it. -/
theorem subset_of_isPreconnected [T2Space Sbar] (L : IsEndLift Δ p ι v E g Φ) {a : ℝ}
    {C : Set ℍ} (hC : IsPreconnected C) (hline : ∀ z : ℂ, z.re = a → Φ z ∉ C)
    (hmeet : (C ∩ Φ '' {z | z.re < a}).Nonempty) : C ⊆ Φ '' {z | z.re < a} := by
  refine hC.subset_of_closure_inter_subset
    (L.isOpenMap_lift _ (isOpen_lt Complex.continuous_re continuous_const)) hmeet ?_
  rintro q ⟨hq, hqC⟩
  obtain ⟨z, hz, rfl⟩ := L.closure_image_subset a hq
  exact ⟨z, lt_of_le_of_ne hz (fun h => hline z h hqC), rfl⟩

/-- Far to the left the lift avoids a set that the orbit of a compact set covers. -/
theorem exists_re_lt_notMem [T2Space Sbar] (L : IsEndLift Δ p ι v E g Φ) {B K : Set ℍ}
    (hK : IsCompact K) (hB : ∀ u ∈ B, ∃ k ∈ K, p k = p u) :
    ∃ b : ℝ, ∀ z : ℂ, z.re < b → Φ z ∉ B := by
  have hC : IsClosed ((fun u => ι (p u)) '' K) :=
    (hK.image (L.continuous_incl.comp L.uniformization.2.1.continuous)).isClosed
  have h0 : E ⁻¹' ((fun u => ι (p u)) '' K)ᶜ ∈ 𝓝 (0 : ℂ) := by
    refine L.isOpenEmbedding_chart.continuous.continuousAt.preimage_mem_nhds
      (hC.isOpen_compl.mem_nhds ?_)
    rw [L.chart_zero]
    rintro ⟨u, -, hu⟩
    exact L.notMem_range ⟨_, hu⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h0
  refine ⟨Real.log ε, fun z hz hzB => ?_⟩
  obtain ⟨k, hk, hkz⟩ := hB _ hzB
  have hmem : Complex.exp z ∈ Metric.ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.exp_log hε]
    exact Real.exp_lt_exp.2 hz
  refine hball hmem ⟨k, hk, ?_⟩
  rw [← L.proj_apply z, ← hkz]

/-- The image of a vertical line is covered by the translates of a rectangle in any coordinates. -/
theorem exists_line_box (L : IsEndLift Δ p ι v E g Φ) (c : SL(2, ℝ)) (a : ℝ) :
    ∃ M y₀ y₁ : ℝ, 0 < y₀ ∧ y₀ ≤ y₁ ∧ ∀ z : ℂ, z.re = a → ∃ n : ℤ, ∃ u : ℍ,
      (|u.re| ≤ M ∧ y₀ ≤ u.im ∧ u.im ≤ y₁) ∧ Φ z = g ^ n • c • u := by
  have hseg : IsCompact ((fun z => c⁻¹ • Φ z) '' (Icc a a ×ℂ Icc (0 : ℝ) (2 * Real.pi))) :=
    (isCompact_Icc.reProdIm isCompact_Icc).image
      ((continuous_const_smul _).comp L.continuous_lift)
  obtain ⟨M, y₀, y₁, hy₀, hy₀₁, hbox⟩ := exists_box hseg
  refine ⟨M, y₀, y₁, hy₀, hy₀₁, fun z hz => ?_⟩
  set n := ⌊z.im / (2 * Real.pi)⌋
  set z' : ℂ := z + ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I)
  refine ⟨n, c⁻¹ • Φ z', hbox _ ⟨z', ⟨by simp [z', hz], ?_⟩, rfl⟩, ?_⟩
  · have e : z'.im = 2 * Real.pi * Int.fract (z.im / (2 * Real.pi)) := by
      rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity)]
      simp [z', n]
      ring
    show z'.im ∈ Icc _ _
    rw [e]
    exact ⟨mul_nonneg (by positivity) (Int.fract_nonneg _),
      mul_le_of_le_one_right (by positivity) (Int.fract_lt_one _).le⟩
  · rw [smul_inv_smul, ← L.apply_add_int]
    congr 1
    simp only [z']
    push_cast
    ring

/-- A connected set of the plane is carried by a coordinate to a connected set. -/
theorem isPreconnected_smul_convex (c : SL(2, ℝ)) {U : Set ℂ} (hU : Convex ℝ U)
    (hpos : ∀ z ∈ U, 0 < z.im) : IsPreconnected ((fun w : ℍ => c • w) '' {w : ℍ | (w : ℂ) ∈ U}) := by
  refine IsPreconnected.image ?_ _ (continuous_const_smul c).continuousOn
  rw [← UpperHalfPlane.isEmbedding_coe.isInducing.isPreconnected_image]
  convert hU.isPreconnected using 1
  ext z
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact hw, fun hz => ⟨⟨z, hpos z hz⟩, hz, rfl⟩⟩

/-- The strip below a height is connected in any coordinates. -/
theorem isPreconnected_smul_below (c : SL(2, ℝ)) (y : ℝ) :
    IsPreconnected ((fun w : ℍ => c • w) '' {w : ℍ | w.im < y}) := by
  have h := isPreconnected_smul_convex c
    (((convex_Ioo (0 : ℝ) y).linear_preimage Complex.imLm)) (fun z hz => hz.1)
  convert h using 3
  ext w
  exact ⟨fun hw => ⟨w.im_pos, hw⟩, fun hw => hw.2⟩

/-- The half-plane above a height is connected in any coordinates. -/
theorem isPreconnected_smul_above (c : SL(2, ℝ)) {y : ℝ} (hy : 0 ≤ y) :
    IsPreconnected ((fun w : ℍ => c • w) '' {w : ℍ | y < w.im}) :=
  isPreconnected_smul_convex c ((convex_Ioi y).linear_preimage Complex.imLm)
    (fun _ hz => hy.trans_lt hz)

/-- The points to the right of a line through the origin form a connected set in any
coordinates. -/
theorem isPreconnected_smul_right (c : SL(2, ℝ)) (κ m : ℝ) :
    IsPreconnected ((fun w : ℍ => c • w) '' {w : ℍ | m < w.re - κ * w.im}) := by
  have h := isPreconnected_smul_convex c
    (((convex_Ioi m).linear_preimage (Complex.reLm - κ • Complex.imLm)).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)) (fun z hz => hz.2)
  convert h using 3
  ext w
  exact ⟨fun hw => ⟨hw, w.im_pos⟩, fun hw => hw.1⟩

/-- The points to the left of a line through the origin form a connected set in any
coordinates. -/
theorem isPreconnected_smul_left (c : SL(2, ℝ)) (κ m : ℝ) :
    IsPreconnected ((fun w : ℍ => c • w) '' {w : ℍ | w.re - κ * w.im < m}) := by
  have h := isPreconnected_smul_convex c
    (((convex_Iio m).linear_preimage (Complex.reLm - κ • Complex.imLm)).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm)) (fun z hz => hz.2)
  convert h using 3
  ext w
  exact ⟨fun hw => ⟨hw, w.im_pos⟩, fun hw => hw.1⟩

variable {D : Set ℍ}

/-- A rectangle that reaches the boundary and in which the powers of `g` move no point to another
is not in the image of a left half-plane, for a surface of finite area. -/
theorem not_rectangle_subset (L : IsEndLift Δ p ι v E g Φ) (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) (c : SL(2, ℝ)) {a l r δ : ℝ} (hlr : l < r)
    (hδ : 0 < δ)
    (hg : ∀ n : ℤ, ∀ u : ℍ, u.re ∈ Ioo l r → u.im < δ → ∀ u' : ℍ, u'.re ∈ Ioo l r → u'.im < δ →
      g ^ n • c • u = c • u' → u' = u) :
    ¬ (fun w : ℍ => c • w) '' {u : ℍ | u.re ∈ Ioo l r ∧ u.im < δ} ⊆ Φ '' {z | z.re < a} := by
  intro hsub
  set A := (fun w : ℍ => c • w) '' {u : ℍ | u.re ∈ Ioo l r ∧ u.im < δ}
  have hA : A = (fun w : ℍ => c⁻¹ • w) ⁻¹' {u : ℍ | u.re ∈ Ioo l r ∧ u.im < δ} := by
    ext u
    exact ⟨by rintro ⟨w, hw, rfl⟩; simpa using hw, fun hu => ⟨c⁻¹ • u, hu, smul_inv_smul c u⟩⟩
  have hinj : InjOn p A := by
    refine L.injOn hsub fun n u hu hnu => ?_
    obtain ⟨w, hw, rfl⟩ := hu
    obtain ⟨w', hw', e⟩ := hnu
    obtain rfl := hg n w hw.1 hw.2 w' hw'.1 hw'.2 e.symm
    exact e.symm
  have h := L.uniformization.volume_le hD hDsurj
    (hA ▸ measurable_const_smul c⁻¹ (measurableSet_rectangle l r δ)) hinj
  rw [hA, SMulInvariantMeasure.measure_preimage_smul c⁻¹ (measurableSet_rectangle l r δ),
    volume_rectangle_eq_top hlr hδ] at h
  exact absurd hDfin (not_lt.2 h)

/-- For a surface of finite area one turn about a puncture does not act trivially. -/
theorem exists_smul_ne [T2Space Sbar] (L : IsEndLift Δ p ι v E g Φ) (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) : ∃ u : ℍ, g • u ≠ u := by
  by_contra h
  push Not at h
  have hn : ∀ (n : ℤ) (u : ℍ), g ^ n • u = u := fun n u =>
    (MulAction.stabilizer SL(2, ℝ) u).zpow_mem (show g ∈ _ from h u) n
  obtain ⟨M, y₀, y₁, hy₀, -, hline⟩ := L.exists_line_box 1 0
  have hline' : ∀ z : ℂ, z.re = 0 → |(Φ z).re| ≤ M ∧ y₀ ≤ (Φ z).im ∧ (Φ z).im ≤ y₁ := by
    intro z hz
    obtain ⟨n, u, hu, e⟩ := hline z hz
    rw [hn, one_smul] at e
    rwa [e]
  set B := {w : ℍ | |w.re| ≤ max M 0 ∧ y₀ ≤ w.im ∧ w.im ≤ max y₁ y₀}
  obtain ⟨b, hb⟩ := L.exists_re_lt_notMem (B := B) (isCompact_box _ hy₀ _)
    (fun u hu => ⟨u, hu, rfl⟩)
  set b' := min b 0 - 1
  have hb' : b' < b ∧ b' < 0 := ⟨by linarith [min_le_left b 0], by linarith [min_le_right b 0]⟩
  set T := Φ '' {z | z.re < (0 : ℝ)}
  have hlineB : ∀ z : ℂ, z.re = 0 → Φ z ∈ B := fun z hz =>
    ⟨(hline' z hz).1.trans (le_max_left _ _), (hline' z hz).2.1,
      (hline' z hz).2.2.trans (le_max_left _ _)⟩
  have step : ∀ U : Set ℍ, IsPreconnected U → Disjoint U B → (U ∩ T).Nonempty → U ⊆ T :=
    fun U hU hd hne => L.subset_of_isPreconnected hU
      (fun z hz hzU => Set.disjoint_left.1 hd hzU (hlineB z hz)) hne
  have pre := isPreconnected_smul_below 1 y₀
  have preA := isPreconnected_smul_above 1 (le_max_of_le_right hy₀.le : (0 : ℝ) ≤ max y₁ y₀)
  have preR := isPreconnected_smul_right 1 0 (max M 0)
  have preL := isPreconnected_smul_left 1 0 (-max M 0)
  simp only [one_smul, Set.image_id', zero_mul, sub_zero] at pre preA preR preL
  have dlow : Disjoint {w : ℍ | w.im < y₀} B :=
    Set.disjoint_left.2 fun w hw hwB => absurd hw (not_lt.2 hwB.2.1)
  have dhigh : Disjoint {w : ℍ | max y₁ y₀ < w.im} B :=
    Set.disjoint_left.2 fun w hw hwB => absurd hw (not_lt.2 hwB.2.2)
  have dright : Disjoint {w : ℍ | max M 0 < w.re} B :=
    Set.disjoint_left.2 fun w hw hwB => absurd hw (not_lt.2 ((le_abs_self _).trans hwB.1))
  have dleft : Disjoint {w : ℍ | w.re < -max M 0} B :=
    Set.disjoint_left.2 fun w hw hwB => absurd hw (not_lt.2 (neg_le_of_abs_le hwB.1))
  -- the low strip meets both sides, and so does the high one
  have hM : max M 0 < max M 0 + 1 := lt_add_one _
  let lowRight : ℍ := ⟨⟨max M 0 + 1, y₀ / 2⟩, half_pos hy₀⟩
  let highRight : ℍ := ⟨⟨max M 0 + 1, max y₁ y₀ + 1⟩,
    show 0 < max y₁ y₀ + 1 by linarith [le_max_right y₁ y₀]⟩
  let lowLeft : ℍ := ⟨⟨-max M 0 - 1, y₀ / 2⟩, half_pos hy₀⟩
  have hlow : lowRight.im < y₀ := half_lt_self hy₀
  have hlow' : lowLeft.im < y₀ := half_lt_self hy₀
  have hleft : lowLeft.re < -max M 0 := sub_one_lt _
  have key : {w : ℍ | w.im < y₀} ⊆ T := by
    have hw : Φ (b' : ℂ) ∈ T := ⟨b', by simpa using hb'.2, rfl⟩
    have hnot : Φ (b' : ℂ) ∉ B := hb _ (by simpa using hb'.1)
    by_cases h1 : (Φ (b' : ℂ)).im < y₀
    · exact step _ pre dlow ⟨_, h1, hw⟩
    by_cases h2 : max M 0 < (Φ (b' : ℂ)).re
    · exact step _ pre dlow ⟨lowRight, hlow, step _ preR dright ⟨_, h2, hw⟩ hM⟩
    by_cases h3 : (Φ (b' : ℂ)).re < -max M 0
    · exact step _ pre dlow ⟨lowLeft, hlow', step _ preL dleft ⟨_, h3, hw⟩ hleft⟩
    have h4 : max y₁ y₀ < (Φ (b' : ℂ)).im := by
      by_contra h4
      exact hnot ⟨abs_le.2 ⟨not_lt.1 h3, not_lt.1 h2⟩, not_lt.1 h1, not_lt.1 h4⟩
    have h5 : highRight ∈ T := step _ preA dhigh ⟨_, h4, hw⟩
      (show max y₁ y₀ < max y₁ y₀ + 1 from lt_add_one _)
    exact step _ pre dlow ⟨lowRight, hlow, step _ preR dright ⟨highRight, hM, h5⟩ hM⟩
  refine L.not_rectangle_subset hD hDsurj hDfin 1 (l := 0) (r := 1) (δ := y₀) one_pos hy₀
    (fun n u _ _ u' _ _ e => by simpa [hn] using e.symm) (a := 0) ?_
  rintro _ ⟨u, hu, rfl⟩
  show (1 : SL(2, ℝ)) • u ∈ T
  rw [one_smul]
  exact key hu.2

/-- For a surface of finite area one turn about a puncture is not a dilation in any
coordinates. -/
theorem not_dilation [T2Space Sbar] (L : IsEndLift Δ p ι v E g Φ) (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) {c : SL(2, ℝ)} {s : ℝ} (hs : s ≠ 0)
    (hc : ∀ w : ℍ, g • c • w = c • dil s • w) : False := by
  have hn : ∀ (n : ℤ) (w : ℍ), g ^ n • c • w = c • dil (n * s) • w := fun n w => by
    rw [zpow_smul_of_smul hc, dil_zpow]
  obtain ⟨M, y₀, y₁, hy₀, -, hline⟩ := L.exists_line_box c 0
  set κ := max M 0 / y₀
  have hκ : 0 ≤ κ := div_nonneg (le_max_right _ _) hy₀.le
  set B := (fun w : ℍ => c • w) '' {w : ℍ | |w.re| ≤ κ * w.im}
  have hlineB : ∀ z : ℂ, z.re = 0 → Φ z ∈ B := by
    intro z hz
    obtain ⟨n, u, ⟨hu1, hu2, -⟩, e⟩ := hline z hz
    refine ⟨dil (n * s) • u, ?_, by rw [e, hn]⟩
    show |(dil (n * s) • u).re| ≤ κ * (dil (n * s) • u).im
    rw [dil_smul_re, dil_smul_im, abs_mul, abs_of_pos (Real.exp_pos _),
      mul_left_comm κ]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc |u.re| ≤ max M 0 := hu1.trans (le_max_left _ _)
      _ = κ * y₀ := by rw [div_mul_cancel₀ _ hy₀.ne']
      _ ≤ κ * u.im := mul_le_mul_of_nonneg_left hu2 hκ
  obtain ⟨b, hb⟩ := L.exists_re_lt_notMem (B := B)
    ((isCompact_box (κ * Real.exp (2 * |s|)) (Real.exp_pos (-(2 * |s|)))
      (Real.exp (2 * |s|))).image (continuous_const_smul c)) (by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨n, u, hu, rfl⟩ := cone_subset_translates hs κ w hw
      refine ⟨c • u, ⟨u, hu, rfl⟩, ?_⟩
      show p (c • u) = p (c • dil (n * s) • u)
      rw [← hn, L.uniformization.apply_smul (Δ.zpow_mem L.mem n)])
  set b' := min b 0 - 1
  have hb' : b' < b ∧ b' < 0 := ⟨by linarith [min_le_left b 0], by linarith [min_le_right b 0]⟩
  set T := Φ '' {z | z.re < (0 : ℝ)}
  have hw : Φ (b' : ℂ) ∈ T := ⟨b', by simpa using hb'.2, rfl⟩
  have hnot : Φ (b' : ℂ) ∉ B := hb _ (by simpa using hb'.1)
  set w₀ := c⁻¹ • Φ (b' : ℂ) with hw₀
  have hcw : c • w₀ = Φ (b' : ℂ) := smul_inv_smul _ _
  have hcases : κ * w₀.im < w₀.re ∨ w₀.re < -(κ * w₀.im) := by
    by_contra hh
    push Not at hh
    exact hnot ⟨w₀, abs_le.2 ⟨hh.2, hh.1⟩, hcw⟩
  set Λ := Real.exp (2 * |s|)
  have hΛ : 1 < Λ := Real.one_lt_exp_iff.2 (by positivity)
  have hδ : (0 : ℝ) < 1 / (κ + 1) := by positivity
  have hbound : ∀ u : ℍ, u.im < 1 / (κ + 1) → κ * u.im < 1 := by
    intro u hu
    have := (lt_div_iff₀ (by positivity)).1 hu
    nlinarith [u.im_pos]
  have hmove : ∀ n : ℤ, ∀ u u' : ℍ, 1 < |u.re| → |u.re| < Λ → 1 < |u'.re| → |u'.re| < Λ →
      g ^ n • c • u = c • u' → u' = u := by
    intro n u u' h1 h2 h3 h4 e
    rw [hn, smul_left_cancel_iff] at e
    obtain rfl : n = 0 := by
      by_contra hn0
      have h5 : |u'.re| = Real.exp (2 * (n * s)) * |u.re| := by
        rw [← e, dil_smul_re, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rcases le_total 0 ((n : ℝ) * s) with h6 | h6
      · have : Λ ≤ Real.exp (2 * (n * s)) := Real.exp_le_exp.2 (by
          rw [← abs_of_nonneg h6, abs_mul]
          nlinarith [abs_nonneg s])
        have h7 : Λ < |u'.re| := by rw [h5]; nlinarith
        linarith
      · have : Real.exp (2 * (n * s)) ≤ Λ⁻¹ := by
          rw [← Real.exp_neg]
          exact Real.exp_le_exp.2 (by
            have h8 := abs_of_nonpos h6
            rw [abs_mul] at h8
            nlinarith [abs_nonneg s])
        have h7 : |u'.re| < 1 := by
          rw [h5]
          calc Real.exp (2 * (n * s)) * |u.re| ≤ Λ⁻¹ * |u.re| :=
                mul_le_mul_of_nonneg_right this (abs_nonneg _)
            _ < Λ⁻¹ * Λ := mul_lt_mul_of_pos_left h2 (by positivity)
            _ = 1 := inv_mul_cancel₀ (by positivity)
        linarith
    rw [← e]
    simp [dil_zero]
  rcases hcases with hc1 | hc1
  · have hsub := L.subset_of_isPreconnected (isPreconnected_smul_right c κ 0) (a := 0)
      (fun z hz ⟨u, hu, e⟩ => by
        obtain ⟨u', hu', e'⟩ := hlineB z hz
        obtain rfl := (smul_left_cancel_iff c).1 (e'.trans e.symm)
        have hu2 : 0 < u'.re - κ * u'.im := hu
        have hu3 : |u'.re| ≤ κ * u'.im := hu'
        linarith [le_abs_self u'.re])
      ⟨_, ⟨w₀, by simpa using hc1, hcw⟩, hw⟩
    refine L.not_rectangle_subset hD hDsurj hDfin c (l := 1) (r := Λ) hΛ hδ
      (fun n u hu _ u' hu' _ e => hmove n u u'
        (by rw [abs_of_pos (one_pos.trans hu.1)]; exact hu.1)
        (by rw [abs_of_pos (one_pos.trans hu.1)]; exact hu.2)
        (by rw [abs_of_pos (one_pos.trans hu'.1)]; exact hu'.1)
        (by rw [abs_of_pos (one_pos.trans hu'.1)]; exact hu'.2) e) (a := 0) ?_
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact hsub ⟨u, show 0 < u.re - κ * u.im by linarith [hu1.1, hbound u hu2], rfl⟩
  · have hsub := L.subset_of_isPreconnected (isPreconnected_smul_left c (-κ) 0) (a := 0)
      (fun z hz ⟨u, hu, e⟩ => by
        obtain ⟨u', hu', e'⟩ := hlineB z hz
        obtain rfl := (smul_left_cancel_iff c).1 (e'.trans e.symm)
        have hu2 : u'.re - -κ * u'.im < 0 := hu
        have hu3 : |u'.re| ≤ κ * u'.im := hu'
        linarith [neg_abs_le u'.re])
      ⟨_, ⟨w₀, show w₀.re - -κ * w₀.im < 0 by linarith, hcw⟩, hw⟩
    refine L.not_rectangle_subset hD hDsurj hDfin c (l := -Λ) (r := -1) (by linarith) hδ
      (fun n u hu _ u' hu' _ e => hmove n u u'
        (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2])
        (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.1])
        (by rw [abs_of_neg (by linarith [hu'.2])]; linarith [hu'.2])
        (by rw [abs_of_neg (by linarith [hu'.2])]; linarith [hu'.1]) e) (a := 0) ?_
    rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
    exact hsub ⟨u, show u.re - -κ * u.im < 0 by linarith [hu1.2, hbound u hu2], rfl⟩

/-- If one turn is a translation, the image of a left half-plane contains a horoball, and far
enough to the left the lift is as high as one likes. -/
theorem exists_horoball_of_translation [T2Space Sbar] (L : IsEndLift Δ p ι v E g Φ)
    (hD : MeasurableSet D) (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) {c : SL(2, ℝ)}
    {t : ℝ} (ht : t ≠ 0) (hc : ∀ w : ℍ, g • c • w = c • trans t • w) :
    (∀ a : ℝ, ∃ Y : ℝ, ∀ w : ℍ, Y < w.im → c • w ∈ Φ '' {z | z.re < a}) ∧
      ∀ Y : ℝ, ∃ b : ℝ, ∀ z : ℂ, z.re < b → Y < (c⁻¹ • Φ z).im := by
  have hn : ∀ (n : ℤ) (w : ℍ), g ^ n • c • w = c • trans (n * t) • w := fun n w => by
    rw [zpow_smul_of_smul hc, trans_zpow]
  -- outside a band there is only the upper side
  have key : ∀ a Y : ℝ, ∃ b ≤ a, ∃ Y' ≥ Y, (∀ z : ℂ, z.re < b → Y' < (c⁻¹ • Φ z).im) ∧
      ∀ w : ℍ, Y' < w.im → c • w ∈ Φ '' {z | z.re < a} := by
    intro a Y
    obtain ⟨M, y₀, y₁, hy₀, hy₀₁, hline⟩ := L.exists_line_box c a
    set Y' := max y₁ Y
    have hlineB : ∀ z : ℂ, z.re = a → y₀ ≤ (c⁻¹ • Φ z).im ∧ (c⁻¹ • Φ z).im ≤ y₁ := by
      intro z hz
      obtain ⟨n, u, ⟨-, hu2, hu3⟩, e⟩ := hline z hz
      rw [e, hn, inv_smul_smul, trans_smul_im]
      exact ⟨hu2, hu3⟩
    obtain ⟨b, hb⟩ := L.exists_re_lt_notMem
      (B := (fun w : ℍ => c • w) '' {w : ℍ | y₀ ≤ w.im ∧ w.im ≤ Y'})
      ((isCompact_box |t| hy₀ Y').image (continuous_const_smul c)) (by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨n, u, hu, rfl⟩ := band_subset_translates ht y₀ Y' w hw.1 hw.2
        refine ⟨c • u, ⟨u, hu, rfl⟩, ?_⟩
        show p (c • u) = p (c • trans (n * t) • u)
        rw [← hn, L.uniformization.apply_smul (Δ.zpow_mem L.mem n)])
    have hbelow : ∀ z : ℂ, z.re < a → y₀ ≤ (c⁻¹ • Φ z).im := by
      intro z hz
      by_contra hlt
      have hsub := L.subset_of_isPreconnected (isPreconnected_smul_below c y₀) (a := a)
        (fun z' hz' ⟨u, hu, e⟩ => by
          have h1 := (hlineB z' hz').1
          rw [← e, inv_smul_smul] at h1
          exact absurd hu (not_lt.2 h1))
        ⟨_, ⟨c⁻¹ • Φ z, not_le.1 hlt, smul_inv_smul _ _⟩, z, hz, rfl⟩
      refine L.not_rectangle_subset hD hDsurj hDfin c (l := 0) (r := |t|) (abs_pos.2 ht) hy₀
        (fun n u hu _ u' hu' _ e => ?_) (a := a) ?_
      · rw [hn, smul_left_cancel_iff] at e
        obtain rfl : n = 0 := by
          by_contra hn0
          have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
          have h2 : |(n : ℝ) * t| < |t| := by
            have e' : u'.re = u.re + n * t := by rw [← e, trans_smul_re]
            rw [abs_lt]
            constructor <;> linarith [hu.1, hu.2, hu'.1, hu'.2]
          rw [abs_mul] at h2
          nlinarith [abs_nonneg t]
        rw [← e]
        simp [trans_zero]
      · rintro _ ⟨u, hu, rfl⟩
        exact hsub ⟨u, hu.2, rfl⟩
    have hhigh : ∀ z : ℂ, z.re < min b a → Y' < (c⁻¹ • Φ z).im := by
      intro z hz
      by_contra h
      exact hb z (hz.trans_le (min_le_left _ _))
        ⟨c⁻¹ • Φ z, ⟨hbelow z (hz.trans_le (min_le_right _ _)), not_lt.1 h⟩, smul_inv_smul _ _⟩
    refine ⟨min b a, min_le_right _ _, Y', le_max_right _ _, hhigh, fun w hw => ?_⟩
    refine L.subset_of_isPreconnected
      (isPreconnected_smul_above c (le_max_of_le_left (hy₀.le.trans hy₀₁) : (0 : ℝ) ≤ Y'))
      (a := a) ?_ ?_ ⟨w, hw, rfl⟩
    · rintro z hz ⟨u, hu, e⟩
      have h1 := (hlineB z hz).2
      rw [← e, inv_smul_smul] at h1
      exact absurd hu (not_lt.2 (h1.trans (le_max_left _ _)))
    · set z : ℂ := ((min b a - 1 : ℝ) : ℂ)
      have hz : z.re < min b a := by
        rw [Complex.ofReal_re]
        exact sub_one_lt _
      exact ⟨Φ z, ⟨c⁻¹ • Φ z, hhigh z hz, smul_inv_smul _ _⟩,
        z, hz.trans_le (min_le_right _ _), rfl⟩
  refine ⟨fun a => ?_, fun Y => ?_⟩
  · obtain ⟨b, -, Y', -, -, h⟩ := key a 0
    exact ⟨Y', h⟩
  · obtain ⟨b, -, Y', hY', h, -⟩ := key 0 Y
    exact ⟨b, fun z hz => hY'.trans_lt (h z hz)⟩

/-- **The horoballs of a puncture.** For a surface of finite area one turn about a puncture is a
translation in suitable coordinates, the image of each left half-plane contains a horoball and
far enough to the left the lift is as high as one likes. -/
theorem exists_horoball [T2Space Sbar] (L : IsEndLift Δ p ι v E g Φ) (hD : MeasurableSet D)
    (hDsurj : p '' D = univ) (hDfin : volume D < ⊤) :
    ∃ (c : SL(2, ℝ)) (t : ℝ), t ≠ 0 ∧ (∀ w : ℍ, g • c • w = c • trans t • w) ∧
      (∀ a : ℝ, ∃ Y : ℝ, ∀ w : ℍ, Y < w.im → c • w ∈ Φ '' {z | z.re < a}) ∧
      ∀ Y : ℝ, ∃ b : ℝ, ∀ z : ℂ, z.re < b → Y < (c⁻¹ • Φ z).im := by
  obtain ⟨u₀, hu₀⟩ := L.exists_smul_ne hD hDsurj hDfin
  have hg : ∀ z : ℍ, g • z ≠ z := fun z hz =>
    hu₀ (L.uniformization.smul_eq_of_fix L.mem hz u₀)
  obtain ⟨c, ⟨t, ht, hc⟩ | ⟨s, hs, hc⟩⟩ := exists_translation_or_dilation hg
  · exact ⟨c, t, ht, hc, L.exists_horoball_of_translation hD hDsurj hDfin ht hc⟩
  · exact (L.not_dilation hD hDsurj hDfin hs hc).elim

end IsEndLift

end Teichmuller
