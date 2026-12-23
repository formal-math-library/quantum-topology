/-
The linearised equation on a cover of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLinear
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.NearlySolvable

/-!
# The linearised equation on a cover of a curve

If the linearised equation of a holomorphic curve can nearly be solved on finitely many parts that
cover a part of the curve, then it can nearly be solved there.

## Main result

* `SeibergWitten.VortexSurface.isNearlySolvable_of_cover`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hvl : ∀ l : List (Fin 4), ∃ C, ∀ t y, ‖pathDerivs e v l t y‖ ≤ C)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) (hσ : IsNormalSection he u v Ω σ P B)
  (hd : IsRetraction e σ d foot R) (hc : ∃ C, ∀ t y, ‖σ t y‖ < d → ∀ h : ℍ[ℝ],
    ‖h‖ ≤ C * (‖R t y h‖ + ‖alphaPart (v t y) (direction he u y) (pathDeriv e σ t y h)‖))

include hd in
omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A field on the curve is zero off the support of its extension to the normal discs. -/
theorem mem_of_isTestField_spread {Z : Set (ℝ × Y)} {w : ℝ → Y → ℍ[ℝ]}
    (hw : IsTestField (curveRegion σ d foot Z) (spread σ d foot w)) {t : ℝ} {y : Y}
    (h0 : σ t y = 0) (hy : w t y ≠ 0) : (t, y) ∈ Z := by
  refine mem_of_tsupport_spread hd hw.2.2 h0 (subset_tsupport _ ?_)
  show spread σ d foot w t y ≠ 0
  rwa [spread_of_eq_zero hd h0]

include hn hn1 hv hv1 hσ hd hc in
omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The extension to the normal discs of a field on a part of the curve. -/
theorem isTestField_spread_of_mem {Z : Set (ℝ × Y)} (hZ : IsClosed Z) (hZΩ : Z ⊆ Ω)
    {η : ℝ → Y → ℍ[ℝ]} (hη : IsTestField univ η)
    (hηZ : ∀ t y, σ t y = 0 → η t y ≠ 0 → (t, y) ∈ Z) :
    IsTestField (curveRegion σ d foot Z) (spread σ d foot η) := by
  obtain ⟨C, hC0, hC⟩ := exists_norm_le_discMap hc
  have h0 : IsClosed {p : ℝ × Y | σ p.1 p.2 = 0} :=
    isClosed_eq hσ.contMDiff.continuous continuous_const
  refine isTestField_spread hσ.contMDiff hσ.imQ_mul hn hn1 hv hv1 hd hC0 hC hη.1
    (K := {p : ℝ × Y | σ p.1 p.2 = 0} ∩ Z ∩ tsupport fun p : ℝ × Y => η p.1 p.2)
    (hη.2.1.isCompact.inter_left (h0.inter hZ))
    (fun p hp => hσ.mem_regularSet hn1 hv1 (hZΩ hp.1.2) hp.1.1)
    (fun t y ht hy => ⟨⟨ht, hηZ t y ht hy⟩, subset_tsupport _ hy⟩) fun p hp hf _ => hf.1.2

include hn hn1 hv hvl hv1 hσ hd hc

/-- Parts of a field on the curve. -/
theorem isTestField_cutoff {Z Z₀ : Set (ℝ × Y)} (hZ : IsClosed Z ∧ Z ⊆ interior Ω)
    (hZ₀ : IsClosed Z₀) {χ : ℝ × Y → ℝ} (hχ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ1 : ∀ p, χ p ∈ Icc (0 : ℝ) 1) (hχZ : ∀ p ∈ Z, σ p.1 p.2 = 0 → χ p ≠ 0 → p ∈ Z₀)
    {w : ℝ → Y → ℍ[ℝ]} (hw : IsTestField univ w)
    (hws : IsTestField (curveRegion σ d foot Z) (spread σ d foot w)) :
    IsTestField univ (fun t y => χ (t, y) • w t y) ∧
      IsTestField (curveRegion σ d foot Z₀) (spread σ d foot fun t y => χ (t, y) • w t y) ∧
      curveIntegral e σ foot (fun t y => ‖χ (t, y) • w t y‖ ^ 2) ≤
        curveIntegral e σ foot fun t y => ‖w t y‖ ^ 2 := by
  have hσ1 := hσ.contMDiff
  have hwt : IsTestField univ fun t y => χ (t, y) • w t y :=
    ⟨hχ.smul hw.1, hw.2.1.mono fun p hp => right_ne_zero_of_smul hp, subset_univ _⟩
  have hwZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : w t y ≠ 0) : (t, y) ∈ Z :=
    mem_of_isTestField_spread hd hws h0 hy
  have hww (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : χ (t, y) • w t y ≠ 0) : (t, y) ∈ Z₀ :=
    hχZ _ (hwZ t y h0 (right_ne_zero_of_smul hy)) h0 (left_ne_zero_of_smul hy)
  refine ⟨hwt, ⟨contMDiff_spread hσ1 hd hwt.1, hws.2.1.mono fun p hp => ?_,
    tsupport_spread_subset hd hσ1.continuous hZ₀ hww⟩, ?_⟩
  · exact smul_ne_zero (left_ne_zero_of_smul hp) (right_ne_zero_of_smul (right_ne_zero_of_smul hp))
  · have h1 := sqrt_curveIntegral_le_sum hn hn1 hv hvl hv1 hσ hd hc hZ.1
      (hZ.2.trans interior_subset) (f := fun _ : Unit => w) (fun _ => hw.isCompactPath)
      hwt.isCompactPath (fun _ => hwZ) fun t y _ => by
        rw [Fintype.sum_unique, norm_smul, Real.norm_of_nonneg (hχ1 _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 _).2
    rw [Fintype.sum_unique] at h1
    exact (Real.sqrt_le_sqrt_iff (hw.isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hv hvl hv1 hσ
      hd hc hZ.1 (hZ.2.trans interior_subset) hwZ)).1 h1

/-- **Equations on a cover** of the curve. -/
theorem isNearlySolvable_of_cover {ι : Type*} [Fintype ι] {Z : Set (ℝ × Y)}
    {Z₀ Z' : ι → Set (ℝ × Y)} {χ : ι → ℝ × Y → ℝ}
    (hZ : ∀ j, IsClosed (Z₀ j) ∧ IsClosed (Z' j) ∧ Z' j ⊆ interior Ω)
    (hχ : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (χ j) ∧ ∀ p, χ j p ∈ Icc (0 : ℝ) 1)
    (hχZ : ∀ p ∈ Z, σ p.1 p.2 = 0 → ∑ j, χ j p = 1 ∧ ∀ j, χ j p ≠ 0 → p ∈ Z₀ j)
    (hZΩ : IsClosed Z ∧ Z ⊆ interior Ω) {K δ : ι → ℝ} {S : ι → Set (ℝ → Y → ℍ[ℝ])}
    (hK : ∀ j, 0 ≤ K j ∧ 0 ≤ δ j)
    (hS : ∀ j, ∀ s ∈ S j, IsTestField univ s ∧ ∀ t y, σ t y = 0 → s t y ≠ 0 → (t, y) ∈ Z' j)
    (h : ∀ j, IsNearlySolvable he u v σ P B d foot (curveRegion σ d foot (Z₀ j))
      (curveRegion σ d foot (Z' j)) (K j) (δ j) (S j)) :
    IsNearlySolvable he u v σ P B d foot (curveRegion σ d foot Z)
      (curveRegion σ d foot (⋃ j, Z' j)) (∑ j, K j) (∑ j, δ j)
        {s | ∃ f : ι → ℝ → Y → ℍ[ℝ], (∀ j, f j ∈ S j) ∧ ∀ t y, s t y = ∑ j, f j t y} := by
  intro w hw hws hwc hw1
  -- the parts of `w`
  have hwZ (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : w t y ≠ 0) : (t, y) ∈ Z :=
    mem_of_isTestField_spread hd hws h0 hy
  have hwj (j : ι) := isTestField_cutoff hn hn1 hv hvl hv1 hσ hd hc hZΩ (hZ j).1 (hχ j).1 (hχ j).2
    (fun p hp h0 => (hχZ p hp h0).2 j) hw hws
  have hη (j : ι) := h j (fun t y => χ j (t, y) • w t y) (hwj j).1 (hwj j).2.1
    (fun t y h0 a b ha hb => by rw [real_inner_smul_left, hwc t y h0 a b ha hb, mul_zero])
    ((hwj j).2.2.trans hw1)
  choose s hs η w' h1 h2 h3 h4 h5 h6 h7 using hη
  -- the supports of the solutions
  have hηZ (j : ι) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : (t, y) ∉ Z' j) :
      ∀ᶠ p : ℝ × Y in 𝓝 (t, y), spread σ d foot (η j) p.1 p.2 = 0 :=
    notMem_tsupport_iff_eventuallyEq.1 fun h => hy (mem_of_tsupport_spread hd (h2 j).2.2 h0 h)
  have hη0 (j : ι) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : η j t y ≠ 0) : (t, y) ∈ Z' j := by
    by_contra h
    exact hy ((spread_of_eq_zero hd h0).symm.trans (hηZ j t y h0 h).self_of_nhds)
  have hw0 (j : ι) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : w' j t y ≠ 0) : (t, y) ∈ Z' j := by
    by_contra h
    refine hy ?_
    rw [h5 j t y h0, curveOperator_congr (η' := fun _ _ => 0), curveOperator_zero]
    filter_upwards [hηZ j t y h0 h] with p hp
    rw [normalField, hp]
    simp [alphaPart]
  have hZ' : IsClosed (⋃ j, Z' j) := isClosed_iUnion_of_finite fun j => (hZ j).2.1
  have hZ'Ω : ⋃ j, Z' j ⊆ Ω := iUnion_subset fun j => (hZ j).2.2.trans interior_subset
  refine ⟨fun t y => ∑ j, s j t y, ⟨s, hs, fun _ _ => rfl⟩, fun t y => ∑ j, η j t y,
    fun t y => ∑ j, w' j t y, .sum h1, ?_, fun t y => ?_, .sum h4, fun t y h0 => ?_, ?_, ?_⟩
  · have h8 : spread σ d foot (fun t y => ∑ j, η j t y) =
        fun t y => ∑ j, spread σ d foot (η j) t y := by
      funext t y
      simp only [spread, Finset.smul_sum]
    rw [h8]
    exact .sum fun j => ⟨(h2 j).1, (h2 j).2.1,
      (h2 j).2.2.trans fun p hp hpd => mem_iUnion.2 ⟨j, hp hpd⟩⟩
  · simp only [Finset.mul_sum, Finset.sum_mul, h3]
  · refine (Finset.sum_congr rfl fun j _ => h5 j t y h0).trans ?_
    rw [← curveOperator_sum fun j => (isTestField_normalField hn hv (h2 j)).1]
    exact congrArg (fun N => curveOperator he u P B σ N t y)
      (funext₂ fun _ _ => normalField_sum.symm)
  · refine (Real.sqrt_le_left (Finset.sum_nonneg fun j _ => (hK j).1)).1 ?_
    exact (sqrt_curveIntegral_le_sum hn hn1 hv hvl hv1 hσ hd hc hZ' hZ'Ω
      (fun j => (h1 j).isCompactPath) (IsTestField.sum h1).isCompactPath
        (fun j t y h0 hy => mem_iUnion.2 ⟨j, hη0 j t y h0 hy⟩) fun t y _ => norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ => (Real.sqrt_le_left (hK j).1).2 (h6 j))
  · refine (Real.sqrt_le_left (Finset.sum_nonneg fun j _ => (hK j).2)).1 ?_
    refine (sqrt_curveIntegral_le_sum hn hn1 hv hvl hv1 hσ hd hc (hZΩ.1.union hZ')
      (union_subset (hZΩ.2.trans interior_subset) hZ'Ω)
      (f := fun j t y => w' j t y - χ j (t, y) • w t y - s j t y)
      (fun j => ((h4 j).isCompactPath.sub (hwj j).1.isCompactPath).sub
        (hS j _ (hs j)).1.isCompactPath)
      (((IsTestField.sum h4).isCompactPath.sub hw.isCompactPath).sub
        (IsTestField.sum fun j => (hS j _ (hs j)).1).isCompactPath) (fun j t y h0 hy => ?_)
          fun t y h0 => ?_).trans
          (Finset.sum_le_sum fun j _ => (Real.sqrt_le_left (hK j).2).2 (h7 j))
    · by_contra h8
      rw [mem_union, mem_iUnion, not_or, not_exists] at h8
      have h9 : w t y = 0 := by_contra fun h => h8.1 (hwZ t y h0 h)
      have h10 : w' j t y = 0 := by_contra fun h => h8.2 j (hw0 j t y h0 h)
      have h11 : s j t y = 0 := by_contra fun h => h8.2 j ((hS j _ (hs j)).2 t y h0 h)
      exact hy (by rw [h9, h10, h11, smul_zero, sub_zero, sub_zero])
    · have h8 : w t y = ∑ j, χ j (t, y) • w t y := by
        by_cases hy : w t y = 0
        · simp [hy]
        · rw [← Finset.sum_smul, (hχZ _ (hwZ t y h0 hy) h0).1, one_smul]
      conv_lhs => rw [h8, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact norm_sum_le _ _

end SeibergWitten.VortexSurface
