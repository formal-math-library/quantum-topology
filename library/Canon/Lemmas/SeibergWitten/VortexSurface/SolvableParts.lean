/-
The linearised equation on a union of open parts of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartSolution
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableCover
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvableErrors
import Canon.Lemmas.SeibergWitten.VortexSurface.SolvablePart

/-!
# The linearised equation on a union of parts

If the linearised equation of a holomorphic curve can be solved on finitely many open parts, then
also on their union.

## Main results

* `SeibergWitten.VortexSurface.exists_cutoffs_of_cover`: functions that cut off the parts.
* `SeibergWitten.VortexSurface.IsNearlySolvable.isSolvable_of_eq_zero`: nothing is left over.
* `SeibergWitten.VortexSurface.IsSolvablePart.iUnion`: the union of parts.
-/

open Filter Manifold SeibergWitten.LargeField Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω Z' : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The mean square of a field with support in a closed part of the curve. -/
theorem IsCurveSetting.curveIntegral_norm_sq_nonneg (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {Z : Set (ℝ × Y)} (hZ : IsClosed Z) (hΩ : Z ⊆ interior Ω) {x : ℝ → Y → ℍ[ℝ]}
    (hx : IsTestField univ x) (hxs : IsTestField (curveRegion σ d foot Z) (spread σ d foot x)) :
    0 ≤ curveIntegral e σ foot fun t y => ‖x t y‖ ^ 2 :=
  hx.isCompactPath.curveIntegral_norm_sq_nonneg
    (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hZ (hΩ.trans interior_subset)
    fun _ _ => mem_of_isTestField_spread hS.isRetraction hxs

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **Cut-offs for open parts** of a curve that cover a closed part. -/
theorem exists_cutoffs_of_cover {ι : Type*} [Fintype ι] {E : ι → Set (ℝ × Y)} {Z : Set (ℝ × Y)}
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) (hZ : IsClosed Z)
    (hE : ∀ i, ∀ p ∈ E i, ∀ᶠ x : ℝ × Y in 𝓝 p, σ x.1 x.2 = 0 → x ∈ E i)
    (hZE : ∀ p ∈ Z, σ p.1 p.2 = 0 → p ∈ ⋃ i, E i) : ∃ χ : ι → ℝ × Y → ℝ,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (χ i) ∧ ∀ p, χ i p ∈ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ Z, σ p.1 p.2 = 0 → ∑ i, χ i p = 1) ∧
      ∀ i, ∀ p ∈ tsupport (χ i), σ p.1 p.2 = 0 → p ∈ E i := by
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ).prod (𝓡 3))
    (hZ.inter (isClosed_eq hσ continuous_const))
    (fun i => {p | ∀ᶠ x : ℝ × Y in 𝓝 p, σ x.1 x.2 = 0 → x ∈ E i})
    (fun i => isOpen_setOfPred_eventually_nhds) fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hZE p hp.1 hp.2)
      exact mem_iUnion.2 ⟨i, hE i p hi⟩
  exact ⟨fun i => χ i, fun i => ⟨(χ i).contMDiff, fun p => ⟨χ.nonneg i p, χ.le_one i p⟩⟩,
    fun p hp h0 => (finsum_eq_sum_of_fintype _).symm.trans (χ.sum_eq_one ⟨hp, h0⟩),
    fun i p hp h0 => (hχ i hp).self_of_nhds h0⟩

/-- The bound and the error may grow. -/
theorem IsSolvable.of_le (hS : IsCurveSetting he u v Ω σ P B d foot R) {Z : Set (ℝ × Y)}
    (hZ : IsClosed Z ∧ Z ⊆ interior Ω) {Ω' : Set (ℝ × Y)} {K K' δ δ' : ℝ}
    (h : IsSolvable he u v σ P B d foot (curveRegion σ d foot Z) Ω' K δ) (hK : |K| ≤ K')
    (hδ : |δ| ≤ δ') : IsSolvable he u v σ P B d foot (curveRegion σ d foot Z) Ω' K' δ' :=
  fun w hw hws hwc => by
    obtain ⟨η, w', h1, h2, h3, h4, h5, h6, h7⟩ := h w hw hws hwc
    have h8 := hS.curveIntegral_norm_sq_nonneg hZ.1 hZ.2 hw hws
    exact ⟨η, w', h1, h2, h3, h4, h5,
      h6.trans (mul_le_mul_of_nonneg_right (sq_le_sq.2 (hK.trans (le_abs_self K'))) h8),
      h7.trans (mul_le_mul_of_nonneg_right (sq_le_sq.2 (hδ.trans (le_abs_self δ'))) h8)⟩

/-- The bound and the error may grow. -/
theorem IsSolvablePart.mono (hS : IsCurveSetting he u v Ω σ P B d foot R) (hΩ : Z' ⊆ interior Ω)
    {E : Set (ℝ × Y)} {K K' δ δ' : ℝ} (h : IsSolvablePart he u v σ P B d foot E Z' K δ)
    (hK : 0 ≤ K) (hK' : K ≤ K') (hδ : 0 ≤ δ) (hδ' : δ ≤ δ') :
    IsSolvablePart he u v σ P B d foot E Z' K' δ' :=
  ⟨h.eventually_mem, fun Z hZ hZ' hZE => (h.isSolvable Z hZ hZ' hZE).of_le hS ⟨hZ, hZ'.trans hΩ⟩
    (by rwa [abs_of_nonneg hK]) (by rwa [abs_of_nonneg hδ])⟩

/-- **Solutions** from solutions up to fields that vanish along the curve. -/
theorem IsNearlySolvable.isSolvable_of_eq_zero (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {Z : Set (ℝ × Y)} (hZ : IsClosed Z ∧ Z ⊆ interior Ω) (hZ' : IsClosed Z' ∧ Z' ⊆ interior Ω)
    {K δ : ℝ} (hK : 0 ≤ K ∧ 0 ≤ δ) {S : Set (ℝ → Y → ℍ[ℝ])}
    (h : IsNearlySolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z') K δ
      S) (h0 : ∀ s ∈ S, IsTestField univ s ∧ ∀ t y, σ t y = 0 → s t y = 0) :
    IsSolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z') K δ := by
  have h1 : IsTestField univ fun (_ : ℝ) (_ : Y) => (0 : ℍ[ℝ]) :=
    ⟨contMDiff_const, .zero, subset_univ _⟩
  have h2 := h.isSolvable (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hZ hZ' (K' := 0) (δ' := 0) ⟨hK.1, le_rfl, hK.2, le_rfl⟩ fun s hs => by
      refine ⟨(h0 s hs).1, fun t y h2 hy => absurd ((h0 s hs).2 t y h2) hy, fun _ _ => 0,
        fun _ _ => 0, h1, ?_, by simp, h1, fun t y _ => ?_, ?_, ?_⟩
      · have h2 : spread σ d foot (fun _ _ => (0 : ℍ[ℝ])) = fun _ _ => 0 := by
          funext t y
          simp [spread]
        rw [h2]
        exact ⟨contMDiff_const, .zero, by simp [tsupport]⟩
      · have h2 : normalField he u v σ d foot (fun _ _ => 0) = fun _ _ => 0 := by
          funext t y
          simp [normalField, spread, alphaPart]
        rw [h2, curveOperator_zero]
      · exact (hS.isRetraction.curveIntegral_eq_zero fun t y _ => by simp).trans_le (sq_nonneg 0)
      · exact (hS.isRetraction.curveIntegral_eq_zero fun t y h2 => by
          simp [(h0 s hs).2 t y h2]).trans_le (sq_nonneg 0)
  rwa [add_zero, add_zero] at h2

/-- The linearised equation can be solved on a **union of parts** of a curve. The bounds and the
errors add up. -/
theorem IsSolvablePart.iUnion {ι : Type*} [Fintype ι] (hS : IsCurveSetting he u v Ω σ P B d foot R)
    (hZ' : IsClosed Z') (hΩ : Z' ⊆ interior Ω) {E : ι → Set (ℝ × Y)} {K δ : ι → ℝ}
    (hK : ∀ i, 0 ≤ K i ∧ 0 ≤ δ i)
    (h : ∀ i, IsSolvablePart he u v σ P B d foot (E i) Z' (K i) (δ i)) :
    IsSolvablePart he u v σ P B d foot (⋃ i, E i) Z' (∑ i, K i) (∑ i, δ i) := by
  refine ⟨fun p hp => ?_, fun Z hZ hZZ' hZE => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact ((h i).eventually_mem p hi).mono fun x hx h0 => mem_iUnion.2 ⟨i, hx h0⟩
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hσ := hS.isNormalSection
  obtain ⟨χ, hχ, hχ1, hχE⟩ := exists_cutoffs_of_cover hσ.contMDiff.continuous hZ
    (fun i => (h i).eventually_mem) hZE
  have h0 : IsTestField univ fun (_ : ℝ) (_ : Y) => (0 : ℍ[ℝ]) :=
    ⟨contMDiff_const, .zero, subset_univ _⟩
  have h1 := isNearlySolvable_of_cover hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
    hS.dotProduct_self hσ hS.isRetraction hS.exists_norm_le (Z := Z)
    (Z₀ := fun i => Z ∩ tsupport (χ i)) (Z' := fun _ => Z')
    (fun i => ⟨hZ.inter (isClosed_tsupport _), hZ', hΩ⟩) hχ
    (fun p hp h0 => ⟨hχ1 p hp h0, fun i hi => ⟨hp, subset_tsupport _ hi⟩⟩) ⟨hZ, hZZ'.trans hΩ⟩ hK
    (S := fun _ => {fun _ _ => 0}) (by
      rintro i _ rfl
      exact ⟨h0, fun t y _ hy => absurd rfl hy⟩) fun i w hw hws hwc hw1 => by
      obtain ⟨η, w', h2, h3, h4, h5, h6, h7, h8⟩ := (h i).isSolvable (Z ∩ tsupport (χ i))
        (hZ.inter (isClosed_tsupport _)) (inter_subset_left.trans hZZ')
        (fun p hp => hχE i p hp.2) w hw hws hwc
      refine ⟨_, rfl, η, w', h2, h3, h4, h5, h6,
        h7.trans (mul_le_of_le_one_right (sq_nonneg _) hw1), ?_⟩
      simp only [sub_zero]
      exact h8.trans (mul_le_of_le_one_right (sq_nonneg _) hw1)
  have h2 : IsNearlySolvable he u v σ P B d foot (curveRegion σ d foot Z) (curveRegion σ d foot Z')
      (∑ i, K i) (∑ i, δ i) {fun _ _ => 0} := fun w hw hws hwc hw1 => by
    obtain ⟨s, ⟨f, hf, hs⟩, η, w', h2, h3, h4, h5, h6, h7, h8⟩ := h1 w hw hws hwc hw1
    refine ⟨_, rfl, η, w', h2, ⟨h3.1, h3.2.1, h3.2.2.trans fun p hp hpd =>
      iUnion_subset (fun _ => subset_rfl) (hp hpd)⟩, h4, h5, h6, h7, ?_⟩
    have h9 (t : ℝ) (y : Y) : s t y = 0 := by
      rw [hs]
      exact Finset.sum_eq_zero fun i _ => by rw [hf i]
    simpa only [h9] using h8
  exact h2.isSolvable_of_eq_zero hS ⟨hZ, hZZ'.trans hΩ⟩ ⟨hZ', hΩ⟩
    ⟨Finset.sum_nonneg fun i _ => (hK i).1, Finset.sum_nonneg fun i _ => (hK i).2⟩ (by
      rintro _ rfl
      exact ⟨h0, fun _ _ _ => rfl⟩)

end SeibergWitten.VortexSurface
