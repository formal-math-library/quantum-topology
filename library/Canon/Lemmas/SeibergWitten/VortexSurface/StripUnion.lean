/-
Functions on several parts of a strip as fields along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveLinear
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveNorm
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.StripCongr

/-!
# Unions of parts of a strip

Functions on a strip are normal fields along the curve over it if this is so for the functions on
the parts of a finite open cover.

## Main results

* `SeibergWitten.DiscSurface.IsPlaneTest.exists_sum_eq`: functions cut into parts.
* `SeibergWitten.VortexSurface.IsCurveSetting.curveIntegral_le_iUnion`: norms of fields.
* `SeibergWitten.VortexSurface.IsCurveSetting.isStripLift_iUnion`
-/

open MeasureTheory FurtherProofs.MonopoleKnot SeibergWitten.DiscSurface SeibergWitten.LargeField
open Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {ι : Type*} [Fintype ι]

/-- A function is a sum of functions with support in the parts of a cover. They are products with
cut-off functions. -/
theorem _root_.SeibergWitten.DiscSurface.IsPlaneTest.exists_sum_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : ι → Set ℂ} (hW : ∀ i, IsOpen (W i))
    {a : ℂ → E} (ha : IsPlaneTest (⋃ i, W i) a) :
    ∃ b : ι → ℂ → E, (∀ i, IsPlaneTest (W i) (b i)) ∧
      (∀ i z, ∃ r ∈ Icc (0 : ℝ) 1, b i z = r • a z) ∧ (∀ z, ∑ i, b i z = a z) ∧
        ∀ z, ∑ i, ‖b i z‖ ^ 2 ≤ ‖a z‖ ^ 2 := by
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) (isClosed_tsupport a) W hW
    ha.tsupport_subset
  have h1 (z : ℂ) : ∑ i, f i z ≤ 1 := by
    simpa [finsum_eq_sum_of_fintype] using f.sum_le_one z
  refine ⟨fun i z => f i z • a z, fun i => ⟨(f i).contMDiff.contDiff.smul ha.contDiff,
    ha.hasCompactSupport.smul_left, (tsupport_smul_subset_left _ _).trans (hf i)⟩,
      fun i z => ⟨_, ⟨f.nonneg i z, f.le_one i z⟩, rfl⟩, fun z => ?_, fun z => ?_⟩
  · rw [← Finset.sum_smul]
    by_cases hz : z ∈ tsupport a
    · rw [← finsum_eq_sum_of_fintype, f.sum_eq_one hz, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hz, smul_zero]
  · calc ∑ i, ‖f i z • a z‖ ^ 2 = ∑ i, f i z ^ 2 * ‖a z‖ ^ 2 := by
          simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ i, f i z * ‖a z‖ ^ 2 := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
          (pow_le_of_le_one (f.nonneg i z) (f.le_one i z) two_ne_zero) (sq_nonneg _)
      _ ≤ ‖a z‖ ^ 2 := by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left (sq_nonneg _) (h1 z)

/-- The same for functions with several components, and a cover for each component. -/
private theorem exists_sum_eq_of_components {g : ℕ} {W : ι → Fin g → Set ℂ}
    (hW : ∀ n i, IsOpen (W n i)) {a : ℂ → EuclideanSpace ℂ (Fin g)}
    (ha : ∀ i, IsPlaneTest (⋃ n, W n i) fun z => a z i) :
    ∃ b : ι → ℂ → EuclideanSpace ℂ (Fin g), (∀ n i, IsPlaneTest (W n i) fun z => b n z i) ∧
      (∀ n, tsupport (b n) ⊆ tsupport a) ∧ (∀ z, ∑ n, b n z = a z) ∧
        ∀ z, ∑ n, ‖b n z‖ ^ 2 ≤ ‖a z‖ ^ 2 := by
  choose b h1 h2 h3 h4 using fun i => (ha i).exists_sum_eq fun n => hW n i
  refine ⟨fun n z => .toLp 2 fun i => b i n z, fun n i => h1 i n, fun n => closure_mono
    fun z hz h => hz (PiLp.ext fun i => ?_), fun z => PiLp.ext fun i => ?_, fun z => ?_⟩
  · obtain ⟨r, -, h5⟩ := h2 i n z
    exact h5.trans (by rw [h, PiLp.zero_apply, smul_zero])
  · simpa using h3 i z
  · simp only [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => h4 i z

/-- The values of an operator on a sum. -/
private theorem planeOperator_sum {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {A A' C : ℂ → E →L[ℝ] F} {b : ι → ℂ → E}
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) {z : ℂ} : planeOperator A A' C (fun z => ∑ i, b i z) z =
      ∑ i, planeOperator A A' C (b i) z := by
  simp only [planeOperator, fderiv_fun_sum fun i _ => (hb i).differentiable (by simp) z,
    sum_apply, map_sum, Finset.sum_add_distrib]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

omit [T2Space Y] [CompactSpace Y] in
/-- The field of a function on a strip. -/
theorem IsStripLift.exists_isTestField {K : ℝ} {W : Fin g → Set ℂ} {π : ℝ × Y → ℂ}
    {L L' Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : IsStripLift he u v Ω σ P B d foot K W π L L' A A' C) (hΛ : Λ = L ∨ Λ = L')
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (W i) fun z => a z i) :
    ∃ φ : ℝ → Y → ℍ[ℝ], IsTestField univ φ ∧
      (∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) ∧
      ∀ Ω' : Set (ℝ × Y), (∀ p : ℝ × Y, ‖σ p.1 p.2‖ < d → π (foot p) ∈ tsupport a → p ∈ Ω') →
        IsTestField Ω' (spread σ d foot φ) := by
  obtain rfl | rfl := hΛ
  · obtain ⟨η, w, h1, -, -, h2, h3⟩ := h.exists_field a ha
    exact ⟨η, h1, fun t y h0 => (h2 t y h0).1, h3⟩
  · obtain ⟨w, h1, -, h2, h3⟩ := h.exists_conormal a ha
    exact ⟨w, h1, h2, h3⟩

/-- **The field of a function on a union** of parts of a strip is bounded by the function, if this
is so on each part. -/
theorem IsCurveSetting.curveIntegral_le_iUnion (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {K : ℝ} (hK : 0 ≤ K) {K' : ι → ℝ} {W : ι → Fin g → Set ℂ} (hW : ∀ n i, IsOpen (W n i))
    {π : ℝ × Y → ℂ} {L L' Λ : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : ∀ n, IsStripLift he u v Ω σ P B d foot (K' n) (W n) π L L' A A' C) (hΛ : Λ = L ∨ Λ = L')
    (hKΛ : ∀ n (f : ℝ → Y → ℍ[ℝ]) (b : ℂ → EuclideanSpace ℂ (Fin g)), IsTestField univ f →
      (∀ i, IsPlaneTest (W n i) fun z => b z i) →
      (∀ t y, σ t y = 0 → f t y = Λ (t, y) (b (π (t, y)))) →
        curveIntegral e σ foot (fun t y => ‖f t y‖ ^ 2) ≤ K * ∫ z, ‖b z‖ ^ 2)
    {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : ∀ i, IsPlaneTest (⋃ n, W n i) fun z => a z i)
    {φ : ℝ → Y → ℍ[ℝ]} (hφ : ∀ t y, σ t y = 0 → φ t y = Λ (t, y) (a (π (t, y)))) :
    curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) ≤ Fintype.card ι * K * ∫ z, ‖a z‖ ^ 2 := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hi {W : Set ℂ} {a : ℂ → EuclideanSpace ℂ (Fin g)} (ha : IsPlaneTest W a) :
      Integrable fun z => ‖a z‖ ^ 2 :=
    (ha.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (ha.hasCompactSupport.mono fun z hz hz' => hz (by simp [hz']))
  obtain ⟨b, hb, -, hab, hb2⟩ := exists_sum_eq_of_components hW ha
  have hb' (n : ι) := isPlaneTest_of_components (hb n)
  choose f hf hfb hfs using fun n => (h n).exists_isTestField hΛ (hb n)
  obtain ⟨Z, hZ⟩ : ∃ Z : Set (ℝ × Y), Z = {p : ℝ × Y | σ p.1 p.2 = 0} ∩
    ⋃ i, tsupport fun p : ℝ × Y => spread σ d foot (f i) p.1 p.2 := ⟨_, rfl⟩
  have h1 : IsClosed Z := hZ ▸ (isClosed_eq hS.isNormalSection.contMDiff.continuous
    continuous_const).inter (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)
  have h2 : Z ⊆ Ω := hZ ▸ fun p hp => by
    obtain ⟨i, h2⟩ := mem_iUnion.1 hp.2
    have h3 := (hfs i {p | ‖σ p.1 p.2‖ < d → π (foot p) ∈ tsupport (b i)}
      fun p _ hp' _ => hp').2.2 h2 (by
        rw [show σ p.1 p.2 = 0 from hp.1, norm_zero]
        exact hS.isRetraction.pos)
    rw [hS.isRetraction.eq_self p hp.1] at h3
    obtain ⟨j, hj⟩ := mem_iUnion.1 ((hb' i).tsupport_subset h3)
    exact interior_subset ((h i).mem_interior j p.1 p.2 hp.1 hj)
  have h3 (i : ι) (t : ℝ) (y : Y) (h0 : σ t y = 0) (h' : f i t y ≠ 0) : (t, y) ∈ Z :=
    hZ ▸ ⟨h0, mem_iUnion.2 ⟨i, subset_tsupport _ fun h => h'
      ((spread_of_eq_zero hS.isRetraction h0).symm.trans h)⟩⟩
  have h4 := sqrt_curveIntegral_le_sum hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le
    hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le h1 h2
    (fun i => (hf i).isCompactPath) (IsTestField.sum hf).isCompactPath h3
    fun t y _ => norm_sum_le _ _
  have h5 : curveIntegral e σ foot (fun t y => ‖φ t y‖ ^ 2) =
      curveIntegral e σ foot fun t y => ‖∑ i, f i t y‖ ^ 2 := by
    obtain ⟨h6, h7⟩ := (IsTestField.sum hf).isCompactPath
    refine (curveIntegral_eq_sum hn hn1 hS.contMDiff hS.dotProduct_self hS.isNormalSection
      hS.isRetraction hS.exists_norm_le hS.exists_norm_pathDerivs_le (ι := Unit)
      (f := fun _ t y => ‖∑ i, f i t y‖ ^ 2)
      (fun _ => h6.norm.pow 2) (fun _ => h7.mono fun p hp hp' => hp (by simp [hp']))
      (fun _ t y => sq_nonneg _) (fun _ => (closure_minimal (fun p hp => ?_) h1).trans h2)
      fun t y h0 => ?_).trans (Fintype.sum_unique _)
    · obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := .univ)
        (f := fun i => f i p.1 p.2) fun h8 => hp.2 (by simp only [h8, norm_zero]; simp)
      exact h3 i p.1 p.2 hp.1 hi
    · rw [Fintype.sum_unique, hφ t y h0, ← hab, map_sum,
        Finset.sum_congr rfl fun i _ => hfb i t y h0]
  rw [h5]
  refine (Real.sqrt_le_iff.1 h4).2.trans ((sq_sum_le_card_mul_sum_sq).trans ?_)
  rw [mul_assoc, Finset.card_univ]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∑ i, √(curveIntegral e σ foot fun t y => ‖f i t y‖ ^ 2) ^ 2
      ≤ ∑ i, K * ∫ z, ‖b i z‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [Real.sq_sqrt ((hf i).isCompactPath.curveIntegral_norm_sq_nonneg hn hn1 hS.contMDiff
          hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
            hS.exists_norm_le h1 h2 (h3 i))]
        exact hKΛ i _ _ (hf i) (hb i) (hfb i)
    _ ≤ K * ∫ z, ‖a z‖ ^ 2 := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun i _ => hi (hb' i)]
        exact mul_le_mul_of_nonneg_left (integral_mono
          (integrable_finsetSum _ fun i _ => hi (hb' i)) (hi (isPlaneTest_of_components ha)) hb2) hK

/-- **Unions of parts of a strip**: functions on the union of finitely many open sets are normal
fields along the curve if this is so for the functions on each one. -/
theorem IsCurveSetting.isStripLift_iUnion (hS : IsCurveSetting he u v Ω σ P B d foot R) {K : ℝ}
    (hK : 0 ≤ K) {W : ι → Fin g → Set ℂ} (hW : ∀ n i, IsOpen (W n i)) {π : ℝ × Y → ℂ}
    {L L' : ℝ × Y → EuclideanSpace ℂ (Fin g) →L[ℝ] ℍ[ℝ]}
    {A A' C : ℂ → EuclideanSpace ℂ (Fin g) →L[ℝ] EuclideanSpace ℂ (Fin g)}
    (h : ∀ n, IsStripLift he u v Ω σ P B d foot K (W n) π L L' A A' C) :
    IsStripLift he u v Ω σ P B d foot (Fintype.card ι * K) (fun i => ⋃ n, W n i) π L L' A A' C := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hsp (f : ι → ℝ → Y → ℍ[ℝ]) : spread σ d foot (fun t y => ∑ i, f i t y) =
      fun t y => ∑ i, spread σ d foot (f i) t y := by
    funext t y
    simp only [spread, Finset.smul_sum]
  refine ⟨fun i t y h1 h2 => ?_, fun a ha => ?_, fun a ha => ?_, fun φ hφ a ha h1 => ?_⟩
  · obtain ⟨n, h2⟩ := mem_iUnion.1 h2
    exact (h n).mem_interior i t y h1 h2
  · obtain ⟨b, hb, hbt, hab, -⟩ := exists_sum_eq_of_components hW ha
    choose η w h1 h2 h3 h4 h5 using fun n => (h n).exists_field _ (hb n)
    refine ⟨fun t y => ∑ i, η i t y, fun t y => ∑ i, w i t y, .sum h1, .sum h2, fun t y => ?_,
      fun t y h0 => ⟨?_, ?_, ?_⟩, fun Ω' h' => hsp η ▸ .sum fun i => h5 i Ω' fun p hp hp' =>
        h' p hp (hbt i hp')⟩
    · simp only [Finset.mul_sum, Finset.sum_mul, h3]
    · rw [← hab, map_sum]
      exact Finset.sum_congr rfl fun i _ => (h4 i t y h0).1
    · refine (Finset.sum_congr rfl fun i _ => (h4 i t y h0).2.1).trans ?_
      rw [← map_sum, ← planeOperator_sum fun i => (isPlaneTest_of_components (hb i)).contDiff,
        funext hab]
    · refine (Finset.sum_congr rfl fun i _ => (h4 i t y h0).2.2).trans ?_
      rw [← curveOperator_sum fun i => (isTestField_normalField hn hS.contMDiff
        (h5 i univ fun _ _ _ => mem_univ _)).1]
      exact congrArg (fun N => curveOperator he u P B σ N t y)
        (funext₂ fun _ _ => normalField_sum.symm)
  · obtain ⟨b, hb, hbt, hab, -⟩ := exists_sum_eq_of_components hW ha
    choose w h1 h2 h3 h4 using fun n => (h n).exists_conormal _ (hb n)
    refine ⟨fun t y => ∑ i, w i t y, .sum h1, fun t y h0 c c' hc hc' => ?_, fun t y h0 => ?_,
      fun Ω' h' => hsp w ▸ .sum fun i => h4 i Ω' fun p hp hp' => h' p hp (hbt i hp')⟩
    · rw [sum_inner]
      exact Finset.sum_eq_zero fun i _ => h2 i t y h0 c c' hc hc'
    · rw [← hab, map_sum]
      exact Finset.sum_congr rfl fun i _ => h3 i t y h0
  · exact h1.elim (hS.curveIntegral_le_iUnion hK hW h (.inl rfl) (fun n f b hf hb hfb =>
      (h n).curveIntegral_le f hf.1.continuous b hb (.inl hfb)) ha)
      (hS.curveIntegral_le_iUnion hK hW h (.inr rfl) (fun n f b hf hb hfb =>
        (h n).curveIntegral_le f hf.1.continuous b hb (.inr hfb)) ha)

end SeibergWitten.VortexSurface
