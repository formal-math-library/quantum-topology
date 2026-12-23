/-
The size of solutions of the linearised equation along a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.ClockOnCurve
import Canon.Lemmas.SeibergWitten.MovingPath.CurveSolution
import Canon.Lemmas.SeibergWitten.MovingPath.SlowWeight
import Canon.Lemmas.SeibergWitten.VortexSurface.DualCover
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDerivative
import Canon.Lemmas.SeibergWitten.VortexSurface.TangentModes
import Canon.Lemmas.SeibergWitten.VortexSurface.ThinTubes

/-!
# The size of solutions of the linearised equation

A vector field along a surface solves the linearised equation of holomorphic curves. A part of the
surface consists of the zeros of a normal section. Here we study the norm in mean square of the
normal part of the vector field, after it is cut off.

## Main definitions

* `SeibergWitten.MovingPath.IsSurfacePart`: the part of the surface.
* `SeibergWitten.MovingPath.normalMean`: the norm.

## Main results

* `SeibergWitten.MovingPath.sum_normalMean_sq_le`, `SeibergWitten.MovingPath.normalMean_le_sum`:
  sums of cut-off functions.
* `SeibergWitten.MovingPath.normalMean_sq_eq_of_isAxisChart`: in coordinates along the surface the
  norm does not depend on the section.
* `SeibergWitten.MovingPath.exists_boxQuaternion_eq`: if it is zero, the vector field is tangent.
-/

open Complex Filter Manifold MeasureTheory Metric MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField
open SeibergWitten.VortexPosition SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- In the open set `G` the surface `Z` is the curve of the zeros of the normal section `σ`, and the
field `v'` is `v`. This part of the curve is open and closed in `Ω`, and it is over `O`. -/
structure IsSurfacePart (v v' : ℝ → Y → Fin 3 → ℝ) (Ω : Set (ℝ × Y)) (σ : ℝ → Y → ℍ[ℝ])
    (Z : Set (ℝ × Y)) (O : Set Y) (G : Set (ℝ × Y)) : Prop where
  isOpen : IsOpen G
  subset : G ⊆ interior Ω
  field_eq (p : ℝ × Y) (hp : p ∈ G) : v p.1 p.2 = v' p.1 p.2
  mem_iff (p : ℝ × Y) (hp : p ∈ G) : p ∈ Z ↔ σ p.1 p.2 = 0
  snd_mem (p : ℝ × Y) (hp : p ∈ G) (h0 : σ p.1 p.2 = 0) : p.2 ∈ O
  eventually_notMem (p : ℝ × Y) (hp : p ∈ interior Ω) (h : p ∉ G) :
    ∀ᶠ q in 𝓝 p, σ q.1 q.2 = 0 → q ∉ G

/-- The norm in mean square, on the curve of the zeros of `σ`, of the normal part of the vector
field `V` times the function `χ`. -/
def normalMean [MeasurableSpace Y] [BorelSpace Y] (e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y)
    (σ : ℝ → Y → ℍ[ℝ]) (foot : ℝ × Y → ℝ × Y) (V : ℝ × Y → ℍ[ℝ]) (χ : ℝ → Y → ℝ) : ℝ :=
  √(curveIntegral e σ foot fun t y => ‖χ t y • derivMap e σ (t, y) (V (t, y))‖ ^ 2)

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v' : ℝ → Y → Fin 3 → ℝ} {Ω Z G : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]} {O : Set Y}
  {V : ℝ × Y → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
/-- Finite sums of functions on the curve. -/
theorem _root_.SeibergWitten.VortexSurface.IsCurveFunction.sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → Y → ℝ} (hf : ∀ i, IsCurveFunction σ Ω (f i)) :
    IsCurveFunction σ Ω fun t y => ∑ i ∈ s, f i t y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨continuous_const, HasCompactSupport.zero, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).of_eq_zero ih ((hf i).1.add ih.1) fun t y h h' => by rw [h, h', add_zero]

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Products with smooth functions. -/
theorem _root_.SeibergWitten.VortexSurface.IsTestField.mul_of_contMDiff {χ f : ℝ → Y → ℝ}
    (hχ : IsTestField G χ) (hf : IsSmoothFunctionFamily f) :
    IsTestField G fun t y => χ t y * f t y :=
  hχ.of_eq_zero (hχ.1.mul hf) fun t y h => by rw [h, zero_mul]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- The integral over the curve depends on the values there only. -/
theorem _root_.SeibergWitten.VortexSurface.IsCurveSetting.curveIntegral_congr
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {f g : ℝ → Y → ℝ}
    (h : ∀ t y, σ t y = 0 → f t y = g t y) :
    curveIntegral e σ foot f = curveIntegral e σ foot g := by
  refine congrArg lim (Filter.map_congr ?_)
  filter_upwards [Ioo_mem_nhdsGT hS.isRetraction.pos] with r hr
  exact congrArg _ (setIntegral_congr_fun
    (measurableSet_lt hS.isNormalSection.contMDiff.continuous.norm.measurable measurable_const)
      fun p hp => h _ _ (hS.isRetraction.eq_zero p (lt_trans hp hr.2)))

variable [T2Space Y] [CompactSpace Y]

variable (hS : IsCurveSetting he u v Ω σ P B d foot R) (hV : IsNormalSolutionOver he v' Z O V)
  (hG : IsSurfacePart v v' Ω σ Z O G)

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] [IsManifold (𝓡 3) ∞ Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] in
include hG in
/-- The surface and the curve near a common point. -/
theorem IsSurfacePart.eventually (p : ℝ × Y) (hp : p ∈ G) (h0 : σ p.1 p.2 = 0) :
    p ∈ interior Ω ∧ p.2 ∈ O ∧
      ∀ᶠ q in 𝓝 p, v q.1 q.2 = v' q.1 q.2 ∧ (q ∈ Z ↔ σ q.1 q.2 = 0) :=
  ⟨hG.subset hp, hG.snd_mem p hp h0, (hG.isOpen.eventually_mem hp).mono fun q hq =>
    ⟨hG.field_eq q hq, hG.mem_iff q hq⟩⟩

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The length of the normal part of a vector, in terms of a tangent vector. -/
theorem norm_derivMap_eq (hσ : IsNormalSection he u v Ω σ P B)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
    (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1) {p : ℝ × Y} (h0 : σ p.1 p.2 = 0) (hp : p ∈ Ω) {h : ℍ[ℝ]}
    (hh : derivMap e σ p h = 0) (hh0 : h ≠ 0) (x : ℍ[ℝ]) : ‖derivMap e σ p x‖ =
      1 / 2 * ‖x * h⁻¹ + imQ (v p.1 p.2) * (x * h⁻¹) * imQ (v p.1 p.2)‖ * ‖h‖ := by
  rw [← hσ.norm_normalVector h0 hp (hσ.imQ_mul_derivMap hn hv h0 x),
    normalVector_derivMap hσ hn hn1 hv hv1 h0 hp hh hh0, norm_smul, norm_mul]
  norm_num [mul_assoc]

include hS hV hG

/-- Solutions, cut off. -/
theorem exists_testField {χ : ℝ → Y → ℝ} (hχ : IsTestField G χ) :
    ∃ η w : ℝ → Y → ℍ[ℝ], IsTestField univ η ∧ IsTestField univ w ∧
      (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) ∧
      (∀ Z₀ : Set (ℝ × Y), (∀ p ∈ tsupport fun p : ℝ × Y => χ p.1 p.2, σ p.1 p.2 = 0 → p ∈ Z₀) →
        IsTestField (curveRegion σ d foot Z₀) (spread σ d foot η)) ∧
      (∀ t y, σ t y = 0 → η t y = χ t y • derivMap e σ (t, y) (V (t, y)) ∧
        w t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y ∧
        ‖w t y‖ ≤ (∑ i, |pathDeriv e χ t y (unit i)|) * ‖derivMap e σ (t, y) (V (t, y))‖) ∧
      normalMean e σ foot V χ = √(curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2) := by
  obtain ⟨η, w, h1, h2, h3, h4, h5⟩ := hV.exists_isTestField hS ⟨hχ.1, hχ.2.1, subset_univ _⟩
    fun p hp => hG.eventually p (hχ.2.2 hp)
  refine ⟨η, w, h1, h2, h3, fun Z₀ h => h4 _ fun p hp hp' _ =>
    h _ hp' (hS.isRetraction.eq_zero p hp), h5, ?_⟩
  rw [normalMean, hS.curveIntegral_congr fun t y h0 => by rw [← (h5 t y h0).1]]

/-- The function whose integral over the curve is the square of the norm. -/
theorem exists_normalMean_sq_eq (hM : ∃ M, ∀ p, ‖V p‖ ≤ M) {χ : ℝ → Y → ℝ}
    (hχ : IsTestField G χ) : ∃ f, IsCurveFunction σ Ω f ∧ (∀ t y, χ t y = 0 → f t y = 0) ∧
      (∀ t y, σ t y = 0 → f t y = χ t y ^ 2 * ‖derivMap e σ (t, y) (V (t, y))‖ ^ 2) ∧
        normalMean e σ foot V χ ^ 2 = curveIntegral e σ foot f := by
  obtain ⟨η, _, hη, -, -, hηs, hηf, hηm⟩ := exists_testField hS hV hG hχ
  obtain ⟨M, hM⟩ := hM
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hσ := hS.isNormalSection
  have hf (t : ℝ) (y : Y) (h0 : σ t y = 0) :
      ‖η t y‖ ^ 2 = χ t y ^ 2 * ‖derivMap e σ (t, y) (V (t, y))‖ ^ 2 := by
    rw [(hηf t y h0).1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hf' (t : ℝ) (y : Y) (h0 : σ t y = 0) : ‖η t y‖ ^ 2 ≤ χ t y ^ 2 * M ^ 2 := by
    rw [hf t y h0]
    by_cases h1 : χ t y = 0
    · simp [h1]
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        ((hσ.norm_derivMap_le hn hS.contMDiff h0 (interior_subset (hG.subset (hχ.2.2
          (subset_tsupport _ h1)))) _).trans (hM _)) 2) (sq_nonneg _)
  have h1 : IsClosed ({p : ℝ × Y | σ p.1 p.2 = 0} ∩ tsupport fun p : ℝ × Y => χ p.1 p.2) :=
    (isClosed_eq hσ.contMDiff.continuous continuous_const).inter (isClosed_tsupport _)
  have h2 : {p : ℝ × Y | σ p.1 p.2 = 0} ∩ (tsupport fun p : ℝ × Y => χ p.1 p.2) ⊆ Ω :=
    fun p hp => interior_subset (hG.subset (hχ.2.2 hp.2))
  have h3 (t : ℝ) (y : Y) (h0 : σ t y = 0) (h : η t y ≠ 0) :
      (t, y) ∈ {p : ℝ × Y | σ p.1 p.2 = 0} ∩ tsupport fun p : ℝ × Y => χ p.1 p.2 :=
    ⟨h0, subset_tsupport _ fun h' => h (by
      rw [(hηf t y h0).1, show χ t y = 0 from h', zero_smul])⟩
  have h4 (t : ℝ) (y : Y) (h : χ t y = 0) : min (‖η t y‖ ^ 2) (χ t y ^ 2 * M ^ 2) = 0 := by
    rw [h, zero_pow two_ne_zero, zero_mul, min_eq_right (sq_nonneg _)]
  refine ⟨fun t y => min (‖η t y‖ ^ 2) (χ t y ^ 2 * M ^ 2), ⟨(hη.1.continuous.norm.pow 2).min
    ((hχ.1.continuous.pow 2).mul_const _), hχ.2.1.mono fun p hp h => hp (h4 _ _ h),
    (closure_minimal (t := {p : ℝ × Y | σ p.1 p.2 = 0} ∩ tsupport fun p : ℝ × Y => χ p.1 p.2)
      (fun p hp => ⟨hp.1, subset_tsupport _ fun h => hp.2 (h4 _ _ h)⟩) h1).trans h2⟩, h4,
    fun t y h0 => (min_eq_left (hf' t y h0)).trans (hf t y h0), ?_⟩
  rw [hηm, Real.sq_sqrt (hη.isCompactPath.curveIntegral_norm_sq_nonneg hn
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hσ hS.isRetraction hS.exists_norm_le h1 h2 h3)]
  exact hS.curveIntegral_congr fun t y h0 => (min_eq_left (hf' t y h0)).symm

/-- Sums of squares. -/
theorem sum_normalMean_sq_le (hM : ∃ M, ∀ p, ‖V p‖ ≤ M) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {χ : ι → ℝ → Y → ℝ} (hχ : ∀ i, IsTestField G (χ i)) {ψ : κ → ℝ → Y → ℝ}
    (hψ : ∀ i, IsTestField G (ψ i))
    (h : ∀ t y, σ t y = 0 → ∑ i, χ i t y ^ 2 ≤ ∑ i, ψ i t y ^ 2) :
    ∑ i, normalMean e σ foot V (χ i) ^ 2 ≤ ∑ i, normalMean e σ foot V (ψ i) ^ 2 := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  choose f hf _ hf1 hf2 using fun i => exists_normalMean_sq_eq hS hV hG hM (hχ i)
  choose g hg _ hg1 hg2 using fun i => exists_normalMean_sq_eq hS hV hG hM (hψ i)
  simp only [hf2, hg2]
  rw [← curveIntegral_sum hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
    hS.isNormalSection hS.isRetraction hS.exists_norm_le hf fun _ _ _ => rfl,
    ← curveIntegral_sum hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
      hS.isNormalSection hS.isRetraction hS.exists_norm_le hg fun _ _ _ => rfl]
  refine curveIntegral_le hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self
    hS.isNormalSection hS.isRetraction hS.exists_norm_le (.sum _ hf) (.sum _ hg) fun t y h0 => ?_
  simp only [hf1 _ t y h0, hg1 _ t y h0, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (h t y h0) (sq_nonneg _)

/-- **The triangle inequality.** -/
theorem normalMean_le_sum {ι : Type*} [Fintype ι] {χ : ι → ℝ → Y → ℝ}
    (hχ : ∀ i, IsTestField G (χ i)) {ψ : ℝ → Y → ℝ} (hψ : IsTestField G ψ)
    (h : ∀ t y, σ t y = 0 → |ψ t y| ≤ ∑ i, |χ i t y|) :
    normalMean e σ foot V ψ ≤ ∑ i, normalMean e σ foot V (χ i) := by
  choose η w hη hw h1 h2 h3 h4 using fun i => exists_testField hS hV hG (hχ i)
  obtain ⟨η', _, hη', -, -, -, hηf, hηm⟩ := exists_testField hS hV hG hψ
  simp only [h4, hηm]
  refine sqrt_curveIntegral_le_sum
    (Z := {p : ℝ × Y | σ p.1 p.2 = 0} ∩ ⋃ i, tsupport fun p : ℝ × Y => χ i p.1 p.2)
    (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le ((isClosed_eq hS.isNormalSection.contMDiff.continuous continuous_const).inter
      (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)) (fun p hp => ?_)
      (fun i => (hη i).isCompactPath) hη'.isCompactPath (fun i t y h0 h => ⟨h0, mem_iUnion.2 ⟨i,
        subset_tsupport _ fun h' => h ?_⟩⟩) fun t y h0 => ?_
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hp.2
    exact interior_subset (hG.eventually p ((hχ i).2.2 hi) hp.1).1
  · rw [(h3 i t y h0).1, show χ i t y = 0 from h', zero_smul]
  · simp only [(hηf t y h0).1, (h3 _ t y h0).1, norm_smul, Real.norm_eq_abs, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h t y h0) (norm_nonneg _)

/-- **The norm in coordinates** along the surface. -/
theorem normalMean_sq_eq_of_isAxisChart (hM : ∃ M, ∀ p, ‖V p‖ ≤ M) {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsAxisChart he v' K Z Ψ J) {χ : ℝ → Y → ℝ}
    (hχ : IsTestField G χ) (hs : (tsupport fun p : ℝ × Y => χ p.1 p.2) ⊆ Ψ '' ball 0 1) :
    normalMean e σ foot V χ ^ 2 = ∫ ζ in ball (0 : ℂ) 1,
      let p := Ψ (ζ, 0); let h := boxQuaternion he Ψ (ζ, 0) (1, 0); let w := V p * h⁻¹
      (1 / 2 * χ p.1 p.2 * ‖w + imQ (v' p.1 p.2) * w * imQ (v' p.1 p.2)‖ * ‖h‖ ^ 2) ^ 2 := by
  obtain ⟨f, hf, h1, h2, h3⟩ := exists_normalMean_sq_eq hS hV hG hM hχ
  have h4 (t : ℝ) (y : Y) (h : f t y ≠ 0) : (t, y) ∈ tsupport fun p : ℝ × Y => χ p.1 p.2 :=
    subset_tsupport _ (mt (h1 t y) h)
  rw [h3, hΨ.curveIntegral_eq hS hf fun t y h => ⟨hs (h4 t y h), hG.mem_iff _ (hχ.2.2 (h4 t y h)),
    fun _ => ⟨hG.subset (hχ.2.2 (h4 t y h)), hG.field_eq _ (hχ.2.2 (h4 t y h))⟩⟩]
  refine setIntegral_congr_fun measurableSet_ball fun ζ hζ => ?_
  have hζ : ζ ∈ ball (0 : ℂ) 2 := ball_subset_ball one_le_two hζ
  have hm : (ζ, 0) ∈ ball (0 : ℂ × ℂ) 2 := by simpa using hζ
  dsimp only
  by_cases h5 : χ (Ψ (ζ, 0)).1 (Ψ (ζ, 0)).2 = 0
  · simp [h5, h1 _ _ h5]
  have h6 : Ψ (ζ, 0) ∈ G := hχ.2.2 (subset_tsupport _ h5)
  have h7 := (hG.mem_iff _ h6).1 ((hΨ.mem_iff _ hm).2 rfl)
  have h8 := hΨ.derivMap_eq_zero hS.isNormalSection.contMDiff hζ
    ((hG.isOpen.eventually_mem h6).mono fun q hq => (hG.mem_iff q hq).1) 1
  have h9 : boxQuaternion he Ψ (ζ, 0) (1, 0) ≠ 0 := fun h10 => by
    have h11 := hΨ.norm_le _ hm (1, 0)
    rw [h10, norm_zero, mul_zero, norm_le_zero_iff] at h11
    exact one_ne_zero (congrArg Prod.fst h11)
  rw [h2 _ _ h7, norm_derivMap_eq hS.isNormalSection
    (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff hS.dotProduct_self
    h7 (interior_subset (hG.subset h6)) h8 h9, hG.field_eq _ h6]
  ring

/-- Solutions are square integrable with weights that decay. -/
theorem exists_normalMean_le (hM : ∃ M, ∀ p, ‖V p‖ ≤ M) {β : ℝ → ℝ} {γ : ℝ} (hβ : ContDiff ℝ ∞ β)
    (hγ : 0 < γ) (hβγ : ∀ t, |deriv β t| ≤ γ * β t) (hβi : Integrable fun t => β t ^ 2) :
    ∃ C, ∀ ψ : ℝ → Y → ℝ, IsTestField G ψ → (∀ t y, ψ t y ∈ Icc 0 1) →
      normalMean e σ foot V (fun t y => ψ t y * β t) ≤ C := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hd := hS.isRetraction
  have hσ := hS.isNormalSection
  have h0c : IsClosed {p : ℝ × Y | σ p.1 p.2 = 0} :=
    isClosed_eq hσ.contMDiff.continuous continuous_const
  obtain ⟨M, hM⟩ := hM
  obtain ⟨C₀, hC₀, h1⟩ := exists_abs_time_sub_le hn hn1 hS.contMDiff hS.dotProduct_self hσ hd
    hS.exists_norm_le
  obtain ⟨C₁, r₀, hr₀, h2⟩ := exists_tendsto_curveIntegral hn hn1 hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hσ hd hS.exists_norm_le
  obtain ⟨r, hr, hr1, hrd, hr2⟩ : ∃ r > 0, r < r₀ ∧ r < d ∧ C₁ * r ≤ 1 := by
    have h3 : Tendsto (fun r => C₁ * r) (𝓝[>] 0) (𝓝 0) :=
      (Continuous.tendsto' (by fun_prop) 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds
    obtain ⟨r, h4, h6, h7⟩ := ((h3.eventually_le_const one_pos).and
      (Ioo_mem_nhdsGT (lt_min hr₀ hd.pos))).exists
    exact ⟨r, h6, h7.trans_le (min_le_left _ _), h7.trans_le (min_le_right _ _), h4⟩
  have := isFiniteMeasure_frameVolume he
  have hβ0 (t : ℝ) : 0 ≤ β t :=
    (mul_nonneg_iff_of_pos_left hγ).1 ((abs_nonneg _).trans (hβγ t))
  have h3 : Integrable (fun p : ℝ × Y => (M * Real.exp (γ * C₀) * β p.1) ^ 2)
      (volume.prod (frameVolume e)) := by
    simp only [mul_pow _ (β _)]
    exact (hβi.const_mul _).comp_fst _
  refine ⟨√((∫ p : ℝ × Y, (M * Real.exp (γ * C₀) * β p.1) ^ 2 ∂(volume.prod (frameVolume e))) /
    r ^ 2), fun ψ hψ hψ1 => ?_⟩
  have hψβ : IsTestField G fun t y => ψ t y * β t :=
    hψ.mul_of_contMDiff (hβ.contMDiff.comp contMDiff_fst)
  obtain ⟨η, _, hη, -, -, -, hηf, hηm⟩ := exists_testField hS hV hG hψβ
  have hηΩ : closure ({p : ℝ × Y | σ p.1 p.2 = 0} ∩
      Function.support fun p : ℝ × Y => ‖η p.1 p.2‖ ^ 2) ⊆ Ω := by
    refine (closure_minimal (t := {p : ℝ × Y | σ p.1 p.2 = 0} ∩ tsupport fun p : ℝ × Y => ψ p.1 p.2)
      (fun p hp => ⟨hp.1, subset_tsupport _ fun h => hp.2 ?_⟩)
        (h0c.inter (isClosed_tsupport _))).trans fun p hp =>
          interior_subset (hG.eventually p (hψ.2.2 hp.2) hp.1).1
    simp only [(hηf _ _ hp.1).1, show ψ p.1 p.2 = 0 from h]
    simp
  have h4 (p : ℝ × Y) (hp : ‖σ p.1 p.2‖ < r) :
      ‖η (foot p).1 (foot p).2‖ ^ 2 ≤ (M * Real.exp (γ * C₀) * β p.1) ^ 2 := by
    have h5 := hd.eq_zero p (hp.trans hrd)
    by_cases h6 : η (foot p).1 (foot p).2 = 0
    · rw [h6, norm_zero, zero_pow two_ne_zero]
      positivity
    have h7 : foot p ∈ Ω := hηΩ (subset_closure ⟨h5, by simpa using h6⟩)
    have h8 := hβ0 (foot p).1
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    rw [(hηf _ _ h5).1, norm_smul, mul_comm]
    have h9 := mul_le_mul ((hσ.norm_derivMap_le hn hS.contMDiff h5 h7 (V (foot p))).trans (hM _))
      ((Real.norm_of_nonneg (mul_nonneg (hψ1 (foot p).1 (foot p).2).1 h8)).trans_le
        (mul_le_of_le_one_left h8 (hψ1 (foot p).1 (foot p).2).2)) (norm_nonneg _)
          ((norm_nonneg _).trans (hM p))
    refine h9.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((le_exp_mul_of_deriv (hβ.differentiable (by simp)) hβγ _
      p.1).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left ?_ hγ.le)) (hβ0 _))) ((norm_nonneg _).trans (hM p))
    rw [abs_sub_comm]
    exact h1 p (hp.trans hrd) h7
  obtain ⟨h5, -, h6⟩ := h2 (fun t y => ‖η t y‖ ^ 2) (hη.1.continuous.norm.pow 2)
    (hη.2.1.mono fun p hp h => hp (by simp [show η p.1 p.2 = 0 from h])) (fun _ _ => sq_nonneg _)
      hηΩ
  rw [hηm]
  refine Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity)).2 ?_)
  have h7 : ∫ p in {p : ℝ × Y | ‖σ p.1 p.2‖ < r}, ‖η (foot p).1 (foot p).2‖ ^ 2
      ∂(volume.prod (frameVolume e)) ≤
        ∫ p : ℝ × Y, (M * Real.exp (γ * C₀) * β p.1) ^ 2 ∂(volume.prod (frameVolume e)) :=
    (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) h3.integrableOn
      (ae_restrict_of_forall_mem (measurableSet_lt hσ.contMDiff.continuous.norm.measurable
        measurable_const) h4)).trans (setIntegral_le_integral h3 (.of_forall fun _ => sq_nonneg _))
  have h8 := (abs_le.1 (h6 r hr hr1)).1
  generalize curveIntegral e σ foot (fun t y => ‖η t y‖ ^ 2) = I at *
  have h9 : C₁ * r ^ 3 * I ≤ r ^ 2 * I := by
    nlinarith [mul_le_mul_of_nonneg_right hr2 (mul_nonneg (sq_nonneg r) h5)]
  have h10 : 3 * r ^ 2 * I ≤ Real.pi * r ^ 2 * I := by
    gcongr
    exact Real.pi_gt_three.le
  nlinarith [mul_nonneg (sq_nonneg r) h5]

/-- Bounded solutions on a small part of the curve. -/
theorem normalMean_sq_le {M : ℝ} (hM : ∀ p, ‖V p‖ ≤ M) {χ φ : ℝ → Y → ℝ} (hχ : IsTestField G χ)
    (hφ : IsTestField G φ) {c : ℝ} (h : ∀ t y, σ t y = 0 → (χ t y * M) ^ 2 ≤ c * φ t y) :
    normalMean e σ foot V χ ^ 2 ≤ c * curveIntegral e σ foot φ := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hσ := hS.isNormalSection
  obtain ⟨f, hf, -, h1, h2⟩ := exists_normalMean_sq_eq hS hV hG ⟨M, hM⟩ hχ
  have h3 {φ : ℝ → Y → ℝ} (hφ : IsTestField G φ) : IsCurveFunction σ Ω φ := by
    exact ⟨hφ.1.continuous, hφ.2.1, (closure_mono inter_subset_right).trans
      (hφ.2.2.trans (hG.subset.trans interior_subset))⟩
  rw [h2, ← add_zero (c * _), ← zero_mul (curveIntegral e σ foot φ), ← curveIntegral_add hn hn1
    hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self hσ hS.isRetraction
      hS.exists_norm_le (h3 hφ) (h3 hφ) c 0 fun t y _ => (by ring : c • φ t y = _)]
  refine curveIntegral_le hn hn1 hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self hσ
    hS.isRetraction hS.exists_norm_le hf (h3 (hφ.smul c)) fun t y h0 => ?_
  rw [h1 t y h0, ← mul_pow]
  by_cases h4 : χ t y = 0
  · simpa [h4] using h t y h0
  refine le_trans ?_ (h t y h0)
  rw [mul_pow, mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    ((hσ.norm_derivMap_le hn hS.contMDiff h0 (interior_subset (hG.subset (hχ.2.2
      (subset_tsupport _ h4)))) _).trans (hM _)) 2) (sq_nonneg _)

/-- **Solutions that are zero in mean square** are tangent. -/
theorem exists_boxQuaternion_eq (hM : ∃ M, ∀ p, ‖V p‖ ≤ M) {K : ℝ} {Ψ : ℂ × ℂ → ℝ × Y}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsAxisChart he v' K Z Ψ J) {χ : ℝ → Y → ℝ}
    (hχ : IsTestField G χ) (hs : (tsupport fun p : ℝ × Y => χ p.1 p.2) ⊆ Ψ '' ball 0 1)
    (h0 : χ (Ψ 0).1 (Ψ 0).2 ≠ 0) (hm : normalMean e σ foot V χ = 0) :
    ∃ a, boxQuaternion he Ψ 0 (a, 0) = V (Ψ 0) := by
  have hσ := hS.isNormalSection
  obtain ⟨f, hf, h1, h2, h3⟩ := exists_normalMean_sq_eq hS hV hG hM hχ
  have h4 (t : ℝ) (y : Y) (h : f t y ≠ 0) : (t, y) ∈ tsupport fun p : ℝ × Y => χ p.1 p.2 :=
    subset_tsupport _ (mt (h1 t y) h)
  have hm' {ζ : ℂ} {r : ℝ} (hζ : ζ ∈ ball 0 r) : (ζ, 0) ∈ ball (0 : ℂ × ℂ) r := by
    simpa using hζ
  rw [hm, zero_pow two_ne_zero, hΨ.curveIntegral_eq hS hf fun t y h => ⟨hs (h4 t y h),
    hG.mem_iff _ (hχ.2.2 (h4 t y h)), fun _ => ⟨hG.subset (hχ.2.2 (h4 t y h)),
      hG.field_eq _ (hχ.2.2 (h4 t y h))⟩⟩] at h3
  have hc : ContinuousOn (fun ζ : ℂ => f (Ψ (ζ, 0)).1 (Ψ (ζ, 0)).2 *
      ‖boxQuaternion he Ψ (ζ, 0) (1, 0)‖ ^ 2) (ball 0 2) :=
    (hf.1.comp_continuousOn (hΨ.contMDiffOn.continuousOn.comp (by fun_prop) fun ζ hζ => hm' hζ)).mul
      ((((hΨ.toIsFieldChart.contDiffOn_boxQuaternion isOpen_ball).continuousOn.comp
        (f := fun ζ : ℂ => (ζ, (0 : ℂ))) (by fun_prop) fun ζ hζ => hm' hζ).clm_apply
          continuousOn_const).norm.pow 2)
  have h5 (ζ : ℂ) (hζ : ζ ∈ ball 0 1) : 0 ≤ f (Ψ (ζ, 0)).1 (Ψ (ζ, 0)).2 *
      ‖boxQuaternion he Ψ (ζ, 0) (1, 0)‖ ^ 2 := by
    refine mul_nonneg ?_ (sq_nonneg _)
    by_cases h6 : f (Ψ (ζ, 0)).1 (Ψ (ζ, 0)).2 = 0
    · exact h6.ge
    rw [h2 _ _ ((hG.mem_iff _ (hχ.2.2 (h4 _ _ h6))).1
      ((hΨ.mem_iff _ (hm' (ball_subset_ball one_le_two hζ))).2 rfl))]
    positivity
  have h6 := Measure.eqOn_open_of_ae_eq ((setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_ball h5)
      (((hc.mono (closedBall_subset_ball one_lt_two)).integrableOn_compact
        (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall)).1 h3.symm) isOpen_ball
          (hc.mono (ball_subset_ball one_le_two)) continuousOn_const (mem_ball_self one_pos)
  have h7 : Ψ 0 ∈ G := hχ.2.2 (subset_tsupport _ h0)
  have h8 := (hG.mem_iff _ h7).1 ((hΨ.mem_iff 0 (mem_ball_self two_pos)).2 rfl)
  set h := boxQuaternion he Ψ 0 (1, 0)
  have h9 : derivMap e σ (Ψ 0) h = 0 := hΨ.derivMap_eq_zero hσ.contMDiff (mem_ball_self two_pos)
    ((hG.isOpen.eventually_mem h7).mono fun q hq => (hG.mem_iff q hq).1) 1
  have h10 : h ≠ 0 := fun h10 => by
    have h11 := hΨ.norm_le 0 (mem_ball_self two_pos) (1, 0)
    rw [show boxQuaternion he Ψ 0 (1, 0) = 0 from h10, norm_zero, mul_zero, norm_le_zero_iff] at h11
    exact one_ne_zero (congrArg Prod.fst h11)
  have h11 : f (Ψ 0).1 (Ψ 0).2 = 0 := (mul_eq_zero.1 h6).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.2 h10))
  have hv1 := hS.dotProduct_self (Ψ 0).1 (Ψ 0).2
  set w := V (Ψ 0) * h⁻¹
  have h12 : w + imQ (v (Ψ 0).1 (Ψ 0).2) * w * imQ (v (Ψ 0).1 (Ψ 0).2) = 0 := by
    rw [h2 _ _ h8, mul_eq_zero_iff_left (pow_ne_zero 2 h0), sq_eq_zero_iff, norm_derivMap_eq hσ
      (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
      (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff hS.dotProduct_self
      h8 (interior_subset (hG.subset h7)) h9 h10] at h11
    simpa [h10] using h11
  have h13 : imQ (v (Ψ 0).1 (Ψ 0).2) * w = w * imQ (v (Ψ 0).1 (Ψ 0).2) := by
    have h14 := congrArg (imQ (v (Ψ 0).1 (Ψ 0).2) * ·) h12
    simp only [mul_add, mul_zero, ← mul_assoc, imQ_mul_self_of_dotProduct_self hv1, neg_mul,
      one_mul] at h14
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
  have h14 := (eq_re_add_smul_imQ_of_commute hv1 h13).1
  have h15 : boxQuaternion he Ψ 0 (I, 0) = imQ (v (Ψ 0).1 (Ψ 0).2) * h := by
    rw [hG.field_eq _ h7, ← hΨ.boxQuaternion_apply _ (mem_ball_self two_pos)]
    have h15 := hΨ.apply_eq 0 (by simp) (1, 0)
    rw [show J 0 (1, 0) = _ from h15]
    simp
  have h16 (s t : ℝ) : boxQuaternion he Ψ 0 (s + t * I, 0) =
      ((s : ℍ[ℝ]) + t • imQ (v (Ψ 0).1 (Ψ 0).2)) * h := by
    rw [add_mul, smul_mul_assoc, ← h15, Quaternion.coe_mul_eq_smul, ← map_smul, ← map_smul,
      ← map_add]
    simp
  refine ⟨_, (h16 w.re (imVec w ⬝ᵥ v (Ψ 0).1 (Ψ 0).2)).trans ?_⟩
  rw [← h14]
  exact inv_mul_cancel_right₀ h10 _

end SeibergWitten.MovingPath
