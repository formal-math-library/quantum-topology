/-
The linearised equation on separate parts of a holomorphic curve.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.DualUnion

/-!
# The linearised equation on separate parts of a curve

If the linearised equation of a holomorphic curve can be solved on two separate parts, with supports
in larger parts that are separate too, then it can be solved on their union with the same bound and
the same error. So can the adjoint equation.

## Main results

* `SeibergWitten.VortexSurface.IsSolvable.union`
* `SeibergWitten.VortexSurface.IsDualSolvable.union`
-/

open Filter Manifold FurtherProofs.MonopoleKnot SeibergWitten.LargeField Set Topology
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- The union of two parts. -/
private theorem mem_union_iff {α : Type*} {S : Fin 2 → Set α} {x : α} :
    x ∈ S 0 ∪ S 1 ↔ ∃ j, x ∈ S j :=
  (Fin.exists_fin_two (p := fun j => x ∈ S j)).symm

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- **Cut-offs for two separate parts**: functions that are one near a part and zero near the
other. -/
private theorem exists_cutoffs {Z' : Fin 2 → Set (ℝ × Y)} (hZ' : ∀ j, IsClosed (Z' j))
    (hd : Disjoint (Z' 0) (Z' 1)) : ∃ χ : Fin 2 → ℝ × Y → ℝ,
      (∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (χ j) ∧ ∀ p, χ j p ∈ Icc (0 : ℝ) 1) ∧
      ∀ j k, ∀ p ∈ Z' k, ∀ᶠ x in 𝓝 p, χ j x = if j = k then 1 else 0 := by
  obtain ⟨f, h0, h1, hf⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤)
    (𝓘(ℝ, ℝ).prod (𝓡 3)) (hZ' 0) (hZ' 1) hd
  rw [eventually_nhdsSet_iff_forall] at h0 h1
  refine ⟨![fun p => 1 - f p, f], ?_, ?_⟩
  · simp only [Fin.forall_fin_two]
    exact ⟨⟨contMDiff_const.sub f.contMDiff,
      fun p => ⟨sub_nonneg.2 (hf p).2, sub_le_self _ (hf p).1⟩⟩, f.contMDiff, hf⟩
  · simp only [Fin.forall_fin_two]
    refine ⟨⟨fun p hp => (h0 p hp).mono fun x hx => ?_, fun p hp => (h1 p hp).mono fun x hx => ?_⟩,
      fun p hp => (h0 p hp).mono fun x hx => ?_, fun p hp => (h1 p hp).mono fun x hx => ?_⟩ <;>
    simp [hx]

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The linearised equation at the zeros off the support. -/
private theorem curveOperator_eq_zero (hd : IsRetraction e σ d foot R) {Z : Set (ℝ × Y)}
    {η : ℝ → Y → ℍ[ℝ]} (hη : IsTestField (curveRegion σ d foot Z) (spread σ d foot η)) {t : ℝ}
    {y : Y} (h0 : σ t y = 0) (hy : (t, y) ∉ Z) :
    curveOperator he u P B σ (normalField he u v σ d foot η) t y = 0 := by
  rw [curveOperator_congr (η' := fun _ _ => 0), curveOperator_zero]
  filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h =>
    hy (mem_of_tsupport_spread hd hη.2.2 h0 h)] with p hp
  rw [normalField, hp]
  simp [alphaPart]

omit [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The linearised equation where a cut-off is constant. -/
private theorem curveOperator_cutoff (hd : IsRetraction e σ d foot R)
    (hσ : Continuous fun p : ℝ × Y => σ p.1 p.2) {η : ℝ → Y → ℍ[ℝ]}
    (hη : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y =>
      normalField he u v σ d foot η p.1 p.2) {χ : ℝ × Y → ℝ} {c t : ℝ} {y : Y} (h0 : σ t y = 0)
    (hχ : ∀ᶠ x in 𝓝 (t, y), χ x = c) :
    curveOperator he u P B σ (normalField he u v σ d foot fun t y => χ (t, y) • η t y) t y =
      c • curveOperator he u P B σ (normalField he u v σ d foot η) t y := by
  rw [← curveOperator_smul c (hη.mdifferentiable (by simp) _)]
  have hd0 : ‖σ t y‖ < d := by
    rw [h0, norm_zero]
    exact hd.pos
  have h1 := hd.contMDiffOn.continuousOn.continuousAt
    ((isOpen_lt hσ.norm continuous_const).mem_nhds (x := (t, y)) hd0)
  rw [ContinuousAt, hd.eq_self (t, y) h0] at h1
  refine curveOperator_congr ((h1.eventually hχ).mono fun p hp => ?_)
  rw [← normalField_smul]
  simp only [normalField, spread, Prod.mk.eta, hp]

/-- The mean square of a field that is a sum over separate parts. -/
private theorem IsCurveSetting.curveIntegral_eq_sum (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {Z' : Fin 2 → Set (ℝ × Y)} (hZ' : ∀ j, IsClosed (Z' j) ∧ Z' j ⊆ interior Ω)
    (hd : Disjoint (Z' 0) (Z' 1)) {f : Fin 2 → ℝ → Y → ℍ[ℝ]} (hf : ∀ j, IsCompactPath (f j))
    (hfZ : ∀ j t y, σ t y = 0 → f j t y ≠ 0 → (t, y) ∈ Z' j) {g : ℝ → Y → ℍ[ℝ]}
    (hg : ∀ t y, σ t y = 0 → g t y = ∑ j, f j t y) :
    curveIntegral e σ foot (fun t y => ‖g t y‖ ^ 2) =
      ∑ j, curveIntegral e σ foot fun t y => ‖f j t y‖ ^ 2 := by
  refine curveIntegral_sum (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le (fun j => ?_) fun t y h0 => ?_
  · simp only [← real_inner_self_eq_norm_sq]
    exact isCurveFunction_inner (hZ' j).1 ((hZ' j).2.trans interior_subset) (hf j).1 (hf j)
      fun t y h0 hp => .inl (not_imp_comm.1 (hfZ j t y h0) hp)
  · rw [hg t y h0, Fin.sum_univ_two, Fin.sum_univ_two]
    by_cases h : f 0 t y = 0
    · simp [h]
    · simp [not_imp_comm.1 (hfZ 1 t y h0) (disjoint_left.1 hd (hfZ 0 t y h0 h))]

/-- The parts of a field on two separate parts of the curve. -/
private theorem IsCurveSetting.parts (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {Z Z' : Fin 2 → Set (ℝ × Y)} (hZ : ∀ j, IsClosed (Z j) ∧ Z j ⊆ Z' j)
    (hZ' : ∀ j, IsClosed (Z' j) ∧ Z' j ⊆ interior Ω) (hd : Disjoint (Z' 0) (Z' 1))
    {χ : Fin 2 → ℝ × Y → ℝ}
    (hχ : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (χ j) ∧ ∀ p, χ j p ∈ Icc (0 : ℝ) 1)
    (hχZ : ∀ j k, ∀ p ∈ Z' k, ∀ᶠ x in 𝓝 p, χ j x = if j = k then 1 else 0) {w : ℝ → Y → ℍ[ℝ]}
    (hw : IsTestField univ w)
    (hws : IsTestField (curveRegion σ d foot (Z 0 ∪ Z 1)) (spread σ d foot w)) :
    (∀ j, IsTestField univ (fun t y => χ j (t, y) • w t y) ∧
      IsTestField (curveRegion σ d foot (Z j)) (spread σ d foot fun t y => χ j (t, y) • w t y)) ∧
    (∀ t y, σ t y = 0 → w t y = ∑ j, χ j (t, y) • w t y) ∧
    curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) =
      ∑ j, curveIntegral e σ foot fun t y => ‖χ j (t, y) • w t y‖ ^ 2 := by
  have h1 (j : Fin 2) := isTestField_cutoff
    (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero)
    (fun y => dotProduct_direction_self he u (hS.field_ne_zero y)) hS.contMDiff
    hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le ⟨(hZ 0).1.union (hZ 1).1,
      union_subset ((hZ 0).2.trans (hZ' 0).2) ((hZ 1).2.trans (hZ' 1).2)⟩
    (hZ j).1 (hχ j).1 (hχ j).2 (fun p hp _ hi => by
      obtain ⟨k, hk⟩ := mem_union_iff.1 hp
      rw [(hχZ j k p ((hZ k).2 hk)).self_of_nhds] at hi
      rwa [(ite_ne_right_iff.1 hi).1]) hw hws
  have h2 (t : ℝ) (y : Y) (h0 : σ t y = 0) : w t y = ∑ j, χ j (t, y) • w t y := by
    by_cases hy : w t y = 0
    · simp [hy]
    · obtain ⟨k, hk⟩ := mem_union_iff.1 (mem_of_isTestField_spread hS.isRetraction hws h0 hy)
      simp [(hχZ _ k _ ((hZ k).2 hk)).self_of_nhds]
  exact ⟨fun j => ⟨(h1 j).1, (h1 j).2.1⟩, h2, hS.curveIntegral_eq_sum hZ' hd
    (fun j => (h1 j).1.isCompactPath) (fun j t y h0 hy =>
      (hZ j).2 (mem_of_isTestField_spread hS.isRetraction (h1 j).2.1 h0 hy)) h2⟩

omit [T2Space Y] [CompactSpace Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The sum of fields on the two parts. -/
private theorem isTestField_spread_sum {Z' : Fin 2 → Set (ℝ × Y)} {w : Fin 2 → ℝ → Y → ℍ[ℝ]}
    (hw : ∀ j, IsTestField (curveRegion σ d foot (Z' j)) (spread σ d foot (w j))) :
    IsTestField (curveRegion σ d foot (Z' 0 ∪ Z' 1)) (spread σ d foot fun t y => ∑ j, w j t y) := by
  have h1 : spread σ d foot (fun t y => ∑ j, w j t y) =
      fun t y => ∑ j, spread σ d foot (w j) t y := by
    funext t y
    simp only [spread, Finset.smul_sum]
  rw [h1]
  exact .sum fun j => ⟨(hw j).1, (hw j).2.1,
    (hw j).2.2.trans fun p hp hpd => mem_union_iff.2 ⟨j, hp hpd⟩⟩

/-- The linearised equation can be solved on **two separate parts** of a curve, if it can be solved
on each of them. The bound and the error do not grow. -/
theorem IsSolvable.union (hS : IsCurveSetting he u v Ω σ P B d foot R) {Z Z' : Fin 2 → Set (ℝ × Y)}
    (hZ : ∀ j, IsClosed (Z j) ∧ Z j ⊆ Z' j) (hZ' : ∀ j, IsClosed (Z' j) ∧ Z' j ⊆ interior Ω)
    (hd : Disjoint (Z' 0) (Z' 1)) {K δ : ℝ}
    (h : ∀ j, IsSolvable he u v σ P B d foot (curveRegion σ d foot (Z j))
      (curveRegion σ d foot (Z' j)) K δ) :
    IsSolvable he u v σ P B d foot (curveRegion σ d foot (Z 0 ∪ Z 1))
      (curveRegion σ d foot (Z' 0 ∪ Z' 1)) K δ := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hr := hS.isRetraction
  obtain ⟨χ, hχ, hχZ⟩ := exists_cutoffs (fun j => (hZ' j).1) hd
  intro w hw hws hwc
  obtain ⟨hwj, hχw, hw1⟩ := hS.parts hZ hZ' hd hχ hχZ hw hws
  choose η w' h1 h2 h3 h4 h5 h6 h7 using fun j => h j (fun t y => χ j (t, y) • w t y) (hwj j).1
    (hwj j).2 fun t y h0 a b ha hb => by rw [real_inner_smul_left, hwc t y h0 a b ha hb, mul_zero]
  refine ⟨fun t y => ∑ j, η j t y, fun t y => ∑ j, w' j t y, .sum h1, isTestField_spread_sum h2,
    fun t y => ?_, .sum h4, fun t y h0 => ?_, ?_, ?_⟩
  · simp only [Finset.mul_sum, Finset.sum_mul, h3]
  · refine (Finset.sum_congr rfl fun j _ => h5 j t y h0).trans ?_
    rw [← curveOperator_sum fun j => (isTestField_normalField hn hS.contMDiff (h2 j)).1]
    exact congrArg (fun N => curveOperator he u P B σ N t y)
      (funext₂ fun _ _ => normalField_sum.symm)
  · rw [hw1, Finset.mul_sum, hS.curveIntegral_eq_sum hZ' hd (fun j => (h1 j).isCompactPath)
      (fun j t y => mem_of_isTestField_spread hr (h2 j)) fun _ _ _ => rfl]
    exact Finset.sum_le_sum fun j _ => h6 j
  · rw [hw1, Finset.mul_sum, hS.curveIntegral_eq_sum hZ' hd
      (f := fun j t y => w' j t y - χ j (t, y) • w t y)
      (fun j => (h4 j).isCompactPath.sub (hwj j).1.isCompactPath) (fun j t y h0 hy => ?_)
      fun t y h0 => by rw [Finset.sum_sub_distrib, ← hχw t y h0]]
    · exact Finset.sum_le_sum fun j _ => h7 j
    · by_contra h8
      rw [h5 j t y h0, curveOperator_eq_zero hr (h2 j) h0 h8, zero_sub, neg_ne_zero] at hy
      exact h8 ((hZ j).2 (mem_of_isTestField_spread hr (hwj j).2 h0 hy))

/-- The adjoint equation can be solved on **two separate parts** of a curve, if it can be solved on
each of them. On the first part there are no normal fields `q i`. -/
theorem IsDualSolvable.union (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {Z Z' : Fin 2 → Set (ℝ × Y)} (hZ : ∀ j, IsClosed (Z j) ∧ Z j ⊆ Z' j)
    (hZ' : ∀ j, IsClosed (Z' j) ∧ Z' j ⊆ interior Ω) (hd : Disjoint (Z' 0) (Z' 1)) {K δ : ℝ}
    {q₀ : Fin 0 → ℝ → Y → ℍ[ℝ]} {m : ℕ} {q : Fin m → ℝ → Y → ℍ[ℝ]}
    (hq : ∀ i, IsTestField univ (q i) ∧ ∀ t y, σ t y = 0 → q i t y ≠ 0 → (t, y) ∈ Z' 1)
    (h₀ : IsDualSolvable he u v σ P B d foot q₀ (curveRegion σ d foot (Z' 0))
      (curveRegion σ d foot (Z 0)) (curveRegion σ d foot (Z' 0)) K δ)
    (h₁ : IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot (Z' 1))
      (curveRegion σ d foot (Z 1)) (curveRegion σ d foot (Z' 1)) K δ) :
    IsDualSolvable he u v σ P B d foot q (curveRegion σ d foot (Z' 0 ∪ Z' 1))
      (curveRegion σ d foot (Z 0 ∪ Z 1)) (curveRegion σ d foot (Z' 0 ∪ Z' 1)) K δ := by
  have hn := contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero
  have hr := hS.isRetraction
  obtain ⟨χ, hχ, hχZ⟩ := exists_cutoffs (fun j => (hZ' j).1) hd
  intro g hg hgs hgv
  obtain ⟨hgj, -, hg1⟩ := hS.parts hZ hZ' hd hχ hχZ hg hgs
  have hgv' (j : Fin 2) (t : ℝ) (y : Y) : imQ (v t y) * χ j (t, y) • g t y =
      χ j (t, y) • g t y * imQ (direction he u y) := by
    rw [mul_smul_comm, hgv, smul_mul_assoc]
  -- the solutions on the parts, with no normal fields on the first one
  have hw : ∀ j, ∃ (w : ℝ → Y → ℍ[ℝ]) (c : Fin m → ℝ), (j = 0 → c = 0) ∧ IsTestField univ w ∧
      IsTestField (curveRegion σ d foot (Z' j)) (spread σ d foot w) ∧ IsConormal he u v σ w ∧
      ∑ i, c i ^ 2 + curveIntegral e σ foot (fun t y => ‖w t y‖ ^ 2) ≤
        K ^ 2 * curveIntegral e σ foot (fun t y => ‖χ j (t, y) • g t y‖ ^ 2) ∧
      ∀ η w' : ℝ → Y → ℍ[ℝ], IsTestField univ η →
        IsTestField (curveRegion σ d foot (Z' j)) (spread σ d foot η) →
        (∀ t y, imQ (v t y) * η t y = η t y * imQ (direction he u y)) → IsTestField univ w' →
        (∀ t y, σ t y = 0 →
          w' t y = curveOperator he u P B σ (normalField he u v σ d foot η) t y) →
        curveIntegral e σ foot (fun t y =>
            ⟪χ j (t, y) • g t y - ∑ i, c i • q i t y, η t y⟫ - ⟪w t y, w' t y⟫) ^ 2 ≤
          δ ^ 2 * curveIntegral e σ foot (fun t y => ‖χ j (t, y) • g t y‖ ^ 2) *
            curveIntegral e σ foot fun t y => ‖η t y‖ ^ 2 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · obtain ⟨w, c, h1, h2, h3, h4, h5⟩ := h₀ _ (hgj 0).1 (hgj 0).2 (hgv' 0)
      refine ⟨w, 0, fun _ => rfl, h1, h2, h3, ?_, ?_⟩
      · simpa using h4
      · simpa using h5
    · obtain ⟨w, c, h⟩ := h₁ _ (hgj 1).1 (hgj 1).2 (hgv' 1)
      exact ⟨w, c, fun h => absurd h one_ne_zero, h⟩
  choose w c hc h1 h2 h3 h4 h5 using hw
  have hwZ (j : Fin 2) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : w j t y ≠ 0) : (t, y) ∈ Z' j :=
    mem_of_isTestField_spread hr (h2 j) h0 hy
  refine ⟨fun t y => ∑ j, w j t y, fun i => ∑ j, c j i, .sum h1, isTestField_spread_sum h2,
    fun t y h0 a b ha hb => ?_, ?_, fun η w' e1 e2 e3 e4 e5 => ?_⟩
  · rw [sum_inner]
    exact Finset.sum_eq_zero fun j _ => h3 j t y h0 a b ha hb
  · have h6 : ∑ i, (∑ j, c j i) ^ 2 = ∑ j, ∑ i, c j i ^ 2 := by
      simp [Fin.sum_univ_two, hc 0 rfl]
    rw [h6, hS.curveIntegral_eq_sum hZ' hd (fun j => (h1 j).isCompactPath) hwZ fun _ _ _ => rfl,
      ← Finset.sum_add_distrib, hg1, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => h4 j
  · obtain ⟨hηj, -, hη1⟩ := hS.parts (fun j => ⟨(hZ' j).1, subset_rfl⟩) hZ' hd hχ hχZ e1 e2
    have hw' (j : Fin 2) : IsTestField univ fun t y => χ j (t, y) • w' t y :=
      ⟨(hχ j).1.smul e4.1, e4.2.1.mono fun p hp => right_ne_zero_of_smul hp, subset_univ _⟩
    have hηZ (j : Fin 2) (t : ℝ) (y : Y) (h0 : σ t y = 0) (hy : (t, y) ∉ Z' j) :
        χ j (t, y) • η t y = 0 := not_imp_comm.1 (mem_of_isTestField_spread hr (hηj j).2 h0) hy
    have h6 (j : Fin 2) := h5 j (fun t y => χ j (t, y) • η t y) (fun t y => χ j (t, y) • w' t y)
      (hηj j).1 (hηj j).2 (fun t y => by rw [mul_smul_comm, e3, smul_mul_assoc]) (hw' j)
      fun t y h0 => by
        rw [e5 t y h0]
        by_cases hp : (t, y) ∈ Z' 0 ∪ Z' 1
        · obtain ⟨k, hk⟩ := mem_union_iff.1 hp
          rw [curveOperator_cutoff hr hS.isNormalSection.contMDiff.continuous
            (isTestField_normalField hn hS.contMDiff e2).1 h0 (hχZ j k _ hk),
            (hχZ j k _ hk).self_of_nhds]
        · rw [curveOperator_eq_zero hr e2 h0 hp, smul_zero, curveOperator_eq_zero hr (hηj j).2 h0
            fun h => hp (mem_union_iff.2 ⟨j, h⟩)]
    rw [curveIntegral_sum hn (fun y => dotProduct_direction_self he u (hS.field_ne_zero y))
      hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hr
      hS.exists_norm_le (f := fun j t y => ⟪χ j (t, y) • g t y - ∑ i, c j i • q i t y,
        χ j (t, y) • η t y⟫ - ⟪w j t y, χ j (t, y) • w' t y⟫)
      (fun j => isCurveFunction_inner_sub (hZ' j).1 ((hZ' j).2.trans interior_subset)
        ((hgj j).1.1.continuous.sub (continuous_finsetSum _ fun i _ =>
          (hq i).1.1.continuous.const_smul (c j i))) (hηj j).1.isCompactPath (h1 j).1.continuous
        (hw' j).isCompactPath fun t y h0 hp =>
          ⟨.inr (hηZ j t y h0 hp), not_imp_comm.1 (hwZ j t y h0) hp⟩) fun t y h0 => ?_,
      hg1, hη1]
    · refine (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => mul_nonneg (sq_nonneg _)
        (hS.curveIntegral_norm_sq_nonneg (hZ j).1 ((hZ j).2.trans (hZ' j).2) (hgj j).1 (hgj j).2))
        (fun j _ => hS.curveIntegral_norm_sq_nonneg (hZ' j).1 (hZ' j).2 (hηj j).1 (hηj j).2)
        fun j _ => h6 j).trans_eq (by rw [← Finset.mul_sum])
    · by_cases hp : (t, y) ∈ Z' 0 ∪ Z' 1
      · obtain hp | hp := hp
        · have h7 := disjoint_left.1 hd hp
          have h8 (i : Fin m) : q i t y = 0 := not_imp_comm.1 ((hq i).2 t y h0) h7
          simp [Fin.sum_univ_two, (hχZ _ 0 _ hp).self_of_nhds, h8, not_imp_comm.1 (hwZ 1 t y h0) h7]
        · have h7 := disjoint_right.1 hd hp
          simp [Fin.sum_univ_two, (hχZ _ 1 _ hp).self_of_nhds, hc 0 rfl,
            not_imp_comm.1 (hwZ 0 t y h0) h7]
      · have h7 (j : Fin 2) : w j t y = 0 :=
          not_imp_comm.1 (hwZ j t y h0) fun h => hp (mem_union_iff.2 ⟨j, h⟩)
        simp [h7, not_imp_comm.1 (mem_of_isTestField_spread hr e2 h0) hp]

end SeibergWitten.VortexSurface
