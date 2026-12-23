/-
The Seiberg–Witten map bounds the index of the Dirac operator when `d⁺` has dense range.
-/
import Canon.Lemmas.Analysis.OddCompactField.Field
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.BoundedZeros
import Canon.Lemmas.Manifold.Diagonalisation.MonopoleMap.FieldMul

/-!
# The index bound from the Seiberg–Witten map

The data are spaces `S`, `T`, `Ω` of smooth spinors and one-forms read as continuous functions on a
compact space, the Dirac operator `D` of a base connection, the operator `d⁺`, the field `B` of
Clifford multiplication, the field `Q` of the quadratic map and the curvature `F₀` of the base
connection.  If the Weitzenböck inequality holds for every connection and `d⁺` has enough range,
the eliminated Seiberg–Witten equation is an odd compact field with bounded zeros, so the
Borsuk–Ulam theorem makes the index of `D` at most zero.

## Main result

* `SeibergWitten.finrank_ker_le_finrank_coker`.
-/

open Filter MeasureTheory Metric Set Topology Module
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace SeibergWitten

attribute [local instance] holderTriple_four fact_one_le_four

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  {E V W U : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {S T Ω : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]
  [AddCommGroup Ω] [Module ℝ Ω]

/-- The classes in `Lp` of continuous functions given linearly. -/
abbrev classes (p : ℝ≥0∞) [Fact (1 ≤ p)] (μ : Measure X) [IsFiniteMeasure μ] {Z R : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [AddCommGroup R] [Module ℝ R]
    (f : R →ₗ[ℝ] C(X, Z)) : R →ₗ[ℝ] Lp Z p μ :=
  (ContinuousMap.toLp p μ ℝ : C(X, Z) →L[ℝ] Lp Z p μ).toLinearMap.comp f

/-- **The index bound of the Seiberg–Witten map.**  Suppose that the product of a one-form and a
spinor is a spinor, that `Q` is nondegenerate on spinors, that the Weitzenböck inequality holds
for every connection, that bounded sets of the graph norm of `D` are totally bounded in `L²`, that
`d⁺` bounds the one-forms, and that `F₀` and the truncated quadratic map are in the closure of the
range of `d⁺`.  Then `D` has index at most zero. -/
theorem finrank_ker_le_finrank_coker (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (ι : S →ₗ[ℝ] C(X, V)) (κ : T →ₗ[ℝ] C(X, W)) (iA : Ω →ₗ[ℝ] C(X, E)) (D : S →ₗ[ℝ] T)
    (dp : Ω →ₗ[ℝ] C(X, U)) (B : C(X, E →L[ℝ] V →L[ℝ] W)) (Q : C(X, V →L[ℝ] V →L[ℝ] U))
    (F₀ : C(X, U)) {c c₀ s C : ℝ} (hι : Function.Injective ι)
    (hmul : ∀ a φ, ∃ t : T, ∀ x, κ t x = B x (iA a x) (ι φ x))
    (hc : 0 < c) (hQ : ∀ φ x, c * ‖ι φ x‖ ^ 4 ≤ ‖Q x (ι φ x) (ι φ x)‖ ^ 2)
    (hc₀ : 0 < c₀)
    (hweitz : ∀ a φ, c₀ * ‖classes 4 μ ι φ‖ ^ 2 +
        ⟪ContinuousMap.toLp 2 μ ℝ F₀ + classes 2 μ dp a,
          fieldMul μ Q (classes 4 μ ι φ) (classes 4 μ ι φ)⟫ ≤
      ‖classes 2 μ κ (D φ) + fieldMul μ B (classes 4 μ iA a) (classes 4 μ ι φ)‖ ^ 2 +
        s * ‖classes 2 μ ι φ‖ ^ 2)
    (hcompact : ∀ R : ℝ, TotallyBounded
      (classes 2 μ ι '' {φ | ‖classes 2 μ ι φ‖ ≤ R ∧ ‖classes 2 μ κ (D φ)‖ ≤ R}))
    (hbound : ∀ a, ‖classes 4 μ iA a‖ ≤ C * ‖classes 2 μ dp a‖)
    (hF₀ : ContinuousMap.toLp 2 μ ℝ F₀ ∈ (LinearMap.range (classes 2 μ dp)).topologicalClosure)
    (hσ : ∀ φ, ContinuousMap.toLp 2 μ ℝ (truncationMap Q (ι φ)) ∈
      (LinearMap.range (classes 2 μ dp)).topologicalClosure)
    [Module.Finite ℝ (T ⧸ LinearMap.range D)] :
    finrank ℝ (LinearMap.ker D) ≤ finrank ℝ (T ⧸ LinearMap.range D) := by
  set j := classes 4 μ ι
  set g := classes 2 μ κ
  have hincl : ∀ φ, lpIncl μ (j φ) = classes 2 μ ι φ := fun φ => lpIncl_toLp μ (ι φ)
  have hcompact' : ∀ R : ℝ, TotallyBounded
      ((fun φ => lpIncl μ (j φ)) '' {φ | ‖lpIncl μ (j φ)‖ ≤ R ∧ ‖g (D φ)‖ ≤ R}) := by
    simpa only [hincl] using hcompact
  have hj : Function.Injective j := (ContinuousMap.toLp_injective (p := 4) μ (𝕜 := ℝ)).comp hι
  -- the estimate for the base connection alone
  have hgraph : ∀ φ, c₀ * ‖j φ‖ ^ 2 ≤
      ‖g (D φ)‖ ^ 2 + (max s 0 + ‖F₀‖ * fieldBound Q) * ‖lpIncl μ (j φ)‖ ^ 2 := by
    intro φ
    have h := hweitz 0 φ
    simp only [map_zero, zero_apply, add_zero] at h
    have habs := neg_le_of_abs_le (abs_inner_fieldMul_le (μ := μ) Q F₀ (ι φ))
    have hmono : s * ‖classes 2 μ ι φ‖ ^ 2 ≤ max s 0 * ‖classes 2 μ ι φ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    change -(‖F₀‖ * fieldBound Q * ‖classes 2 μ ι φ‖ ^ 2) ≤
      ⟪ContinuousMap.toLp 2 μ ℝ F₀, fieldMul μ Q (j φ) (j φ)⟫ at habs
    rw [hincl, add_mul]
    linarith
  obtain ⟨hker, hrange⟩ := semiFredholm_snd j g D (lpIncl μ) hc₀ (by positivity) hgraph hcompact'
  obtain ⟨hcok, hcokle⟩ := finrank_coker_le j g D hrange
  -- the nonlinear part and its bounded zeros
  obtain ⟨N, hNc, hNodd, hNcpt, R, hR⟩ :=
    exists_compact_odd_with_bounded_zeros j g D (lpIncl μ) (classes 4 μ iA) (classes 2 μ dp)
      (fieldMul μ B) (fieldMul μ Q) (truncation Q) (ContinuousMap.toLp 2 μ ℝ F₀)
      (c := c) (c₀ := c₀) (s := s) (v := μ.real univ) hc hc₀
      (lipschitzWith_truncation Q).continuous (truncation_neg Q) (norm_truncation_le Q)
      (fun a φ => by
        obtain ⟨t, ht⟩ := hmul a φ
        refine ⟨t, ?_⟩
        change ContinuousMap.toLp 2 μ ℝ (κ t) =
          fieldMul μ B (ContinuousMap.toLp 4 μ ℝ (iA a)) (ContinuousMap.toLp 4 μ ℝ (ι φ))
        rw [fieldMul_toLp]
        exact congrArg _ (ContinuousMap.ext ht))
      (fun a => by
        let Ba : C(X, V →L[ℝ] W) :=
          ⟨fun x => B x (iA a x), B.continuous.clm_apply (iA a).continuous⟩
        refine ⟨(ContinuousLinearMap.id ℝ (V →L[ℝ] W)).holderL μ ∞ 2 2
          (ContinuousMap.toLp ∞ μ ℝ Ba), fun f => Lp.ext ?_⟩
        filter_upwards [coeFn_fieldMul μ B (ContinuousMap.toLp 4 μ ℝ (iA a)) f,
          (ContinuousLinearMap.id ℝ (V →L[ℝ] W)).coeFn_holder (r := 2)
            (ContinuousMap.toLp ∞ μ ℝ Ba) (lpIncl μ f),
          ContinuousMap.coeFn_toLp (p := ∞) μ (𝕜 := ℝ) Ba,
          ContinuousMap.coeFn_toLp (p := 4) μ (𝕜 := ℝ) (iA a), coeFn_lpIncl μ f] with
          x h₁ h₂ h₃ h₄ h₅
        refine h₁.trans (Eq.trans ?_ h₂.symm)
        rw [h₃, h₄, h₅]
        rfl)
      (fun φ => by
        rw [hincl]
        exact truncation_inner_lower Q hc.le (ι φ) (hQ φ))
      (fun a φ => by rw [hincl]; exact hweitz a φ)
      hcompact' hbound hF₀
      (fun φ => by
        rw [hincl]
        change truncation Q (ContinuousMap.toLp 2 μ ℝ (ι φ)) ∈ _
        rw [truncation_toLp]
        exact hσ φ)
  -- Borsuk–Ulam
  by_contra hlt
  push Not at hlt
  have hidx := hcokle.trans_lt (hlt.trans_le (finrank_ker_le j g D hj))
  have : CompleteSpace (graphClosure j (g.comp D)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace (LinearMap.range g).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨q, hqn, hq⟩ := OddCompactField.exists_norm_eq_and_add_eq_zero (closedOperator j g D)
    hrange hidx hNc hNodd hNcpt (R := max R 0 + 1) (by positivity)
  linarith [hR q hq, le_max_left R 0]

end SeibergWitten
