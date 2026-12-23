/-
The index of evolution equations whose limits have no imaginary eigenvalues.
-/
import Canon.Lemmas.MonopoleFloer.ProjectionIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowBorders
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Signs.EndTerm

/-!
# The index of equations with a gap

The evolution equation of a path of operators is given by a Fredholm operator if no limit of the
path has an imaginary eigenvalue.  Its index only depends on the limits, up to homotopies through
such operators, and a small weight does not change it.

## Main results

* `FurtherProofs.InstantonKnot.index_evolution_eq_of_affine`: limits joined by a line.
* `FurtherProofs.InstantonKnot.isFredholm_evolution_of_hasRates`: weights.
* `FurtherProofs.InstantonKnot.index_evolution_eq_of_crossing`: the number of the eigenvalues that
  cross zero.
-/

open Set Module Filter Topology UniformSpace MeasureTheory
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (RegularOperator SolvableOperator)
open FurtherProofs.MonopoleKnot (adjointableTerms smulRight_mem_adjointableTerms)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- The gap after a weight. -/
theorem HasGap.sub_smul {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
    {η m : ℝ} {B : Completion S →L[ℝ] Completion S} (h : HasGap T η B) (hm : |m| ≤ η) :
    HasGap T 0 (B - m • .id ℝ _) := by
  obtain ⟨Q, Q', hQ, hQ', h⟩ := h
  refine ⟨Q - m • LinearMap.id, Q' - m • LinearMap.id, fun v => ?_, fun v => ?_,
    fun r τ x y hr hxy => ?_⟩
  · simp [hQ, Completion.coe_sub, Completion.coe_smul]
  · simp [hQ', ContinuousLinearMap.adjoint_id, Completion.coe_sub, Completion.coe_smul]
  · obtain rfl : r = 0 := abs_nonpos_iff.1 hr
    refine h m τ x y hm fun v => ?_
    have h1 := hxy v
    simp only [← add_sub_assoc, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Completion.coe_sub, Completion.coe_smul, inner_sub_right, real_inner_smul_right] at h1
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N] [Nonempty N] [MeasurableSpace N] [BorelSpace N] {n : ℕ}
  {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V}
  (hβ : IsParallelSymbol F F β) (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
  (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
  {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {U : S ≃ₗᵢ[ℝ] SmoothSection F}
  {A : End ℝ S} (hβA : ∀ v, (-hβ.operator) (U v) = U (A v))

include hβ hs hcl hβA

section Regular

variable (hA : RegularOperator A)

include hA

/-- The index in a family whose limits have a gap. -/
private theorem index_evolution_eq_of_family {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {B : Z → ℝ →ᵇ Completion S →L[ℝ] Completion S} (hB : Continuous B)
    (h : ∀ z, ∃ B₀ B₁, Tendsto (B z) atBot (𝓝 B₀) ∧ Tendsto (B z) atTop (𝓝 B₁) ∧ HasGap A 0 B₀ ∧
      HasGap A 0 B₁) (z z' : Z) :
    (F.evolution β (weightedTerm U (hasRates_mul 0) (B z))).toLinearMap.index =
      (F.evolution β (weightedTerm U (hasRates_mul 0) (B z'))).toLinearMap.index := by
  have h1 (z : Z) : ContinuousLinearMap.IsFredholm
      (F.evolution β (weightedTerm U (hasRates_mul 0) (B z))) := by
    obtain ⟨B₀, B₁, h0, h1, g₀, g₁⟩ := h z
    exact g₀.isFredholm_evolution hβ hs hcl hβA g₁ hA h0 h1 abs_zero.le
  exact (FloerAnalysis.isFredholm_index_eq_of_preconnected
    (continuous_evolution_weightedTerm F β U hB continuous_const)
      (fun z => ⟨(h1 z).finite_ker, (h1 z).isClosed_range⟩) (h1 z') z).2

variable {B C : ℝ →ᵇ Completion S →L[ℝ] Completion S}
  {B₀ B₁ C₀ C₁ : Completion S →L[ℝ] Completion S}
  (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁))

include hB₀ hB₁

/-- **The index only depends on the limits**, up to lines of operators without imaginary
eigenvalues. -/
theorem index_evolution_eq_of_affine (hC₀ : Tendsto C atBot (𝓝 C₀)) (hC₁ : Tendsto C atTop (𝓝 C₁))
    (h₀ : ∀ l ∈ Icc (0 : ℝ) 1, HasGap A 0 ((1 - l) • B₀ + l • C₀))
    (h₁ : ∀ l ∈ Icc (0 : ℝ) 1, HasGap A 0 ((1 - l) • B₁ + l • C₁)) :
    (F.evolution β (weightedTerm U (hasRates_mul 0) B)).toLinearMap.index =
      (F.evolution β (weightedTerm U (hasRates_mul 0) C)).toLinearMap.index := by
  have hc : Continuous fun l : unitInterval => (1 - (l : ℝ)) • B + (l : ℝ) • C :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have h := index_evolution_eq_of_family hβ hs hcl hβA hA hc (fun l => ⟨_, _,
    (hB₀.const_smul (1 - (l : ℝ))).add (hC₀.const_smul (l : ℝ)),
    (hB₁.const_smul (1 - (l : ℝ))).add (hC₁.const_smul (l : ℝ)), h₀ l l.2, h₁ l l.2⟩) 0 1
  have e0 : (1 - ((0 : unitInterval) : ℝ)) • B + ((0 : unitInterval) : ℝ) • C = B := by
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul ℝ C, add_zero]
  have e1 : (1 - ((1 : unitInterval) : ℝ)) • B + ((1 : unitInterval) : ℝ) • C = C := by
    rw [Set.Icc.coe_one, sub_self, one_smul, zero_smul ℝ B, zero_add]
  rwa [e0, e1] at h

/-- **After a small weight** at minus infinity the operator is Fredholm with the same index. -/
theorem isFredholm_evolution_of_hasRates {η : ℝ} (g₀ : HasGap A η B₀) (g₁ : HasGap A 0 B₁)
    {φ : ℝ → ℝ} (hφ : HasRates φ η 0) (hη : 0 ≤ η) :
    ContinuousLinearMap.IsFredholm (F.evolution β (weightedTerm U hφ B)) ∧
      (F.evolution β (weightedTerm U hφ B)).toLinearMap.index =
        (F.evolution β (weightedTerm U (hasRates_mul 0) B)).toLinearMap.index := by
  let W : ℝ →ᵇ Completion S →L[ℝ] Completion S := ((ContinuousLinearMap.id ℝ ℝ).smulRight
    (ContinuousLinearMap.id ℝ (Completion S))).compLeftContinuousBounded ℝ hφ.rate
  have hW' (t : ℝ) : W t = deriv φ t • ContinuousLinearMap.id ℝ (Completion S) := rfl
  have h0 : termCongr U (.id ℝ _) = .id ℝ _ :=
    ContinuousLinearMap.ext fun x => (completionCongr U).apply_symm_apply x
  have h1 : weightedTerm U hφ B = weightedTerm U (hasRates_mul 0) (B - W) := by
    ext1 t
    rw [weightedTerm_hasRates_mul_apply, weightedTerm_apply, zero_smul, sub_zero,
      BoundedContinuousFunction.sub_apply, hW', map_sub, map_smul, h0]
  have h2 : Tendsto W atBot (𝓝 (η • ContinuousLinearMap.id ℝ (Completion S))) :=
    tendsto_nhds_of_eventually_eq <| hφ.eventuallyEq_deriv_atBot.mono fun t ht => by rw [hW', ht]
  have h3 : Tendsto W atTop (𝓝 0) := tendsto_nhds_of_eventually_eq <|
    hφ.eventuallyEq_deriv_atTop.mono fun t ht => by rw [hW', ht, zero_smul]
  rw [h1]
  have h4 : HasGap A 0 (B₁ - 0) := by rwa [sub_zero]
  refine ⟨(g₀.sub_smul (abs_of_nonneg hη).le).isFredholm_evolution hβ hs hcl hβA h4 hA (hB₀.sub h2)
    (hB₁.sub h3) abs_zero.le, (index_evolution_eq_of_affine hβ hs hcl hβA hA hB₀ hB₁ (hB₀.sub h2)
      (hB₁.sub h3) (fun l hl => ?_) fun l hl => ?_).symm⟩
  · convert g₀.sub_smul (m := l * η) ?_ using 1
    · module
    · rw [abs_of_nonneg (mul_nonneg hl.1 hη)]
      exact mul_le_of_le_one_left hη hl.2
  · convert g₁ using 1
    module

end Regular

variable {hA : SolvableOperator A} (hc : HasSmoothCore hA)

include hc

/-- **The index of an equation with crossing eigenvalues.** -/
theorem index_evolution_eq_of_crossing {Q₀ Q₁ : End ℝ S} (hQ₀ : Q₀ ∈ adjointableTerms hA)
    (hQ₁ : Q₁ ∈ adjointableTerms hA) (hs₀ : Q₀.IsSymmetric) (hs₁ : Q₁.IsSymmetric)
    (h0 : ∀ w, Q₀ w - A w = 0 → w = 0) {k : ℕ} {v : Fin k → S} (hv : Orthonormal ℝ v) {δ : ℝ}
    (hδ : 0 < δ) (hvQ : ∀ i, Q₀ (v i) - A (v i) = -δ • v i)
    (h1 : ∀ l ∈ Icc (0 : ℝ) 1, ∀ w, (1 - l) • Q₁ w +
      l • (Q₀ w + (2 * δ) • ∑ i, ⟪v i, w⟫ • v i) - A w = 0 → w = 0)
    {B : ℝ →ᵇ Completion S →L[ℝ] Completion S} {B₀ B₁ C₀ C₁ : Completion S →L[ℝ] Completion S}
    (hB₀ : Tendsto B atBot (𝓝 B₀)) (hB₁ : Tendsto B atTop (𝓝 B₁)) (hC₀ : ∀ w : S, C₀ w = Q₀ w)
    (hC₁ : ∀ w : S, C₁ w = Q₁ w) (h₀ : ∀ l ∈ Icc (0 : ℝ) 1, HasGap A 0 ((1 - l) • B₀ + l • C₀))
    (h₁ : ∀ l ∈ Icc (0 : ℝ) 1, HasGap A 0 ((1 - l) • B₁ + l • C₁)) :
    (F.evolution β (weightedTerm U (hasRates_mul 0) B)).toLinearMap.index = k := by
  let s : ℝ →ᵇ ℝ := .ofNormedAddCommGroup Real.smoothTransition
    Real.smoothTransition.continuous 1 fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact Real.smoothTransition.le_one t
  let P : End ℝ S := ∑ i, (innerₛₗ ℝ (v i)).smulRight (v i)
  let P' : Completion S →L[ℝ] Completion S :=
    ∑ i, (innerSL ℝ (v i : Completion S)).smulRight (v i : Completion S)
  let W (X : Completion S →L[ℝ] Completion S) : ℝ →ᵇ Completion S →L[ℝ] Completion S :=
    .const ℝ C₀ + ((ContinuousLinearMap.id ℝ ℝ).smulRight X).compLeftContinuousBounded ℝ s
  have hW (X : Completion S →L[ℝ] Completion S) (t : ℝ) : W X t = C₀ + s t • X := rfl
  have hP : P ∈ adjointableTerms hA := sum_mem fun i _ => smulRight_mem_adjointableTerms _ _
  have hPs : P.IsSymmetric := fun x y => by
    simp [P, sum_inner, inner_sum, real_inner_smul_right, real_inner_comm, mul_comm]
  have hP' (w : S) : P' w = (P w : S) := by
    simp only [P, P', sum_apply, LinearMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, LinearMap.smulRight_apply, innerSL_apply_apply,
      innerₛₗ_apply_apply, Completion.inner_coe, ← Completion.coe_smul]
    exact (map_sum (Completion.toComplₗᵢ (𝕜 := ℝ) (E := S)) _ _).symm
  have hW₀ (X : Completion S →L[ℝ] Completion S) : Tendsto (W X) atBot (𝓝 C₀) :=
    tendsto_nhds_of_eventually_eq <| (eventually_le_atBot 0).mono fun t ht => by
      rw [hW, show s t = 0 from Real.smoothTransition.zero_of_nonpos ht, zero_smul, add_zero]
  have hW₁ (X : Completion S →L[ℝ] Completion S) : Tendsto (W X) atTop (𝓝 (C₀ + X)) :=
    tendsto_nhds_of_eventually_eq <| (eventually_ge_atTop 1).mono fun t ht => by
      rw [hW, show s t = 1 from Real.smoothTransition.one_of_one_le ht, one_smul]
  have hgap {Q : End ℝ S} {C : Completion S →L[ℝ] Completion S} (hQ : Q ∈ adjointableTerms hA)
      (hQs : Q.IsSymmetric) (hC : ∀ w : S, C w = Q w) (h : ∀ w, Q w - A w = 0 → w = 0) :
      HasGap A 0 C :=
    hasGap_zero_of_isSymmetric hc hC (fun n => (hQ.choose_spec.1 n).1) hQs h
  rw [index_evolution_eq_of_affine hβ hs hcl hβA hA.toRegularOperator hB₀ hB₁ (hW₀ (C₁ - C₀))
      (hW₁ (C₁ - C₀)) h₀ (by simpa using h₁),
    index_evolution_eq_of_affine hβ hs hcl hβA hA.toRegularOperator (hW₀ (C₁ - C₀))
      (hW₁ (C₁ - C₀)) (hW₀ ((2 * δ) • P')) (hW₁ ((2 * δ) • P')) (fun l hl => ?_) fun l hl => ?_]
  · obtain ⟨Q', hQ, -⟩ := hQ₀
    refine (index_evolution_eq hβ hs hcl hc hβA (Q := Q₀) ⟨(hQ 0).1, 0, fun n _ => (hQ n).1⟩ hs₀
      ((injective_iff_map_eq_zero _).2 fun w hw => h0 w (neg_eq_zero.1 ?_)) hv hδ (fun i => ?_)
        fun t w => ?_).2
    · rwa [neg_sub]
    · rw [LinearMap.sub_apply, ← neg_sub, hvQ, neg_smul, neg_neg]
    · rw [hW, add_apply, smul_apply, smul_apply, hC₀, hP', smul_smul, Completion.coe_add,
        Completion.coe_smul, mul_comm (s t)]
      simp [P, s]
  · rw [← add_smul, sub_add_cancel, one_smul]
    exact hgap hQ₀ hs₀ hC₀ h0
  · refine hgap (Q := (1 - l) • Q₁ + l • (Q₀ + (2 * δ) • P)) ?_ ?_ (fun w => ?_) fun w hw =>
      h1 l hl w ?_
    · exact add_mem (Subalgebra.smul_mem _ hQ₁ _) (Subalgebra.smul_mem _ (add_mem hQ₀
        (Subalgebra.smul_mem _ hP _)) _)
    · exact (hs₁.smul (by simp)).add ((hs₀.add (hPs.smul (by simp))).smul (by simp))
    · simp [hC₀, hC₁, hP', Completion.coe_add, Completion.coe_smul]
    · simpa [P] using hw

end FurtherProofs.InstantonKnot
