/-
The closure of an operator with an elliptic estimate and compact inclusion.
-/
import Canon.Lemmas.FloerAnalysis.CR.SemiFredholm
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension

/-!
# The closure of an elliptic operator on smooth sections

For linear maps `j : S → A` and `g : T → B` into Banach spaces and `D : S → T`, the closure of the
graph `{(j φ, g (D φ))}` is the domain of the closure of `D`.  An estimate of `j φ` by `g (D φ)`
and a weaker norm, with totally bounded graph balls in the weaker norm, makes this closure
semi-Fredholm, and its index is at least that of `D`.

## Main results

* `SeibergWitten.closure_graph_induction`: closed properties pass to the closure of the graph.
* `SeibergWitten.isCompactOperator_of_totallyBounded`: the inclusion in the weaker norm is compact.
* `SeibergWitten.semiFredholm_snd`: the closed operator is semi-Fredholm.
* `SeibergWitten.finrank_ker_le`, `SeibergWitten.finrank_coker_le`: comparison of indices.
-/

open Filter Metric Set Topology Module

noncomputable section

namespace SeibergWitten

variable {S T A A' B : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup T] [Module ℝ T]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  [NormedAddCommGroup A'] [NormedSpace ℝ A'] [CompleteSpace A']
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- The closure of the graph of `(j, g)`. -/
abbrev graphClosure (j : S →ₗ[ℝ] A) (g : S →ₗ[ℝ] B) : Submodule ℝ (A × B) :=
  (LinearMap.range (j.prod g)).topologicalClosure

omit [CompleteSpace A] [CompleteSpace B] in
/-- Elements of the closure of a graph satisfy every closed property of the elements of it. -/
theorem closure_graph_induction (j : S →ₗ[ℝ] A) (g : S →ₗ[ℝ] B) {p : A × B → Prop}
    (hp : IsClosed {q | p q}) (h : ∀ φ, p (j φ, g φ)) {q : A × B} (hq : q ∈ graphClosure j g) :
    p q :=
  closure_minimal (by rintro _ ⟨φ, rfl⟩; exact h φ) hp (show q ∈ closure _ from hq)

/-- The first component of the closure of a graph, included in a weaker space. -/
def weakIncl (j : S →ₗ[ℝ] A) (g : S →ₗ[ℝ] B) (incl : A →L[ℝ] A') : graphClosure j g →L[ℝ] A' :=
  incl.comp ((ContinuousLinearMap.fst ℝ A B).comp (graphClosure j g).subtypeL)

omit [CompleteSpace A] [CompleteSpace B] in
/-- If the graph balls are totally bounded in the weaker norm, the inclusion is compact. -/
theorem isCompactOperator_of_totallyBounded (j : S →ₗ[ℝ] A) (g : S →ₗ[ℝ] B) (incl : A →L[ℝ] A')
    (h : ∀ R : ℝ, TotallyBounded
      ((fun φ => incl (j φ)) '' {φ | ‖incl (j φ)‖ ≤ R ∧ ‖g φ‖ ≤ R})) :
    IsCompactOperator (weakIncl j g incl) := by
  refine (isCompactOperator_iff_isCompact_closure_image_ball
    (weakIncl j g incl).toLinearMap one_pos).2 ?_
  refine TotallyBounded.isCompact_of_isClosed (TotallyBounded.closure ?_) isClosed_closure
  refine (h (max 2 (‖incl‖ * 2))).closure.subset ?_
  rintro _ ⟨q, hq, rfl⟩
  have hq2 : (q : A × B) ∈ ball (0 : A × B) 2 := by
    rw [mem_ball_zero_iff] at hq ⊢
    exact lt_trans hq (by norm_num : (1 : ℝ) < 2)
  have hq' : (q : A × B) ∈ closure (ball (0 : A × B) 2 ∩ LinearMap.range (j.prod g)) :=
    isOpen_ball.inter_closure ⟨hq2, q.2⟩
  refine map_mem_closure (f := fun p : A × B => incl p.1) (by fun_prop) hq' ?_
  rintro _ ⟨hφ, φ, rfl⟩
  rw [mem_ball_zero_iff] at hφ
  have h1 : ‖j φ‖ ≤ 2 := (le_max_left ‖j φ‖ ‖g φ‖).trans hφ.le
  have h2 : ‖g φ‖ ≤ 2 := (le_max_right ‖j φ‖ ‖g φ‖).trans hφ.le
  exact ⟨φ, ⟨((incl.le_opNorm _).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))).trans
    (le_max_right _ _), h2.trans (le_max_left _ _)⟩, rfl⟩

/-- The second component of the closure of a graph, as a map into the closure of the range of
`g`. -/
def closedOperator (j : S →ₗ[ℝ] A) (g : T →ₗ[ℝ] B) (D : S →ₗ[ℝ] T) :
    graphClosure j (g.comp D) →L[ℝ] (LinearMap.range g).topologicalClosure :=
  ((ContinuousLinearMap.snd ℝ A B).comp (graphClosure j (g.comp D)).subtypeL).codRestrict _
    fun q => closure_graph_induction j (g.comp D)
      (p := fun q => q.2 ∈ (LinearMap.range g).topologicalClosure)
      ((Submodule.isClosed_topologicalClosure _).preimage continuous_snd)
      (fun φ => Submodule.le_topologicalClosure _ ⟨D φ, rfl⟩) q.2

/-- An estimate of `j φ` by `g (D φ)` and a weaker norm makes the closed operator semi-Fredholm,
when graph balls are totally bounded in the weaker norm. -/
theorem semiFredholm_snd (j : S →ₗ[ℝ] A) (g : T →ₗ[ℝ] B) (D : S →ₗ[ℝ] T) (incl : A →L[ℝ] A')
    {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (h : ∀ φ, c * ‖j φ‖ ^ 2 ≤ ‖g (D φ)‖ ^ 2 + b * ‖incl (j φ)‖ ^ 2)
    (hcompact : ∀ R : ℝ, TotallyBounded
      ((fun φ => incl (j φ)) '' {φ | ‖incl (j φ)‖ ≤ R ∧ ‖g (D φ)‖ ≤ R})) :
    FiniteDimensional ℝ (closedOperator j g D).ker ∧
      IsClosed ((closedOperator j g D).range : Set (LinearMap.range g).topologicalClosure) := by
  have : CompleteSpace (graphClosure j (g.comp D)) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : CompleteSpace (LinearMap.range g).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  refine FloerAnalysis.semiFredholm_of_norm_le _ (weakIncl j (g.comp D) incl)
    (isCompactOperator_of_totallyBounded j (g.comp D) incl hcompact)
    (C := 1 + (1 + √b) / √c) fun q => ?_
  have hq : c * ‖(q : A × B).1‖ ^ 2 ≤ ‖(q : A × B).2‖ ^ 2 + b * ‖incl (q : A × B).1‖ ^ 2 :=
    closure_graph_induction j (g.comp D)
      (p := fun q => c * ‖q.1‖ ^ 2 ≤ ‖q.2‖ ^ 2 + b * ‖incl q.1‖ ^ 2)
      (isClosed_le (by fun_prop) (by fun_prop)) h q.2
  set x := ‖(q : A × B).1‖
  set y := ‖(q : A × B).2‖
  set z := ‖incl (q : A × B).1‖
  change max x y ≤ (1 + (1 + √b) / √c) * (y + z)
  have hy : 0 ≤ y := norm_nonneg _
  have hz : 0 ≤ z := norm_nonneg _
  have h1 : √c * x ≤ (1 + √b) * (y + z) := by
    have hs := Real.sqrt_le_sqrt hq
    rw [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)] at hs
    refine hs.trans (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩)
    nlinarith [Real.sq_sqrt hb, Real.sqrt_nonneg b, mul_nonneg hy hz,
      mul_nonneg (Real.sqrt_nonneg b) (sq_nonneg (y + z)), mul_nonneg hb (sq_nonneg y),
      mul_nonneg hb (mul_nonneg hy hz)]
  have h2 : x ≤ (1 + √b) / √c * (y + z) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hc)]
    linarith
  have h3 : 0 ≤ (1 + √b) / √c * (y + z) := by positivity
  rw [add_mul, one_mul]
  exact max_le (by linarith) (by linarith)

omit [CompleteSpace A] [CompleteSpace B] in
/-- The kernel of `D` embeds in that of the closed operator. -/
theorem finrank_ker_le (j : S →ₗ[ℝ] A) (g : T →ₗ[ℝ] B) (D : S →ₗ[ℝ] T)
    (hj : Function.Injective j) [FiniteDimensional ℝ (closedOperator j g D).ker] :
    finrank ℝ (LinearMap.ker D) ≤ finrank ℝ (closedOperator j g D).ker := by
  let f₀ : LinearMap.ker D →ₗ[ℝ] graphClosure j (g.comp D) :=
    ((j.prod (g.comp D)).comp (LinearMap.ker D).subtype).codRestrict _ fun φ =>
      Submodule.le_topologicalClosure _ ⟨φ, rfl⟩
  let f : LinearMap.ker D →ₗ[ℝ] (closedOperator j g D).ker :=
    f₀.codRestrict _ fun φ => by
      refine Subtype.ext ?_
      change g (D φ) = 0
      rw [LinearMap.mem_ker.1 φ.2, map_zero]
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun φ ψ h => ?_
  exact Subtype.ext (hj (congrArg
    (fun w : (closedOperator j g D).ker => ((w : graphClosure j (g.comp D)) : A × B).1) h))

omit [CompleteSpace A] [CompleteSpace B] in
/-- The cokernel of `D` maps onto that of the closed operator, if this has closed range. -/
theorem finrank_coker_le (j : S →ₗ[ℝ] A) (g : T →ₗ[ℝ] B) (D : S →ₗ[ℝ] T)
    [Module.Finite ℝ (T ⧸ LinearMap.range D)]
    (h : IsClosed ((closedOperator j g D).range : Set (LinearMap.range g).topologicalClosure)) :
    FiniteDimensional ℝ ((LinearMap.range g).topologicalClosure ⧸ (closedOperator j g D).range) ∧
      finrank ℝ ((LinearMap.range g).topologicalClosure ⧸ (closedOperator j g D).range) ≤
        finrank ℝ (T ⧸ LinearMap.range D) := by
  set R := (closedOperator j g D).range
  let ρ : T →ₗ[ℝ] (LinearMap.range g).topologicalClosure :=
    g.codRestrict _ fun t => Submodule.le_topologicalClosure _ ⟨t, rfl⟩
  let π := R.mkQ.comp ρ
  have hπ : LinearMap.range D ≤ LinearMap.ker π := by
    rintro _ ⟨φ, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero R).2
      ⟨⟨(j φ, g (D φ)), Submodule.le_topologicalClosure _ ⟨φ, rfl⟩⟩, rfl⟩
  let π' := (LinearMap.range D).liftQ π hπ
  have : IsClosed (R : Set (LinearMap.range g).topologicalClosure) := h
  have hdense : DenseRange π := by
    refine (R.mkQ_surjective.denseRange).comp (f := ρ) ?_ continuous_quotient_mk'
    intro w
    rw [closure_subtype]
    refine closure_mono ?_ (show (w : B) ∈ closure _ from w.2)
    rintro _ ⟨t, rfl⟩
    exact ⟨_, ⟨t, rfl⟩, rfl⟩
  have hsurj : Function.Surjective π' := by
    refine LinearMap.range_eq_top.1 (SetLike.coe_injective ?_)
    rw [Submodule.top_coe, ← (LinearMap.range π').closed_of_finiteDimensional.closure_eq]
    refine eq_univ_of_univ_subset (hdense.closure_range.ge.trans (closure_mono ?_))
    rintro _ ⟨t, rfl⟩
    exact ⟨Submodule.Quotient.mk t, rfl⟩
  exact ⟨Module.Finite.of_surjective π' hsurj,
    LinearMap.finrank_le_finrank_of_surjective hsurj⟩

end SeibergWitten
