/-
Real differential forms that are smooth on a subset of a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth

/-!
# Forms smooth on a subset

A form given on the whole manifold is smooth on a subset if, read in the chart at each point of
the subset, it is smooth at the coordinates of that point.  Such forms are closed under linear
combinations, the exterior derivative on open sets, products with functions and pull-backs.

## Main definitions and results

* `Manifold.IsSmoothFormOn I U η`: `η` is smooth at the points of `U`.
* `Manifold.IsSmoothFormOn.extDeriv`, `Manifold.IsSmoothFormOn.pullback`: stability.
* `Manifold.IsSmoothFormOn.fun_smul`: products with functions supported in the subset extend.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {k : ℕ} {U V : Set M}

variable (I) in
/-- The real form `η` is smooth at the points of `U`: read in the chart at each of them it is
smooth at the coordinates of the point. -/
def IsSmoothFormOn (U : Set M) (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) : Prop :=
  ∀ x ∈ U, ContDiffWithinAt ℝ ∞ (formInChartB I x η) (range I) (extChartAt I x x)

variable {η η' : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}

/-- A smooth form is smooth on every set. -/
theorem IsSmoothForm.isSmoothFormOn (h : IsSmoothForm I η) (U : Set M) : IsSmoothFormOn I U η :=
  fun x _ => h.contDiffWithinAt x

/-- A form smooth at every point is smooth. -/
theorem IsSmoothFormOn.isSmoothForm (h : IsSmoothFormOn I univ η) : IsSmoothForm I η :=
  isSmoothForm_of_forall_contDiffWithinAt fun x => h x (mem_univ x)

/-- Restriction to a smaller set. -/
theorem IsSmoothFormOn.mono (h : IsSmoothFormOn I U η) (hVU : V ⊆ U) : IsSmoothFormOn I V η :=
  fun x hx => h x (hVU hx)

/-- The zero form is smooth on every set. -/
theorem isSmoothFormOn_zero :
    IsSmoothFormOn I U (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) := fun x _ => by
  rw [formInChart_zero]
  exact contDiffWithinAt_const

/-- Sums. -/
theorem IsSmoothFormOn.add (h : IsSmoothFormOn I U η) (h' : IsSmoothFormOn I U η') :
    IsSmoothFormOn I U (η + η') := fun x hx => by
  rw [formInChart_add]
  exact (h x hx).add (h' x hx)

/-- Differences. -/
theorem IsSmoothFormOn.sub (h : IsSmoothFormOn I U η) (h' : IsSmoothFormOn I U η') :
    IsSmoothFormOn I U (η - η') := fun x hx => by
  rw [formInChart_sub]
  exact (h x hx).sub (h' x hx)

/-- Multiples by numbers. -/
theorem IsSmoothFormOn.smul (c : ℝ) (h : IsSmoothFormOn I U η) : IsSmoothFormOn I U (c • η) :=
  fun x hx => by
    rw [formInChart_smul]
    exact (h x hx).const_smul c

/-- Finite sums. -/
theorem isSmoothFormOn_sum {ι : Type*} (t : Finset ι)
    {f : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ i ∈ t, IsSmoothFormOn I U (f i)) : IsSmoothFormOn I U (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using isSmoothFormOn_zero
  | insert i t hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i t)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A form agreeing on an open set with one smooth there is smooth there. -/
theorem IsSmoothFormOn.congr (hU : IsOpen U) (h : IsSmoothFormOn I U η)
    (he : ∀ x ∈ U, η' x = η x) : IsSmoothFormOn I U η' := fun x hx => by
  have heq := formInChart_eventuallyEq_of_eventuallyEq (I := I) x (mem_extChartAt_target x)
    (η := η') (η' := η) (by
      rw [extChartAt_to_inv]
      exact eventually_of_mem (hU.mem_nhds hx) he)
  exact (h x hx).congr_of_eventuallyEq heq (heq.self_of_nhdsWithin (mem_range_self _))

/-- The exterior derivative of a form smooth on an open set is smooth there. -/
theorem IsSmoothFormOn.extDeriv (hU : IsOpen U) (h : IsSmoothFormOn I U η) :
    IsSmoothFormOn I U (Manifold.extDeriv I η) :=
  fun _ hx => contDiffWithinAt_formInChart_extDeriv hU h hx

/-- The exterior derivative at a point of a sum. -/
theorem IsSmoothFormOn.extDeriv_add (h : IsSmoothFormOn I U η) (h' : IsSmoothFormOn I U η')
    {x : M} (hx : x ∈ U) :
    Manifold.extDeriv I (η + η') x = Manifold.extDeriv I η x + Manifold.extDeriv I η' x :=
  extDeriv_add_apply ((h x hx).differentiableWithinAt (by simp))
    ((h' x hx).differentiableWithinAt (by simp))

/-- The exterior derivative at a point of a difference. -/
theorem IsSmoothFormOn.extDeriv_sub (h : IsSmoothFormOn I U η) (h' : IsSmoothFormOn I U η')
    {x : M} (hx : x ∈ U) :
    Manifold.extDeriv I (η - η') x = Manifold.extDeriv I η x - Manifold.extDeriv I η' x := by
  have h1 := (h.sub h').extDeriv_add h' hx
  rw [sub_add_cancel] at h1
  exact eq_sub_of_add_eq h1.symm

/-- The exterior derivative at a point of a finite sum. -/
theorem extDeriv_sum_apply {ι : Type*} (t : Finset ι)
    {f : ι → (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (h : ∀ i ∈ t, IsSmoothFormOn I U (f i)) {x : M} (hx : x ∈ U) :
    Manifold.extDeriv I (∑ i ∈ t, f i) x = ∑ i ∈ t, Manifold.extDeriv I (f i) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using congrFun (Manifold.extDeriv_smul (I := I) 0
      (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)) x
  | insert i t hi ih =>
    have h2 := isSmoothFormOn_sum t fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      (h i (Finset.mem_insert_self i t)).extDeriv_add h2 hx,
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

/-- Pull-back along a map smooth near the points of `V` that maps them into `U`. -/
theorem IsSmoothFormOn.pullback {θ : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ} {W : Set N}
    (h : IsSmoothFormOn I' W θ) {f : M → N} (hV : IsOpen V)
    (hf : ∀ x ∈ V, ContMDiffAt I I' ∞ f x) (hVW : MapsTo f V W) :
    IsSmoothFormOn I V (Manifold.pullback I I' f θ) := fun _ hx =>
  contDiffWithinAt_formInChart_pullback (eventually_of_mem (hV.mem_nhds hx) hf) (h _ (hVW hx))

/-- The exterior derivative commutes with pull-back on an open set. -/
theorem IsSmoothFormOn.extDeriv_pullback {θ : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ}
    {W : Set N} (h : IsSmoothFormOn I' W θ) {f : M → N} (hV : IsOpen V)
    (hf : ∀ x ∈ V, ContMDiffAt I I' ∞ f x) (hVW : MapsTo f V W) {x : M} (hx : x ∈ V) :
    Manifold.extDeriv I (Manifold.pullback I I' f θ) x =
      Manifold.pullback I I' f (Manifold.extDeriv I' θ) x :=
  extDeriv_pullback_apply (eventually_of_mem (hV.mem_nhds hx) hf)
    ((h _ (hVW hx)).differentiableWithinAt (by simp))

/-- The product of a form with a smooth function supported in `U` is smooth on `W` if the form is
smooth on `W ∩ U`. -/
theorem IsSmoothFormOn.fun_smul {W : Set M} (h : IsSmoothFormOn I (W ∩ U) η) {ρ : M → ℝ}
    (hρ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ) (hsupp : tsupport ρ ⊆ U) :
    IsSmoothFormOn I W (fun x => ρ x • η x) := by
  intro x hxW
  have hr : ∀ᶠ z in 𝓝[range I] (extChartAt I x x), formInChartB I x (fun y => ρ y • η y) z =
      ρ ((extChartAt I x).symm z) • formInChartB I x η z :=
    Eventually.of_forall fun z => ContinuousAlternatingMap.ext fun v => rfl
  by_cases hx : x ∈ U
  · have h1 : ContDiffWithinAt ℝ ∞ (fun z => ρ ((extChartAt I x).symm z)) (range I)
        (extChartAt I x x) := (contMDiffAt_iff.1 (hρ x)).2
    exact (h1.smul (h x ⟨hxW, hx⟩)).congr_of_eventuallyEq hr
      (hr.self_of_nhdsWithin (mem_range_self _))
  · have hz : ∀ᶠ y in 𝓝 ((extChartAt I x).symm (extChartAt I x x)),
        (fun y => ρ y • η y) y = (0 : (y : M) → TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ) y := by
      rw [extChartAt_to_inv]
      filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h' => hx (hsupp h')] with y hy
      show ρ y • η y = 0
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    have heq := formInChart_eventuallyEq_of_eventuallyEq (I := I) x (mem_extChartAt_target x) hz
    exact (isSmoothFormOn_zero (U := univ) x (mem_univ x)).congr_of_eventuallyEq heq
      (heq.self_of_nhdsWithin (mem_range_self _))

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- Pull-back commutes with differences. -/
theorem pullback_sub (f : M → N) (θ θ' : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] ℝ) :
    Manifold.pullback I I' f (θ - θ') =
      Manifold.pullback I I' f θ - Manifold.pullback I I' f θ' := by
  funext x
  ext v
  rfl

end Manifold
