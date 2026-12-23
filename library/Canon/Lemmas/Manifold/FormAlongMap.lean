/-
The values of a smooth form on smooth vector fields along a map.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Mathlib.Analysis.Normed.Module.Alternating.Curry

/-!
# Forms on vector fields along maps

The value of a smooth differential form on smooth vector fields along a map into the manifold is a
smooth function.

## Main results

* `Manifold.contDiffAt_form_apply`: the value of a form is smooth in the form and the vectors.
* `Manifold.IsSmoothForm.contMDiffAt_along`: the values on smooth vector fields along a map.
-/

open scoped ContDiff Manifold

namespace Manifold

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- The value of a form is smooth in the form and the vectors. -/
theorem contDiffAt_form_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ∞ω}
    {k : ℕ} {F : X → E [⋀^Fin k]→L[ℝ] V} {v : X → Fin k → E} {x : X} (hF : ContDiffAt ℝ n F x)
    (hv : ∀ i, ContDiffAt ℝ n (fun y => v y i) x) : ContDiffAt ℝ n (fun y => F y (v y)) x := by
  induction k with
  | zero =>
    have h := (ContinuousAlternatingMap.apply ℝ E V (0 : Fin 0 → E)).contDiff (n := n)
    exact (h.contDiffAt.comp x hF).congr_of_eventuallyEq
      (.of_forall fun y => congrArg (F y) (Subsingleton.elim _ _))
  | succ k ih =>
    have h : ContDiff ℝ n (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := V)
      (n := k)) := ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E [⋀^Fin (k + 1)]→L[ℝ] V)
        (F := E →L[ℝ] E [⋀^Fin k]→L[ℝ] V) ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
    exact (ih ((h.contDiffAt.comp x hF).clm_apply (hv 0)) fun i => hv i.succ).congr_of_eventuallyEq
      (.of_forall fun y => congrArg (F y) (Matrix.cons_head_tail (v y)).symm)

variable {H M : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' X : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace X] [ChartedSpace H' X] {k : ℕ} {f : X → M}
  {v : X → Fin k → E} {x₀ : X}

/-- The value of a smooth form on smooth vector fields along a map is smooth. -/
theorem IsSmoothForm.contMDiffAt_along {η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V}
    (hη : IsSmoothForm I η) (hf : ContMDiffAt I' I ∞ f x₀)
    (hv : ∀ i, ContMDiffAt I' I.tangent ∞ (fun x => (⟨f x, v x i⟩ : TangentBundle I M)) x₀) :
    ContMDiffAt I' 𝓘(ℝ, V) ∞ (fun x => η (f x) (v x)) x₀ := by
  have h1 := (hη (f x₀)).contDiffAt (extChartAt_target_mem_nhds (I := I) (f x₀))
  let w (x : X) (i : Fin k) : E := tangentCoordChange I (f x) (f x₀) (f x) (v x i)
  have h2 : ContDiffAt ℝ ∞ (fun p : E × (Fin k → E) => formInChartB I (f x₀) η p.1 p.2)
      (extChartAt I (f x₀) (f x₀), w x₀) :=
    contDiffAt_form_apply h1.fst' fun i => (contDiff_apply ℝ E i).contDiffAt.snd'
  have h3 : ContMDiffAt I' 𝓘(ℝ, Fin k → E) ∞ w x₀ :=
    contMDiffAt_pi_space.2 fun i => (Bundle.contMDiffAt_totalSpace.1 (hv i)).2
  refine (h2.contMDiffAt.comp x₀ (f := fun x => (extChartAt I (f x₀) (f x), w x))
    (((contMDiffAt_extChartAt (I := I) (n := ∞) (x := f x₀)).comp x₀ hf).prodMk_space
      h3)).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt (extChartAt_source_mem_nhds (I := I) (f x₀))] with x hx
  have h4 (u : E) : tangentCoordChange I (f x₀) (f x) (f x)
      (tangentCoordChange I (f x) (f x₀) (f x) u) = u :=
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hx⟩, mem_extChartAt_source _⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source _))
  refine Eq.trans ?_ (congrArg (fun y : M => η y fun i =>
    tangentCoordChange I (f x₀) y y (w x i)) ((extChartAt I (f x₀)).left_inv hx).symm)
  exact congrArg (η (f x)) (funext fun i => (h4 (v x i)).symm)

end Manifold
