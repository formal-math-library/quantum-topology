/-
Wedge products of one-forms on the two factors of the pairs of points of a manifold.
-/
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth
import Canon.Lemmas.Manifold.Propagator.FormsOn

/-!
# Wedge products of one-forms on pairs

For one-forms `α`, `β` on a manifold `M`, `crossWedge α β` is `pr₁*α ∧ pr₂*β` on `M × M`.  It is
smooth where both are and closed where both are closed; the exchange of the points carries it to
`-crossWedge β α`.

## Main definitions and results

* `Manifold.crossWedge`, `Manifold.crossWedge_apply`.
* `Manifold.IsSmoothFormOn.wedgeOne`, `Manifold.IsSmoothFormOn.extDeriv_wedgeOne_eq_zero`.
* `Manifold.IsSmoothFormOn.crossWedge`, `Manifold.extDeriv_crossWedge`,
  `Manifold.crossWedge_swap`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section Wedge

variable [IsManifold I ∞ M] {k : ℕ} {U : Set M}
  {α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The wedge of a one-form and a form smooth on a set is smooth there. -/
theorem IsSmoothFormOn.wedgeOne {β : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hα : IsSmoothFormOn I U α) (hβ : IsSmoothFormOn I U β) :
    IsSmoothFormOn I U (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) α β) := fun x hx => by
  refine ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ).contDiff.comp_contDiffWithinAt
    (((wedgeOneCurried (E := E) (k := k) (ContinuousLinearMap.mul ℝ ℝ)).contDiff
      |>.comp_contDiffWithinAt (hα x hx)).clm_apply (hβ x hx))).congr (fun z _ => ?_) ?_ <;>
  · rw [formInChart_wedgeOne, wedgeOneAt_eq_alternatizeUncurryFin]
    rfl

/-- The wedge of two one-forms is closed where both are. -/
theorem IsSmoothFormOn.extDeriv_wedgeOne_eq_zero
    {β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsSmoothFormOn I U α) (hβ : IsSmoothFormOn I U β) {x : M} (hx : x ∈ U)
    (hdα : Manifold.extDeriv I α x = 0) (hdβ : Manifold.extDeriv I β x = 0) :
    Manifold.extDeriv I (Manifold.wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) α β) x = 0 := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = ![v 0, v 1, v 2] from funext fun i => by fin_cases i <;> rfl,
    extDeriv_wedgeOne_apply_one_at _ ((hα x hx).differentiableWithinAt (by simp))
      ((hβ x hx).differentiableWithinAt (by simp)), hdα, hdβ]
  simp

end Wedge

/-- The form `pr₁*α ∧ pr₂*β` on the pairs of points. -/
def crossWedge (α β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    (p : M × M) → TangentSpace (I.prod I) p [⋀^Fin 2]→L[ℝ] ℝ :=
  wedgeOne (I.prod I) (ContinuousLinearMap.mul ℝ ℝ) (pullback (I.prod I) I Prod.fst α)
    (pullback (I.prod I) I Prod.snd β)

/-- A one-form on the one vector of a list. -/
theorem apply_pullback_singleton {N : Type*} [TopologicalSpace N] {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' N] (f : N → M)
    (α : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (z : N) (u : TangentSpace J z) :
    pullback J I f α z ![u] = α (f z) ![mfderiv J I f z u] := by
  rw [pullback_apply]
  exact congrArg (α (f z)) (funext fun j => by fin_cases j; rfl)

variable {α α' β β' : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The values of the form. -/
theorem crossWedge_apply (p : M × M) (v : Fin 2 → TangentSpace (I.prod I) p) :
    crossWedge α β p v = α p.1 ![(show E × E from v 0).1] * β p.2 ![(show E × E from v 1).2] -
      α p.1 ![(show E × E from v 1).1] * β p.2 ![(show E × E from v 0).2] := by
  refine ((congrArg (crossWedge α β p) (show v = ![v 0, v 1] from
    funext fun i => by fin_cases i <;> rfl)).trans (wedgeOne_apply_one _ _ _ p _ _)).trans ?_
  simp only [apply_pullback_singleton, mfderiv_fst, mfderiv_snd]
  rfl

/-- The values of the form on pairs of vectors. -/
theorem crossWedge_apply_pair (x y : M) (a b a' b' : E) :
    crossWedge α β (x, y) ![(a, b), (a', b')] = α x ![a] * β y ![b'] - α x ![a'] * β y ![b] :=
  crossWedge_apply (x, y) _

/-- **The exchange of the points.** -/
theorem crossWedge_swap (α β : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) :
    pullback (I.prod I) (I.prod I) Prod.swap (crossWedge α β) = -crossWedge β α := by
  funext p
  refine ContinuousAlternatingMap.ext fun v => ?_
  show _ = -(crossWedge β α p v)
  rw [pullback_apply]
  refine Eq.trans ?_ (congrArg Neg.neg (crossWedge_apply p v)).symm
  refine (crossWedge_apply p.swap _).trans ?_
  have h : mfderiv (I.prod I) (I.prod I) (Prod.swap : M × M → M × M) p =
      (ContinuousLinearMap.snd ℝ E E).prod (ContinuousLinearMap.fst ℝ E E) :=
    ((hasMFDerivAt_snd (I := I) (I' := I) p).prodMk
      (hasMFDerivAt_fst (I := I) (I' := I) p)).mfderiv
  rw [h]
  show α p.2 ![(v 0).2] * β p.1 ![(v 1).1] - α p.2 ![(v 1).2] * β p.1 ![(v 0).1] =
    -(β p.1 ![(v 0).1] * α p.2 ![(v 1).2] - β p.1 ![(v 1).1] * α p.2 ![(v 0).2])
  ring

variable [IsManifold I ∞ M] {U V : Set M}

/-- **The form is smooth** where both factors are. -/
theorem IsSmoothFormOn.crossWedge (hU : IsOpen U) (hV : IsOpen V) (hα : IsSmoothFormOn I U α)
    (hβ : IsSmoothFormOn I V β) :
    IsSmoothFormOn (I.prod I) (U ×ˢ V) (Manifold.crossWedge α β) :=
  (hα.pullback (hU.prod hV) (fun _ _ => contMDiffAt_fst) fun _ hp => hp.1).wedgeOne
    (hβ.pullback (hU.prod hV) (fun _ _ => contMDiffAt_snd) fun _ hp => hp.2)

/-- **The form is closed** where both factors are. -/
theorem extDeriv_crossWedge (hU : IsOpen U) (hV : IsOpen V) (hα : IsSmoothFormOn I U α)
    (hβ : IsSmoothFormOn I V β) {p : M × M} (hp : p ∈ U ×ˢ V)
    (hdα : Manifold.extDeriv I α p.1 = 0) (hdβ : Manifold.extDeriv I β p.2 = 0) :
    Manifold.extDeriv (I.prod I) (Manifold.crossWedge α β) p = 0 := by
  refine (hα.pullback (hU.prod hV) (fun _ _ => contMDiffAt_fst) fun _ hq => hq.1)
    |>.extDeriv_wedgeOne_eq_zero
      (hβ.pullback (hU.prod hV) (fun _ _ => contMDiffAt_snd) fun _ hq => hq.2) hp ?_ ?_
  · rw [hα.extDeriv_pullback (hU.prod hV) (fun _ _ => contMDiffAt_fst) (fun _ hq => hq.1) hp]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hdα]
    rfl
  · rw [hβ.extDeriv_pullback (hU.prod hV) (fun _ _ => contMDiffAt_snd) (fun _ hq => hq.2) hp]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, hdβ]
    rfl

end Manifold

end
