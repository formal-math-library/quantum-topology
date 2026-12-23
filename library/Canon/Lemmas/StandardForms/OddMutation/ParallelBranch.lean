/-
Tangents of curves that run on a plane diagram.
-/
import Canon.Lemmas.Diagram.BranchMatch
import Canon.Lemmas.Diagram.PlaneCrossings
import Canon.Lemmas.Reidemeister.IncidenceStable
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A curve on a plane diagram is tangent to a branch

A differentiable curve of the plane which runs, near a parameter, on the points of a plane
diagram has there the direction of one of the branches of the diagram through the point.

* `StandardForms.OddMutation.exists_parallel_branch`: the branch tangent to the curve.
* `StandardForms.OddMutation.sameParam_of_parallel`: it is the only one with its direction.
-/

open Set Filter Diagram
open scoped Topology

noncomputable section

namespace StandardForms.OddMutation

/-- Two branches through one point with parallel velocities are one. -/
theorem sameParam_of_parallel {n : ℕ} (D : PlaneDiagram n) {i j : Fin n} {s t : ℝ}
    (h : D i s = D j t) (hd : planeDet (deriv (D i) s) (deriv (D j) t) = 0) :
    SameParam i j s t := by
  by_contra hne
  exact D.planeDet_deriv_ne_zero h hne hd

/-- **A curve on a diagram is tangent to a branch.** -/
theorem exists_parallel_branch {n : ℕ} (D : PlaneDiagram n) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {s : ℝ} (hγ : DifferentiableAt ℝ γ s) (hev : ∀ᶠ u in 𝓝 s, γ u ∈ ⋃ i, range (D i)) :
    ∃ i t, D i t = γ s ∧ planeDet (deriv (D i) t) (deriv γ s) = 0 := by
  by_contra hno
  push Not at hno
  have hT : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have key : ∀ i : Fin n, ∀ t ∈ Icc 0 (2 * Real.pi),
      ∀ᶠ z : ℝ × ℝ in 𝓝 (s, t), γ z.1 = D i z.2 → z.1 = s := by
    intro i t _
    by_cases hit : D i t = γ s
    · have hd : HasFDerivAt (fun z : ℝ × ℝ => γ z.1 - D i z.2)
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv γ s)) -
            (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (D i) t)) (s, t) := by
        refine ((HasFDerivAt.comp (s, t) (g := γ) hγ.hasDerivAt.hasFDerivAt
            (hasFDerivAt_fst (𝕜 := ℝ))).sub
          (HasFDerivAt.comp (s, t) (g := D i)
            ((D.contDiff i).differentiable (by simp) t).hasDerivAt.hasFDerivAt
            (hasFDerivAt_snd (𝕜 := ℝ)))).congr_fderiv ?_
        ext z <;> simp
      have hli := linearIndependent_of_planeDet_ne_zero (hno i t hit)
      set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv γ s) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (D i) t) with hA
      obtain ⟨K, -, hK⟩ := LinearMap.exists_antilipschitzWith A.toLinearMap
        (LinearMap.ker_eq_bot'.2 fun z hz => by
          have h3 : z.1 • deriv γ s - z.2 • deriv (D i) t = 0 := hz
          have h2 := LinearIndependent.pair_iff.1 hli (-z.2) z.1
            (by rw [neg_smul, neg_add_eq_sub]; exact h3)
          exact Prod.ext h2.2 (neg_eq_zero.1 h2.1))
      filter_upwards [eventually_nhdsWithin_iff.1 (hd.eventually_ne (c := (0 : _)) ⟨K, hK⟩)]
        with z hz hzeq
      by_contra hne
      exact hz (fun e => hne (congrArg Prod.fst e)) (sub_eq_zero.2 hzeq)
    · have hc : ContinuousAt (fun z : ℝ × ℝ => γ z.1 - D i z.2) (s, t) :=
        (hγ.continuousAt.comp continuousAt_fst).sub
          ((D.contDiff i).continuous.continuousAt.comp continuousAt_snd)
      exact (hc.eventually_ne (sub_ne_zero.2 (Ne.symm hit))).mono fun z hz e =>
        absurd (sub_eq_zero.2 e) hz
  have hall := eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun u t => γ u = D i t → u = s) (key i)
  obtain ⟨u, ⟨h1, h2⟩, hu⟩ :=
    (((hall.and hev).filter_mono (nhdsWithin_le_nhds (s := {s}ᶜ))).and self_mem_nhdsWithin).exists
  obtain ⟨i, τ, hτ⟩ := mem_iUnion.1 h2
  obtain ⟨τ', hτ', he⟩ := (D.periodic i).exists_mem_Ico₀ hT τ
  exact hu (h1 i τ' ⟨hτ'.1, hτ'.2.le⟩ (by rw [← he, hτ]))

end StandardForms.OddMutation
