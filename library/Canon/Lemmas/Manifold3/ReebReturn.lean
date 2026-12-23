/-
The linearised return map of a closed Reeb orbit does not depend on the parametrisation.
-/
import Canon.Lemmas.Manifold.Integral.CylinderStokes
import Canon.Lemmas.Manifold3.ReebVector

/-!
# The return map of a closed Reeb orbit

The Reeb flow of a contact form preserves the form, so its differentials carry the eigenvectors of
the return map at one point of a closed orbit to those at another.

## Main results

* `Manifold3.Reeb.pullback_flow`: the Reeb flow preserves the form.
* `Manifold3.Reeb.isHyperbolicOrbit_range_iff`: whether a closed orbit is hyperbolic is read off the
  Reeb flow at any point of the orbit.
-/

universe u

open scoped Manifold ContDiff Topology
open Set Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.Reeb

variable {M : Type u} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {φ : ℝ → M → M}

/-- The Reeb flow preserves the form. -/
theorem pullback_flow (hα : Manifold.IsSmoothForm (𝓡 3) α) (hφ : IsReebFlow α φ) (t : ℝ) :
    Manifold.pullback (𝓡 3) (𝓡 3) (φ t) α = α := by
  let Φ : M × ℝ → M := fun p => φ p.2 p.1
  have hΦ : ContMDiff ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) ∞ Φ := hφ.1.comp (contMDiff_snd.prodMk contMDiff_fst)
  set σ := Manifold.pullback ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) Φ α with hσdef
  have hσ : Manifold.IsSmoothForm ((𝓡 3).prod 𝓘(ℝ)) σ := hα.pullback hΦ
  have hR : ∀ x t, IsReebVector α (φ t x)
      (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) Φ (x, t) ((0, 1) : E3 × ℝ)) := fun x t => by
    have hm := mfderiv_prod_eq_add_apply ((hΦ (x, t)).mdifferentiableAt (by simp))
      (v := ((0 : E3), (1 : ℝ)))
    rw [hm.trans ((congrArg (· + _) (map_zero _)).trans (zero_add _))]
    exact (hφ.2.2 x).2 t
  have h1 : ∀ t, Manifold.cylinderInsertion (Manifold.extDeriv ((𝓡 3).prod 𝓘(ℝ)) σ) t = 0 :=
    fun t => by
      funext x
      ext v
      rw [hσdef, Manifold.extDeriv_pullback hα hΦ]
      refine Eq.trans (congrArg (Manifold.extDeriv (𝓡 3) α (φ t x)) (funext fun i => ?_))
        ((hR x t).2 (mfderiv ((𝓡 3).prod 𝓘(ℝ)) (𝓡 3) Φ (x, t) ((v 0, 0) : E3 × ℝ)))
      fin_cases i <;> rfl
  have h2 : ∀ t, Manifold.extDeriv (𝓡 3) (Manifold.cylinderInsertion σ t) = 0 := fun t => by
    have e : Manifold.cylinderInsertion σ t = fun x =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 3) x) (Fin 0) (1 : ℝ) := by
      funext x
      ext v
      refine Eq.trans (congrArg (α (φ t x)) (funext fun i => ?_)) (hR x t).1
      fin_cases i
      rfl
    rw [e]
    exact Manifold.extDeriv_constOfIsEmpty_const 1
  have hslice : ∀ t, Manifold.pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun y : M => (y, t)) σ =
      Manifold.pullback (𝓡 3) (𝓡 3) (φ t) α := fun t =>
    (Manifold.pullback_comp (hΦ.mdifferentiable (by simp))
      ((Manifold.contMDiff_slice t).mdifferentiable (by simp)) α).symm
  funext x
  ext v
  have hd : ∀ s, HasDerivAt (fun s => Manifold.pullback (𝓡 3) (𝓡 3) (φ s) α x v) 0 s := fun s => by
    have h := Manifold.hasDerivAt_slice hσ x (mem_extChartAt_target x) s v
    rw [h1, h2] at h
    exact (h.congr_deriv (add_zero (0 : ℝ))).congr_of_eventuallyEq (.of_forall fun s =>
      ((Manifold.formInChart_self (I := 𝓡 3) x _ v).trans (congrArg
        (fun β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ => β x v) (hslice s))).symm)
  refine (is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv)
    t 0).trans ?_
  rw [show φ 0 = id from funext hφ.2.1, Manifold.pullback_id]

/-- A Reeb trajectory started at another time. -/
theorem isReebTrajectory_shift {γ : ℝ → M} (hγ : IsReebTrajectory α γ) (c : ℝ) :
    IsReebTrajectory α fun t => γ (t + c) := by
  have hd : ∀ t, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => γ (t + c)) t
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ (t + c)).comp (ContinuousLinearMap.id ℝ ℝ)) := fun t =>
    HasMFDerivAt.comp (g := γ) (f := fun t : ℝ => t + c) t (hγ.1 (t + c)).hasMFDerivAt
      ((hasFDerivAt_id t).add_const c).hasMFDerivAt
  refine ⟨fun t => (hd t).mdifferentiableAt, fun t => ?_⟩
  rw [(hd t).mfderiv]
  exact hγ.2 (t + c)

/-- The period of an embedded closed orbit is the least one. -/
theorem period_le {γ : ℝ → M} {T S : ℝ} (hγ : IsReebOrbit α γ T) (hS : 0 < S)
    (hp : Function.Periodic γ S) : T ≤ S := by
  by_contra! hlt
  exact hS.ne (hγ.2.2.2 ⟨le_rfl, hγ.1⟩ ⟨hS.le, hlt⟩ (by rw [← hp 0, zero_add]))

variable [T2Space M]

/-- The Reeb flow carries each point along every trajectory through it. -/
theorem flow_trajectory (hα : IsContactForm o α) (hφ : IsReebFlow α φ) {γ : ℝ → M}
    (hγ : IsReebTrajectory α γ) (s t : ℝ) : φ s (γ t) = γ (s + t) :=
  congrFun (trajectory_eq hα hφ (hφ.2.2 (γ t)) (isReebTrajectory_shift hγ t) (t₀ := 0)
    (by rw [hφ.2.1, zero_add])) s

/-- The differentials of the Reeb flow compose. -/
theorem flowDifferential_add (hα : IsContactForm o α) (hφ : IsReebFlow α φ) (s t : ℝ) (x : M)
    (v : E3) : flowDifferential φ (s + t) x v =
      flowDifferential φ s (φ t x) (flowDifferential φ t x v) := by
  have hd : ∀ t, MDifferentiable (𝓡 3) (𝓡 3) (φ t) := fun t =>
    (hφ.1.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)
  have he : φ (s + t) = φ s ∘ φ t := funext fun y => (flow_trajectory hα hφ (hφ.2.2 y) s t).symm
  unfold flowDifferential
  rw [he]
  exact congrArg (fun L : E3 →L[ℝ] E3 => L v) (mfderiv_comp x (hd s _) (hd t x))

/-- The Reeb flow is a local flow along every trajectory. -/
theorem isReebFlowAlong (hα : IsContactForm o α) (hφ : IsReebFlow α φ) {γ : ℝ → M}
    (hγ : IsReebTrajectory α γ) (T : ℝ) : IsReebFlowAlong α γ T φ :=
  ⟨fun t _ => by rw [flow_trajectory hα hφ hγ, add_zero], 1, univ, one_pos, isOpen_univ, mem_univ _,
    hφ.1.contMDiffOn, fun x _ => ⟨hφ.2.1 x, fun t _ => (hφ.2.2 x).2 t⟩⟩

/-- A local flow along a curve is the Reeb flow near its starting point. -/
theorem eventuallyEq_of_isReebFlowAlong (hα : IsContactForm o α) (hφ : IsReebFlow α φ)
    {ψ : ℝ → M → M} {γ : ℝ → M} {T : ℝ} (hT : 0 < T) (hψ : IsReebFlowAlong α γ T ψ) :
    ψ T =ᶠ[𝓝 (γ 0)] φ T := by
  obtain ⟨-, ε, U, hε, hU, h0, hs, hr⟩ := hψ
  filter_upwards [hU.mem_nhds h0] with x hx
  refine isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) (a := -ε) (b := T + ε)
    (γ := fun t => ψ t x) (γ' := fun t => φ t x) ⟨by linarith, by linarith⟩ (contMDiff_field hα hφ)
    (fun t ht => ?_) ((isMIntegralCurve_field hα (hφ.2.2 x)).isMIntegralCurveOn _)
    ((hr x hx).1.trans (hφ.2.1 x).symm) ⟨by linarith, by linarith⟩
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => ψ s x) t :=
    ((hs.contMDiffAt ((isOpen_Ioo.prod hU).mem_nhds ⟨ht, hx⟩)).comp t
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  rw [← eq_field hα ((hr x hx).2 t ht)]
  refine (hd.hasMFDerivAt.congr_mfderiv ?_).hasMFDerivWithinAt
  exact ContinuousLinearMap.ext_ring (one_smul ℝ _).symm

/-- **The return map.**  A closed orbit is hyperbolic when the return map at the starting point of
a parametrisation has a real eigenvalue other than `1` and `-1` on the plane of the form. -/
theorem isHyperbolicOrbit_range_iff (hα : IsContactForm o α) (hφ : IsReebFlow α φ) {γ : ℝ → M}
    {T : ℝ} (hγ : IsReebOrbit α γ T) :
    IsHyperbolicOrbit α (range γ) ↔ ∃ (v : E3) (r : ℝ), v ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1 ∧
      α (γ 0) (fun _ => v) = 0 ∧ flowDifferential φ T (γ 0) v = r • v := by
  refine ⟨?_, fun ⟨v, r, h⟩ => ⟨γ, T, φ, hγ, rfl, isReebFlowAlong hα hφ hγ.2.1 T, v, r, h⟩⟩
  rintro ⟨δ, S, ψ, hδ, hr, hψ, v, r, hv, hr1, hr2, hker, he⟩
  have hψφ : flowDifferential ψ S (δ 0) = flowDifferential φ S (δ 0) :=
    (eventuallyEq_of_isReebFlowAlong hα hφ hδ.1 hψ).mfderiv_eq
  rw [hψφ] at he
  obtain ⟨c, hc⟩ : δ 0 ∈ range γ := hr ▸ mem_range_self 0
  have hδγ : δ = fun t => γ (t + c) :=
    trajectory_eq hα hφ hδ.2.1 (isReebTrajectory_shift hγ.2.1 c) (t₀ := 0) (by simpa using hc.symm)
  have hST : S = T := by
    refine le_antisymm (period_le hδ hγ.1 fun t => ?_) (period_le hγ hδ.1 fun t => ?_)
    · rw [hδγ]
      show γ (t + T + c) = γ (t + c)
      rw [add_right_comm]
      exact hγ.2.2.1 _
    · have e := hδ.2.2.1 (t - c)
      rw [hδγ] at e
      simpa [sub_add_eq_add_sub, add_sub_cancel_right] using e
  subst hST
  have hback : φ (-c) (γ c) = γ 0 := by rw [flow_trajectory hα hφ hγ.2.1, neg_add_cancel]
  have hturn : φ S (γ c) = γ c := by
    rw [flow_trajectory hα hφ hγ.2.1, add_comm]
    exact hγ.2.2.1 c
  rw [← hc] at hker he
  refine ⟨flowDifferential φ (-c) (γ c) v, r, fun h0 => hv ?_, hr1, hr2, ?_, ?_⟩
  · have h := flowDifferential_add hα hφ c (-c) (γ c) v
    rw [h0, map_zero, add_neg_cancel] at h
    refine Eq.trans ?_ h
    unfold flowDifferential
    rw [show φ 0 = id from funext hφ.2.1]
    exact (congrArg (fun L : E3 →L[ℝ] E3 => L v) mfderiv_id).symm
  · have h := congrArg (fun η => η (γ c) fun _ => v) (pullback_flow hα.1 hφ (-c))
    rw [← hback]
    exact h.trans hker
  · have h1 := flowDifferential_add hα hφ S (-c) (γ c) v
    have h2 := flowDifferential_add hα hφ (-c) S (γ c) v
    rw [hback] at h1
    rw [hturn, he, map_smul] at h2
    rw [← h1, add_comm, h2]

end Manifold3.Reeb
