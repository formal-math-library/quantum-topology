import Canon.Other.Proofs.Lemmas.FiniteGauge.DoublePrism
import Canon.Other.Proofs.Lemmas.FiniteGauge.StateSpace
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Existence
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# The transgression lines over a closed surface

Over a closed oriented surface any two choices are joined by a transition factor of modulus one
which does not depend on the joining chain and composes, so the transgression line of a bundle is a
line with an absolute value, preserved by isomorphisms.
-/

noncomputable section

open scoped Manifold

namespace Canon.FiniteGauge.PrincipalBundle

variable {G : Type} [Group G] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) 1 Y]
  {o : ManifoldOrientation (𝓡 2) Y} {f : CircleCochain G 3} {P : PrincipalBundle G Y}

/-- Transition factors compose. -/
theorem transitionFactor_add (hf : IsCircleCocycle f) (t t' t'' : P.LineChoice 2 o)
    (a : singularChains Y 3) {a' : singularChains Y 3}
    (h : t''.cycle = t'.cycle + singularBoundary Y 2 a') :
    P.transitionFactor f t t'' (a + a') =
      P.transitionFactor f t' t'' a' * P.transitionFactor f t t' a := by
  have h1 := P.pullbackEval_sub hf t.isLabelling t'.isLabelling a'
  have hc : singularBoundary Y 2 a' = t''.cycle - t'.cycle := by rw [h, add_sub_cancel_left]
  rw [hc, map_sub] at h1
  have h2 := P.labellingPrism_add hf t.isLabelling t'.isLabelling t''.isLabelling
    t''.isFundamentalCycle.isSingularCycle
  simp only [transitionFactor, ← Circle.coe_mul, ← toMul_add]
  refine congrArg (fun z : Additive Circle ↦ ((Additive.toMul z : Circle) : ℂ)) ?_
  rw [map_add]
  linear_combination (norm := abel) -h1 - h2

/-- Transition factors have modulus one. -/
theorem norm_transitionFactor (t t' : P.LineChoice 2 o) (a : singularChains Y 3) :
    ‖P.transitionFactor f t t' a‖ = 1 :=
  Circle.norm_coe _

variable [T2Space Y] [CompactSpace Y]

omit [IsManifold (𝓡 2) 1 Y] in
/-- On a surface a three-cycle bounds, so a cocycle pulls back to zero on it. -/
theorem pullbackEval_eq_zero_of_cycle (hf : IsCircleCocycle f) {ψ : P.TotalSpace → G}
    (hψ : P.IsLabelling ψ) {z : singularChains Y 3} (hz : singularBoundary Y 2 z = 0) :
    P.pullbackEval f ψ z = 0 := by
  obtain ⟨b, rfl⟩ := IsNullAway.exists_eq_boundary (z := z)
    (isTopExact_univ (M := Y) (n := 2) two_ne_zero 3 z (by omega)
      (by rw [isCycleAway_succ, hz]; exact zero_mem _) fun e ↦ absurd e (by omega))
  rw [P.pullbackEval_boundary f hψ, hf]
  have h0 : P.pullbackEval (0 : CircleCochain G 4) ψ = 0 :=
    singularChains_addHom_ext fun σ ↦ by
      simp [PrincipalBundle.pullbackEval, PrincipalBundle.pullbackCochain]
  rw [h0, AddMonoidHom.zero_apply]

/-- The transition factor does not depend on the joining chain. -/
theorem transitionFactor_eq_of_chain (hf : IsCircleCocycle f) (t t' : P.LineChoice 2 o)
    {a a' : singularChains Y 3} (h : singularBoundary Y 2 a = singularBoundary Y 2 a') :
    P.transitionFactor f t t' a = P.transitionFactor f t t' a' := by
  have h0 := pullbackEval_eq_zero_of_cycle hf t.isLabelling (z := a - a')
    (by rw [map_sub, h, sub_self])
  rw [map_sub, sub_eq_zero] at h0
  rw [transitionFactor, transitionFactor, h0]

/-- Any two choices are joined by a chain. -/
theorem exists_joining_chain (t t' : P.LineChoice 2 o) :
    ∃ a, t'.cycle = t.cycle + singularBoundary Y 2 a :=
  IsFundamentalCycle.exists_eq_add_boundary (m := 1) t.isFundamentalCycle t'.isFundamentalCycle

/-- There is a choice. -/
theorem nonempty_lineChoice (P : PrincipalBundle G Y) (o : ManifoldOrientation (𝓡 2) Y) :
    Nonempty (P.LineChoice 2 o) := by
  obtain ⟨c, hc⟩ := exists_isFundamentalCycle (m := 1) o
  obtain ⟨ψ, hψ⟩ := P.exists_isLabelling
  exact ⟨⟨ψ, hψ, c, hc⟩⟩

/-- Elements of a line are determined by one value. -/
theorem transgressionLine_ext {s s' : (P.transgressionLine o f).1} (t : P.LineChoice 2 o)
    (h : s.1 t = s'.1 t) : s = s' := by
  refine Subtype.ext (funext fun t' ↦ ?_)
  obtain ⟨a, ha⟩ := exists_joining_chain t t'
  rw [s.2 t t' a ha, s'.2 t t' a ha, h]

/-- The absolute value of an element of a line does not depend on the choice. -/
theorem norm_apply_eq (s : (P.transgressionLine o f).1) (t t' : P.LineChoice 2 o) :
    ‖s.1 t‖ = ‖s.1 t'‖ := by
  obtain ⟨a, ha⟩ := exists_joining_chain t t'
  rw [s.2 t t' a ha, norm_mul, norm_transitionFactor, one_mul]

/-- Every choice gives an element with value one there. -/
theorem exists_apply_eq_one (hf : IsCircleCocycle f) (t : P.LineChoice 2 o) :
    ∃ s : (P.transgressionLine o f).1, s.1 t = 1 := by
  have a := fun t' ↦ exists_joining_chain t t'
  choose a ha using a
  have h1 : P.transitionFactor f t t (a t) = 1 := by
    have h := transitionFactor_add hf t t t (a t) (ha t)
    have h' : singularBoundary Y 2 (a t + a t) = singularBoundary Y 2 (a t) := by
      rw [map_add, add_eq_left.mp (ha t).symm, add_zero]
    rw [transitionFactor_eq_of_chain hf t t h'] at h
    have h0 : P.transitionFactor f t t (a t) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_transitionFactor]
      exact one_ne_zero
    exact (mul_eq_left₀ h0).mp h.symm
  refine ⟨⟨fun t' ↦ P.transitionFactor f t t' (a t'), fun t₁ t₂ b hb ↦ ?_⟩, h1⟩
  rw [← transitionFactor_add hf t t₁ t₂ (a t₁) hb]
  refine transitionFactor_eq_of_chain hf t t₂ (add_left_cancel (a := t.cycle) ?_)
  rw [← ha t₂, map_add, ← add_assoc, ← ha t₁, ← hb]

/-- The transgression line is a line. -/
theorem finrank_transgressionLine (hf : IsCircleCocycle f) (P : PrincipalBundle G Y)
    (o : ManifoldOrientation (𝓡 2) Y) : Module.finrank ℂ ((P.transgressionLine o f).1) = 1 := by
  obtain ⟨t⟩ := nonempty_lineChoice P o
  obtain ⟨v, hv⟩ := exists_apply_eq_one (f := f) hf t
  refine finrank_eq_one v (fun e ↦ ?_) fun w ↦ ⟨w.1 t, transgressionLine_ext t ?_⟩
  · rw [e] at hv
    exact zero_ne_one hv
  · simp [hv]

/-- Maps of lines preserve absolute values. -/
theorem Iso.norm_lineMap_apply {Q : PrincipalBundle G Y} (φ : P.Iso Q)
    (s : (P.transgressionLine o f).1) (t : P.LineChoice 2 o) (t' : Q.LineChoice 2 o) :
    ‖(φ.lineMap o f s).1 t'‖ = ‖s.1 t‖ := by
  rw [φ.lineMap_apply, norm_apply_eq s (t'.comap φ) t]

end Canon.FiniteGauge.PrincipalBundle

end
