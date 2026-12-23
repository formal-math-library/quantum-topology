import Canon.Other.Proofs.Manifold.FirstHomology
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic.IntervalCases
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Null-homologous curves

A curve that extends over a simply connected space is null-homologous; a curve with a map to the
circle on which it winds once is not.
-/

noncomputable section

open Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- A curve factoring through a simply connected space is null-homologous. -/
theorem isNullHomologousCurve_of_factor {D : Type*} [TopologicalSpace D] [SimplyConnectedSpace D]
    (i : C(Circle, D)) (f : C(D, X)) : IsNullHomologousCurve (f.comp i) := by
  have h : curveClass i = 1 := Subsingleton.elim _ _
  have h2 : curveClass (f.comp i) = FundamentalGroup.map f (i 1) (curveClass i) := rfl
  have h3 : curveClass (f.comp i) = 1 :=
    (h2.trans (congrArg (FundamentalGroup.map f (i 1)) h)).trans (map_one _)
  show Additive.ofMul (Abelianization.of (curveClass (f.comp i))) = 0
  exact congrArg Additive.ofMul ((congrArg Abelianization.of h3).trans (map_one _))

/-- A continuous map carries a null-homologous curve to a null-homologous curve. -/
theorem IsNullHomologousCurve.comp {Y : Type*} [TopologicalSpace Y]
    {γ : C(Circle, X)} (h : IsNullHomologousCurve γ) (g : C(X, Y)) :
    IsNullHomologousCurve (g.comp γ) := by
  have h1 : Abelianization.map (FundamentalGroup.map g (γ 1))
      (Abelianization.of (curveClass γ)) = 1 := by
    rw [show Abelianization.of (curveClass γ) = 1 from h]
    exact map_one _
  rw [Abelianization.map_of] at h1
  exact h1

theorem monodromy_circlePath :
    (Circle.isCoveringMap_exp.monodromy (FundamentalGroup.fromPath ⟦circlePath⟧)
      ⟨0, by simp⟩ : ℝ) = 2 * Real.pi := by
  show Circle.isCoveringMap_exp.liftPath _ 0 _ 1 = _
  let Γ : C(unitInterval, ℝ) := ⟨fun t => 2 * Real.pi * t, by fun_prop⟩
  rw [← (Circle.isCoveringMap_exp.eq_liftPath_iff' (Γ := Γ) (by simp [circlePath])).2
    ⟨funext fun t => rfl, by simp [Γ]⟩]
  simp [Γ]

/-- A curve that winds once under some map to the circle is not null-homologous. -/
theorem not_isNullHomologousCurve_of_winds_once (γ : C(Circle, X)) (π : C(X, Circle))
    (h : ∀ z, π (γ z) = z) : ¬ IsNullHomologousCurve γ := by
  intro hγ
  have hid : π.comp γ = ContinuousMap.id Circle := ContinuousMap.ext h
  have he : Circle.exp (0 : ℝ) = π (γ 1) := by simp [h]
  let Φ := (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
    (x := π (γ 1)) ⟨0, he⟩).comp (FundamentalGroup.map π (γ 1))
  have h1 : Φ (curveClass γ) = 1 := by
    have h' : (Abelianization.lift Φ) (Abelianization.of (curveClass γ)) = 1 := by
      rw [show Abelianization.of (curveClass γ) = 1 from hγ, map_one]
    simpa using h'
  rw [MonoidHom.comp_apply,
    Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_eq_one_iff] at h1
  have h2 : ∀ (g : C(Circle, Circle)) (hg : g = ContinuousMap.id Circle)
      (he' : Circle.exp (0 : ℝ) = g 1),
      (Circle.isCoveringMap_exp.monodromy
        (FundamentalGroup.map g 1 (FundamentalGroup.fromPath ⟦circlePath⟧))
        ⟨0, he'⟩ : ℝ) = 2 * Real.pi := by
    rintro g rfl he'
    exact monodromy_circlePath
  have h3 := h2 (π.comp γ) hid he
  have h4 : (Circle.isCoveringMap_exp.monodromy
      (FundamentalGroup.map (π.comp γ) 1 (FundamentalGroup.fromPath ⟦circlePath⟧))
      ⟨0, he⟩ : ℝ) = 0 := congrArg Subtype.val h1
  linarith [Real.two_pi_pos, h3.symm.trans h4]

/-- A null-homologous curve becomes liftable to `ℝ` under every map to the circle. -/
theorem exists_lift_of_isNullHomologousCurve {γ : C(Circle, X)} (hγ : IsNullHomologousCurve γ)
    (π : C(X, Circle)) : ∃ l : C(Circle, ℝ), ∀ z, Circle.exp (l z) = π (γ z) := by
  obtain ⟨a, ha⟩ : ∃ a, Circle.exp a = π (γ 1) := ⟨_, Circle.exp_arg _⟩
  let Φ := (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite
    (x := π (γ 1)) ⟨a, ha⟩).comp (FundamentalGroup.map π (γ 1))
  have h1 : Φ (curveClass γ) = 1 := by
    have h' : (Abelianization.lift Φ) (Abelianization.of (curveClass γ)) = 1 := by
      rw [show Abelianization.of (curveClass γ) = 1 from hγ, map_one]
    simpa using h'
  rw [MonoidHom.comp_apply,
    Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite_eq_one_iff] at h1
  let p : C(unitInterval, Circle) := (π.comp γ).comp circlePath.toContinuousMap
  have hp0 : p 0 = Circle.exp a := by simp [p, ha]
  let Γ := Circle.isCoveringMap_exp.liftPath p a hp0
  have hend : Γ 1 = Γ 0 := by
    rw [Circle.isCoveringMap_exp.liftPath_zero p a hp0]
    exact congrArg Subtype.val h1
  let E : C(unitInterval, Circle) := circlePath.toContinuousMap
  have hsurj : Function.Surjective E := fun z => by
    obtain ⟨s, hs⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
    refine ⟨⟨Int.fract (s / (2 * Real.pi)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_⟩
    show Circle.exp (2 * Real.pi * Int.fract (s / (2 * Real.pi))) = z
    rw [← hs, Circle.exp_eq_exp]
    refine ⟨-⌊s / (2 * Real.pi)⌋, ?_⟩
    rw [Int.fract]
    push_cast
    field_simp
    ring
  have hq : IsQuotientMap E := E.continuous.isClosedMap.isQuotientMap E.continuous hsurj
  have hfac : Function.FactorsThrough Γ E := by
    intro s s' e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (e : Circle.exp _ = Circle.exp _)
    have hm' : (s : ℝ) = s' + m := by
      refine mul_left_cancel₀ (Real.two_pi_pos.ne') ?_
      linear_combination hm
    have hs := s.2
    have hs' := s'.2
    have hm1 : (-1 : ℤ) ≤ m := by exact_mod_cast (by linarith [hs.1, hs'.2] : (-1 : ℝ) ≤ m)
    have hm2 : m ≤ 1 := by exact_mod_cast (by linarith [hs.2, hs'.1] : (m : ℝ) ≤ 1)
    interval_cases m
    · rw [show s = 0 from Subtype.ext (by push_cast at hm'; simp only [Set.Icc.coe_zero, Set.Icc.coe_one]; linarith [hs.1, hs'.2]),
        show s' = 1 from Subtype.ext (by push_cast at hm'; simp only [Set.Icc.coe_zero, Set.Icc.coe_one]; linarith [hs.1, hs'.2]), hend]
    · rw [show s = s' from Subtype.ext (by simpa using hm')]
    · rw [show s = 1 from Subtype.ext (by push_cast at hm'; simp only [Set.Icc.coe_zero, Set.Icc.coe_one]; linarith [hs.2, hs'.1]),
        show s' = 0 from Subtype.ext (by push_cast at hm'; simp only [Set.Icc.coe_zero, Set.Icc.coe_one]; linarith [hs.2, hs'.1]), hend]
  refine ⟨hq.lift Γ hfac, fun z => ?_⟩
  obtain ⟨t, rfl⟩ := hsurj z
  rw [show hq.lift Γ hfac (E t) = Γ t from congrArg (fun F => F t) (hq.lift_comp Γ hfac)]
  exact congr_fun (Circle.isCoveringMap_exp.liftPath_lifts p a hp0) t

end Canon
