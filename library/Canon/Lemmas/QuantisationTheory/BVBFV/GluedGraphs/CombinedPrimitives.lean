/-
Combinations of forms with the classes of those of a space differ from its combinations exactly.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.RepresentativeFlow.ComplexForms
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Products
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Existence
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Space
import Canon.Lemmas.FieldTheoryResults.BV.PropagatorFacts

/-!
# Primitives of the change of combined forms

Let forms on the complex of a space give every cycle of coefficients a form of the class that the
representatives of the space give it.  Along a reduction to coordinates with zero differential the
rows are cycles, so the combinations of such forms differ from the representatives of the reduced
space by differentials of forms with the same conditions: the changes that a smooth change of
forms takes.

## Main definitions

* `QuantisationTheory.BVBFV.HasClassesOf`: forms giving cycles the classes of the space.

## Main results

* `QuantisationTheory.BVBFV.HasClassesOf.exists_primitives_reduced`

This file contains lemmas and auxiliary definitions only.
-/

open Set
open scoped Manifold ContDiff Classical
open Manifold FieldTheoryResults.BV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- A closed form of class zero on the side of the `A`-fields is the differential of a form one
degree below, read in its degree. -/
theorem exists_degreeCast_primitiveA {p : ℕ} (δ : P.closedA p) (h : P.classA p δ = 0) :
    ∃ a : formsA P (p - 1), degreeCast p (Manifold.extDeriv (𝓡∂ (n + 1)) a.1) = δ.1.1 := by
  cases p with
  | zero =>
    refine ⟨0, funext fun x => ContinuousAlternatingMap.ext fun w => ?_⟩
    rw [closedA_eq_zero δ h]
    exact (degreeCast_apply _ x w).trans (wedgeValue_singleton_of_ne (by omega) _ w)
  | succ q =>
    obtain ⟨a, ha⟩ := exists_primitiveA δ h
    exact ⟨a, (degreeCast_self _).trans ha⟩

/-- The same on the side of the `B`-fields. -/
theorem exists_degreeCast_primitiveB {p q : ℕ} (hq : q = p - 1) (δ : P.closedB p)
    (h : P.classB p δ = 0) :
    ∃ b : formsB P q, degreeCast p (Manifold.extDeriv (𝓡∂ (n + 1)) b.1) = δ.1.1 := by
  subst hq
  cases p with
  | zero =>
    refine ⟨0, funext fun x => ContinuousAlternatingMap.ext fun w => ?_⟩
    rw [closedB_eq_zero rfl δ h]
    exact (degreeCast_apply _ x w).trans (wedgeValue_singleton_of_ne (by omega) _ w)
  | succ q =>
    obtain ⟨b, hb⟩ := exists_primitiveB (q' := q) rfl δ h
    exact ⟨b, (degreeCast_self _).trans hb⟩

/-- **Forms with the classes of a space**: closed combinations with the same cycle of coefficients
have one class. -/
structure HasClassesOf (U : ResidualSpace P)
    (chi0 : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ)
    (chiDual0 : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - U.deg r)]→L[ℝ] ℝ) :
    Prop where
  /-- On the side of the `A`-fields. -/
  classA_eq : ∀ (q : ℕ) (v : U.Res → ℝ) (β β' : P.closedA q), IsHomogeneous U q v →
    differentialA U v = 0 →
    (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β.1.1 x w = ∑ r, v r * wedgeValue [⟨U.deg r, (U.chi r).1 x⟩] w ∧
      β'.1.1 x w = ∑ r, v r * wedgeValue [⟨U.deg r, chi0 r x⟩] w) →
    P.classA q β = P.classA q β'
  /-- On the side of the `B`-fields. -/
  classB_eq : ∀ (q : ℕ) (v : U.Res → ℝ) (β β' : P.closedB q),
    (∀ r, n + 1 - U.deg r ≠ q → v r = 0) → differentialB U v = 0 →
    (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β.1.1 x w = ∑ r, v r * wedgeValue [⟨n + 1 - U.deg r, (U.chiDual r).1 x⟩] w ∧
      β'.1.1 x w = ∑ r, v r * wedgeValue [⟨n + 1 - U.deg r, chiDual0 r x⟩] w) →
    P.classB q β = P.classB q β'

variable {U W' : ResidualSpace P} {M : Bool → W'.Res → U.Res → ℝ} {K : U.Res → U.Res → ℝ}

/-- A combination of forms of one degree has the values of their wedge values. -/
theorem sum_dite_eq_wedgeValue {R : Type} [Fintype R] {d : R → ℕ} {q : ℕ} (v : R → ℝ)
    (hv : ∀ r, d r ≠ q → v r = 0) (A : ∀ r, EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin (d r)]→L[ℝ] ℝ)
    (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    (∑ r, if h : d r = q then v r * A r (w ∘ Fin.cast h) else 0) =
      ∑ r, v r * wedgeValue [⟨d r, A r⟩] w := by
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h : d r = q
  · rw [dif_pos h]
    subst h
    exact congrArg (v r * ·) (wedgeValue_singleton_apply (A r) w).symm
  · rw [dif_neg h, hv r h, zero_mul]

/-- **The combinations differ from the representatives of the reduced space by differentials.** -/
theorem HasClassesOf.exists_primitives_reduced
    {chi0 : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (U.deg r)]→L[ℝ] ℝ}
    {chiDual0 : ∀ r, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - U.deg r)]→L[ℝ] ℝ}
    (hcls : HasClassesOf U chi0 chiDual0) (hM : IsResidualReduction U W' M)
    (hK : IsReducedKernel U W' M K) (hzero : ∀ r s, W'.differential r s = 0)
    {η : P.PairForm n}
    {χ : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (W'.deg t)]→L[ℝ] ℝ}
    {χ' : ∀ t, (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - W'.deg t)]→L[ℝ] ℝ}
    (hcomb : IsComplexForms (reducedSpace hM hK) η χ χ')
    (hχ : ∀ t x (v : Fin (W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ t x v = ∑ r, if h : U.deg r = W'.deg t then
        M true t r * chi0 r x (v ∘ Fin.cast h) else 0)
    (hχ' : ∀ t x (v : Fin (n + 1 - W'.deg t) → EuclideanSpace ℝ (Fin (n + 1))),
      χ' t x v = ∑ r, if h : U.deg r = W'.deg t then
        M false t r * chiDual0 r x (v ∘ Fin.cast (by rw [h])) else 0) :
    ∃ (a : PrimitivesA (reducedSpace hM hK)) (b : PrimitivesB (reducedSpace hM hK)),
      (∀ t, χ t = ((reducedSpace hM hK).chi t + changeFormA a t).1) ∧
      ∀ t, χ' t = ((reducedSpace hM hK).chiDual t + changeFormB b t).1 := by
  set V := reducedSpace hM hK
  have hrowA : ∀ t, differentialA U (M true t) = 0 := fun t => by
    rw [differentialA_image_single hM]
    simp [hzero]
  have hrowB : ∀ t, differentialB U (M false t) = 0 := fun t => by
    rw [differentialB_image_single hM]
    exact funext fun r => Finset.sum_eq_zero fun u _ => by rw [hzero, zero_mul]
  have hdB : ∀ t r, n + 1 - U.deg r ≠ n + 1 - W'.deg t → M false t r = 0 :=
    fun t r hr => hM.1 false t r fun e => hr (by rw [e])
  have hA : ∀ t, ∃ a : formsA P (V.deg t - 1),
      degreeCast (V.deg t) (Manifold.extDeriv (𝓡∂ (n + 1)) a.1) = χ t - (V.chi t).1 := fun t => by
    let β : P.closedA (V.deg t) := ⟨V.chi t, LinearMap.mem_ker.2 <| funext fun x =>
      ContinuousAlternatingMap.ext fun w => (V.extDeriv_chi t x w).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (hzero t u) _)⟩
    let β' : P.closedA (V.deg t) := ⟨⟨χ t, hcomb.chi_mem t⟩, LinearMap.mem_ker.2 <| funext fun x =>
      ContinuousAlternatingMap.ext fun w => (hcomb.extDeriv_chi t x w).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (hzero t u) _)⟩
    have hc := hcls.classA_eq _ (M true t) β β' (hM.1 true t) (hrowA t) fun x w =>
      ⟨formA_apply U _ (M true t) x w,
        (hχ t x w).trans (sum_dite_eq_wedgeValue _ (hM.1 true t) (fun r => chi0 r x) w)⟩
    exact exists_degreeCast_primitiveA (β' - β) (by rw [map_sub, hc, sub_self])
  have hB : ∀ t, ∃ b : formsB P (n - V.deg t),
      degreeCast (n + 1 - V.deg t) (Manifold.extDeriv (𝓡∂ (n + 1)) b.1) =
        χ' t - (V.chiDual t).1 := fun t => by
    let β : P.closedB (n + 1 - V.deg t) := ⟨V.chiDual t, LinearMap.mem_ker.2 <| funext fun x =>
      ContinuousAlternatingMap.ext fun w => (V.extDeriv_chiDual t x w).trans
        (Finset.sum_eq_zero fun u _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ (hzero u t)) _)⟩
    let β' : P.closedB (n + 1 - V.deg t) := ⟨⟨χ' t, hcomb.chiDual_mem t⟩,
      LinearMap.mem_ker.2 <| funext fun x => ContinuousAlternatingMap.ext fun w =>
        (hcomb.extDeriv_chiDual t x w).trans (Finset.sum_eq_zero fun u _ =>
          mul_eq_zero_of_left (mul_eq_zero_of_right _ (hzero u t)) _)⟩
    have hc := hcls.classB_eq _ (M false t) β β' (hdB t) (hrowB t) fun x w =>
      ⟨formB_apply U _ (M false t) x w, (hχ' t x w).trans <| Eq.trans
        (Finset.sum_congr rfl fun r _ => by
          by_cases h : U.deg r = W'.deg t
          · rw [dif_pos h, dif_pos (show n + 1 - U.deg r = n + 1 - W'.deg t by rw [h])]
            rfl
          · rw [dif_neg h]
            split <;> simp [hM.1 false t r h])
        (sum_dite_eq_wedgeValue _ (hdB t) (fun r => chiDual0 r x) w)⟩
    exact exists_degreeCast_primitiveB (by omega) (β' - β) (by rw [map_sub, hc, sub_self])
  choose a ha using hA
  choose b hb using hB
  refine ⟨a, b, fun t => ?_, fun t => ?_⟩
  · have e : (changeFormA (W := V) a t).1 = χ t - (V.chi t).1 := by
      rw [← ha t]
      refine add_eq_left.2 (Finset.sum_eq_zero fun u _ => ?_)
      rw [hzero, zero_smul]
    exact (eq_add_of_sub_eq' e.symm).trans rfl
  · have e : (changeFormB (W := V) b t).1 = χ' t - (V.chiDual t).1 := by
      rw [← hb t]
      refine add_eq_left.2 (Finset.sum_eq_zero fun u _ => ?_)
      rw [hzero, mul_zero, zero_smul]
    exact (eq_add_of_sub_eq' e.symm).trans rfl

end QuantisationTheory.BVBFV

end
