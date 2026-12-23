/-
Primitives of the difference of the forms of two spaces of residual fields on one complex.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.Homotopy
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.PairSum

/-!
# Two spaces of residual fields on one complex

Two spaces of residual fields with the same coordinates, degrees and differential, whose forms of
every cycle are cohomologous, have forms differing by `d a + a D` on the side of the `A`-fields and
by the same with the transposed differential on the side of the `B`-fields.

## Main definitions

* `QuantisationTheory.BVBFV.IsSameComplex`: the hypothesis.

## Main results

* `QuantisationTheory.BVBFV.exists_primitivesA`, `QuantisationTheory.BVBFV.exists_primitivesB`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module Manifold BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} (W W' : ResidualSpace P)

/-- The spaces have, along `e`, one complex and cohomologous forms of cycles. -/
structure IsSameComplex (e : W.Res ≃ W'.Res) : Prop where
  /-- The form degrees agree. -/
  deg_eq : ∀ r, W'.deg (e r) = W.deg r
  /-- The differentials agree. -/
  differential_eq : ∀ r s, W'.differential (e r) (e s) = W.differential r s
  /-- Closed combinations of the forms of the `A`-fields with equal coefficients are
  cohomologous. -/
  class_eq : ∀ (q : ℕ) (a : W.Res → ℝ) (β' β : P.closedA q), IsHomogeneous W q a →
    (∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β'.1.1 x w = ∑ r, a r * wedgeValue [⟨W'.deg (e r), (W'.chi (e r)).1 x⟩] w ∧
      β.1.1 x w = ∑ r, a r * wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] w) →
    P.classA q β = P.classA q β'

/-- The forms of a coordinate vector of the `A`-fields. -/
theorem coe_formA_single (q : ℕ) (r : W.Res) :
    (formA W q (Pi.single r 1)).1 = degreeCast q (W.chi r).1 := by
  rw [formA_single]
  by_cases hr : W.deg r = q
  · subst hr
    rw [degreeCast_self, chiTerm, dif_pos rfl]
  · rw [degreeCast_of_ne hr, chiTerm, dif_neg hr]
    rfl

/-- The forms of a coordinate vector of the `B`-fields. -/
theorem coe_formB_single (q : ℕ) (r : W.Res) :
    (formB W q (Pi.single r 1)).1 = degreeCast q (W.chiDual r).1 := by
  rw [formB_single]
  by_cases hr : n + 1 - W.deg r = q
  · subst hr
    rw [degreeCast_self, chiDualTerm, dif_pos rfl]
  · rw [degreeCast_of_ne hr, chiDualTerm, dif_neg hr]
    rfl

/-- The value of the derivative of a family. -/
theorem familyDeriv_apply {s : Set P.N} (hs : IsClopen s)
    (η : ∀ q, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q) {p q : ℕ} (h : q - 1 = p) :
    (familyDeriv hs η q).1 = degreeCast q (Manifold.extDeriv (𝓡∂ (n + 1)) (η p).1) := by
  subst h
  cases q with
  | zero => exact (degreeCast_of_ne (show 0 - 1 + 1 ≠ 0 by omega) _).symm
  | succ q => exact (degreeCast_self _).symm

/-- A component of a family, read in its degree. -/
theorem degreeCast_component {s : Set P.N}
    (η : ∀ q, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q) {p q : ℕ} (h : p = q) :
    degreeCast q (η p).1 = (η q).1 := by
  subst h
  exact degreeCast_self _

/-- Coefficient vectors moved to the coordinates of the second space. -/
abbrev moveCoordinates {W W' : ResidualSpace P} (e : W.Res ≃ W'.Res) :
    (W.Res → ℝ) →ₗ[ℝ] W'.Res → ℝ :=
  LinearMap.funLeft ℝ ℝ e.symm

/-- A coordinate vector moves to one. -/
theorem moveCoordinates_single (e : W.Res ≃ W'.Res) (r : W.Res) :
    moveCoordinates e (Pi.single r 1) = Pi.single (e r) 1 :=
  funext fun t => by simp [moveCoordinates, LinearMap.funLeft, Pi.single_apply, Equiv.symm_apply_eq]

variable {W W'} {e : W.Res ≃ W'.Res} (h : IsSameComplex W W' e)

include h in
/-- Moving commutes with the differential. -/
theorem differentialA_moveCoordinates (v : W.Res → ℝ) :
    differentialA W' (moveCoordinates e v) = moveCoordinates e (differentialA W v) :=
  funext fun t => by
  obtain ⟨s, rfl⟩ := e.surjective t
  show _ = differentialA W v (e.symm (e s))
  rw [e.symm_apply_apply, differentialA_apply, differentialA_apply, ← e.sum_comp]
  exact Finset.sum_congr rfl fun r _ => by
    simp [moveCoordinates, LinearMap.funLeft, h.differential_eq]

include h in
/-- Moving commutes with the differential of the dual forms. -/
theorem differentialBSigned_moveCoordinates (v : W.Res → ℝ) :
    differentialBSigned W' (moveCoordinates e v) =
      moveCoordinates e (differentialBSigned W v) := funext fun t => by
  obtain ⟨s, rfl⟩ := e.surjective t
  show _ = differentialBSigned W v (e.symm (e s))
  rw [e.symm_apply_apply, differentialBSigned_apply, differentialBSigned_apply,
    differentialB_apply, differentialB_apply, ← e.sum_comp, h.deg_eq]
  exact congrArg _ (Finset.sum_congr rfl fun r _ => by
    simp [moveCoordinates, LinearMap.funLeft, h.differential_eq])

include h in
/-- The difference of the two forms of a cycle of the `A`-fields is exact. -/
theorem formA_sub_mem_range (z : W.Res → ℝ) (hz : differentialA W z = 0) :
    LinearMap.pi (formA W') (moveCoordinates e z) - LinearMap.pi (formA W) z ∈
      LinearMap.range (familyDeriv P.isClopen_aPart) := by
  have hclosed : ∀ (U : ResidualSpace P) (u : U.Res → ℝ), differentialA U u = 0 → ∀ q,
      relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q (formA U q u) = 0 :=
    fun U u hu q => by
      have e₁ := congrArg Subtype.val (congrFun (familyDeriv_formA U u) (q + 1))
      rw [hu, map_zero] at e₁
      exact e₁
  have hex : ∀ q, (formA W' q (moveCoordinates e z) - formA W q z).1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q := fun q => by
    have hc := h.class_eq q (fun r => if W.deg r = q then z r else 0)
      ⟨formA W' q (moveCoordinates e z), LinearMap.mem_ker.2 (hclosed W' _
        (by rw [differentialA_moveCoordinates h, hz, map_zero]) q)⟩
      ⟨formA W q z, LinearMap.mem_ker.2 (hclosed W z hz q)⟩ (fun r hr => if_neg hr)
      fun x w => ⟨?_, ?_⟩
    · have h' := (Submodule.Quotient.eq _).1 hc.symm
      exact h'
    · refine (formA_apply W' q _ x w).trans ((e.sum_comp _).symm.trans ?_)
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : W.deg r = q
      · simp [hr, moveCoordinates, LinearMap.funLeft]
      · have h0 := fun c : ℝ => mul_eq_zero_of_right c
          (wedgeValue_singleton_of_ne (show W'.deg (e r) ≠ q by rwa [h.deg_eq])
            ((W'.chi (e r)).1 x) w)
        exact (h0 _).trans (h0 _).symm
    · show (formA W q z).1 x w = _
      rw [← formA_filter, formA_apply]
  have hν : ∀ q, ∃ ν : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart q,
      Manifold.extDeriv (𝓡∂ (n + 1)) ν.1 =
        (formA W' (q + 1) (moveCoordinates e z) - formA W (q + 1) z).1 := fun q => hex (q + 1)
  choose ν hνd using hν
  refine ⟨ν, funext fun q => Subtype.ext ?_⟩
  cases q with
  | zero => exact ((Submodule.mem_bot ℝ).1 (hex 0)).symm
  | succ q => exact hνd q

include h in
/-- **Primitives of the difference on the side of the `A`-fields.** -/
theorem exists_primitivesA : ∃ a : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart
      (W.deg r - 1), ∀ r, degreeCast (W.deg r) (W'.chi (e r)).1 =
      (W.chi r).1 + degreeCast (W.deg r) (Manifold.extDeriv (𝓡∂ (n + 1)) (a r).1) +
        ∑ s, W.differential r s • degreeCast (W.deg r) (a s).1 := by
  obtain ⟨A, hA⟩ := exists_homotopy (differentialA W) (familyDeriv P.isClopen_aPart)
    (LinearMap.pi (formA W') ∘ₗ moveCoordinates e - LinearMap.pi (formA W))
    (differentialA_differentialA W)
    (fun v => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, familyDeriv_formA,
        differentialA_moveCoordinates h])
    (formA_sub_mem_range h)
  refine ⟨fun r => A (Pi.single r 1) (W.deg r - 1), fun r => ?_⟩
  have e₁ := congrArg Subtype.val (congrFun (hA (Pi.single r 1)) (W.deg r))
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.pi_apply, Pi.sub_apply,
    Pi.add_apply, moveCoordinates_single, differentialA_single, Submodule.coe_sub,
    Submodule.coe_add, coe_formA_single, degreeCast_self] at e₁
  rw [familyDeriv_apply _ _ rfl] at e₁
  refine (sub_eq_iff_eq_add'.1 e₁).trans ((add_assoc _ _ _).symm.trans ?_)
  refine congrArg₂ (· + ·) rfl ?_
  conv_lhs => rw [pi_eq_sum_univ' (W.differential r)]
  rw [map_sum, Finset.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, Pi.smul_apply, SetLike.val_smul]
  by_cases hD : W.differential r s = 0
  · rw [hD, zero_smul, zero_smul]
  · have hs : W.deg s = W.deg r + 1 := not_imp_comm.1 (W.differential_eq_zero r s) hD
    exact congrArg _ (degreeCast_component (A (Pi.single s 1))
      (show W.deg s - 1 = W.deg r by omega)).symm

include h in
/-- Closed combinations of the dual forms with equal coefficients are cohomologous. -/
theorem classB_eq_of_isSameComplex (q : ℕ) (b : W.Res → ℝ) (β' β : P.closedB q)
    (hval : ∀ x (w : Fin q → EuclideanSpace ℝ (Fin (n + 1))),
      β'.1.1 x w = ∑ r, b r * wedgeValue [⟨n + 1 - W'.deg (e r), (W'.chiDual (e r)).1 x⟩] w ∧
      β.1.1 x w = ∑ r, b r * wedgeValue [⟨n + 1 - W.deg r, (W.chiDual r).1 x⟩] w) :
    P.classB q β = P.classB q β' := by
  have hM : ∀ (a : W'.Res → ℝ) r, (∑ t, a t * if e r = t then (1 : ℝ) else 0) = a (e r) :=
    fun a r => by simp
  refine classB_eq_of_classA_eq (W := W) (W' := W')
    (fun _ t r => if e r = t then 1 else 0) (fun t r hr => if_neg fun he => hr ?_)
    (fun t t' => ?_) (fun t s => ?_) (fun q a γ' γ ha hv => ?_) q (fun t => b (e.symm t)) β' β
    fun x w => ⟨?_, ?_⟩
  · rw [← he, h.deg_eq]
  · rw [← e.symm.sum_comp]
    simp [eq_comm]
  · rw [← e.symm.sum_comp,
      ← e.sum_comp fun u => W'.differential t u * if e s = u then (1 : ℝ) else 0]
    obtain ⟨r, rfl⟩ := e.surjective t
    simp [h.differential_eq]
  · refine h.class_eq q (fun r => a (e r)) γ' γ (fun r hr => ha _ (by rwa [h.deg_eq]))
      fun x w => ⟨?_, ?_⟩
    · exact (hv x w).1.trans (e.sum_comp _).symm
    · exact (hv x w).2.trans (Finset.sum_congr rfl fun r _ => by rw [hM a r])
  · refine ((hval x w).1).trans ?_
    rw [← e.sum_comp fun t => b (e.symm t) * wedgeValue [⟨n + 1 - W'.deg t, (W'.chiDual t).1 x⟩] w]
    exact Finset.sum_congr rfl fun r _ => by rw [e.symm_apply_apply]
  · refine ((hval x w).2).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [hM (fun t => b (e.symm t)) r, e.symm_apply_apply]

include h in
/-- The difference of the two forms of a cycle of the `B`-fields is exact. -/
theorem formB_sub_mem_range (z : W.Res → ℝ) (hz : differentialBSigned W z = 0) :
    LinearMap.pi (formB W') (moveCoordinates e z) - LinearMap.pi (formB W) z ∈
      LinearMap.range (familyDeriv (isClopen_bPart_boundary P)) := by
  have hclosed : ∀ (U : ResidualSpace P) (u : U.Res → ℝ), differentialBSigned U u = 0 → ∀ q,
      relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q (formB U q u) = 0 :=
    fun U u hu q => by
      have e₁ := congrArg Subtype.val (congrFun (familyDeriv_formB U u) (q + 1))
      rw [hu, map_zero] at e₁
      exact e₁
  have hex : ∀ q, (formB W' q (moveCoordinates e z) - formB W q z).1 ∈
      relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q := fun q => by
    have hc := classB_eq_of_isSameComplex h q z
      ⟨formB W' q (moveCoordinates e z), LinearMap.mem_ker.2 (hclosed W' _
        (by rw [differentialBSigned_moveCoordinates h, hz, map_zero]) q)⟩
      ⟨formB W q z, LinearMap.mem_ker.2 (hclosed W z hz q)⟩
      fun x w => ⟨?_, formB_apply W q z x w⟩
    · have h' := (Submodule.Quotient.eq _).1 hc.symm
      exact h'
    · refine (formB_apply W' q _ x w).trans ((e.sum_comp _).symm.trans ?_)
      exact Finset.sum_congr rfl fun r _ => by simp [moveCoordinates, LinearMap.funLeft]
  have hν : ∀ q, ∃ ν : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q,
      Manifold.extDeriv (𝓡∂ (n + 1)) ν.1 =
        (formB W' (q + 1) (moveCoordinates e z) - formB W (q + 1) z).1 := fun q => hex (q + 1)
  choose ν hνd using hν
  refine ⟨ν, funext fun q => Subtype.ext ?_⟩
  cases q with
  | zero => exact ((Submodule.mem_bot ℝ).1 (hex 0)).symm
  | succ q => exact hνd q

include h in
/-- **Primitives of the difference on the side of the `B`-fields.** -/
theorem exists_primitivesB : ∃ b : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart
      (n - W.deg r), ∀ s, degreeCast (n + 1 - W.deg s) (W'.chiDual (e s)).1 =
      (W.chiDual s).1 + degreeCast (n + 1 - W.deg s) (Manifold.extDeriv (𝓡∂ (n + 1)) (b s).1) +
        ∑ r, ((-1 : ℝ) ^ (n + 1 + W.deg r) * W.differential r s) •
          degreeCast (n + 1 - W.deg s) (b r).1 := by
  obtain ⟨A, hA⟩ := exists_homotopy (differentialBSigned W)
    (familyDeriv (isClopen_bPart_boundary P))
    (LinearMap.pi (formB W') ∘ₗ moveCoordinates e - LinearMap.pi (formB W))
    (differentialBSigned_differentialBSigned W)
    (fun v => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, familyDeriv_formB,
        differentialBSigned_moveCoordinates h])
    (formB_sub_mem_range h)
  refine ⟨fun r => A (Pi.single r 1) (n - W.deg r), fun s => ?_⟩
  have e₁ := congrArg Subtype.val (congrFun (hA (Pi.single s 1)) (n + 1 - W.deg s))
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.pi_apply, Pi.sub_apply,
    Pi.add_apply, moveCoordinates_single, Submodule.coe_sub, Submodule.coe_add, coe_formB_single,
    degreeCast_self] at e₁
  have hs := W.deg_le s
  rw [familyDeriv_apply _ _ (show n + 1 - W.deg s - 1 = n - W.deg s by omega)] at e₁
  refine (sub_eq_iff_eq_add'.1 e₁).trans ((add_assoc _ _ _).symm.trans ?_)
  refine congrArg₂ (· + ·) rfl ?_
  conv_lhs => rw [pi_eq_sum_univ' (differentialBSigned W (Pi.single s 1))]
  rw [map_sum, Finset.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, Pi.smul_apply, SetLike.val_smul,
    show differentialBSigned W (Pi.single s 1) r = (-1 : ℝ) ^ (n + 1 + W.deg r) *
      W.differential r s by simp [differentialBSigned_apply, differentialB_apply, Pi.single_apply]]
  by_cases hD : W.differential r s = 0
  · rw [hD, mul_zero, zero_smul, zero_smul]
  · have hr : W.deg s = W.deg r + 1 := not_imp_comm.1 (W.differential_eq_zero r s) hD
    exact congrArg _ (degreeCast_component (A (Pi.single r 1))
      (show n - W.deg r = n + 1 - W.deg s by omega)).symm

end QuantisationTheory.BVBFV

end
