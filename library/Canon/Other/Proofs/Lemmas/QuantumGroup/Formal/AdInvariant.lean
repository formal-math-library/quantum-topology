import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.LegAdjoint
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.TensorPower
import Canon.Other.Proofs.Lemmas.QuantumInvariant.AdjointPowerGenerators

/-!
# The universal invariant in `U_√ℏ` is fixed by the adjoint action

Modulo every `ℏ ^ N` the universal invariant of a bottom tangle is the image of that of the bead
calculus in the truncation, which is fixed by the adjoint action of the truncation, so the
generators annihilate the universal invariant in the completed tensor power of `U_√ℏ`.

## Main statements

* `Canon.FormalQuantumGroup.isAdjointFixed_rootUniversalInvariant`: the invariance.
-/

open scoped TensorProduct


noncomputable section

namespace Canon.FormalQuantumGroup

section Product

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  {n N : ℕ}

theorem truncPower_prod_inLeg (L : List (Fin n)) (u : PowerSeries (Free I k)) :
    truncPower a d n N (L.map fun l ↦ LegMerge.inLeg l (truncMk a d N u)).prod =
      tensorTruncMk a d n N (L.map fun l ↦ tensorLeg a d l (mk a d u)).prod := by
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ ↦ truncPower_inLeg l u

theorem tensorToRoot_prod_tensorLeg (L : List (Fin n)) (u : FormalQuantumGroup a d) :
    tensorToRoot a d n (L.map fun l ↦ tensorLeg a d l u).prod = legsProduct a d L u := by
  rw [legsProduct, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ ↦ tensorToRoot_tensorLeg l u

end Product

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {n : ℕ}
  (T : BottomTangleDiagram n)

/-- The universal invariant of a bottom tangle in the completed tensor power of `U_√ℏ` is fixed by
the adjoint action. -/
theorem isAdjointFixed_rootUniversalInvariant :
    IsAdjointFixed D.a d (rootUniversalInvariant D d w h T) := by
  have : IsSymmetrisedCartan D.a d :=
    ⟨h.symmetric, fun i ↦ D.a_self i, fun _ _ hij ↦ D.a_nonpos hij⟩
  set X₀ := tensorMk D.a d (universalInvariantSeries D d w h T)
  have hx : rootUniversalInvariant D d w h T = tensorToRoot D.a d n X₀ := rfl
  have h0 : ∀ (N : ℕ) (y : Truncation D.a d N), Coalgebra.counit (R := TruncScalar k N) y = 0 →
      truncPower D.a d n N (LegActions.adjointPowerAct n y
        (Canon.universalInvariant (isRibbonElement_truncRibbon (N := N) h) T)) = 0 :=
          fun N y hy ↦ by
    rw [adjointPowerAct_universalInvariant, hy, map_smul]
    rw [Algebra.smul_def, map_zero, zero_mul]
  have hS : ∀ (N : ℕ) (y : Truncation D.a d N),
      HopfAlgebra.antipode (TruncScalar k N) y = (truncAntipode D.a d N y).unop := fun N y ↦ rfl
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have key : ∀ N, tensorTruncMk D.a d n N (∑ j, (tensorLeg D.a d j (H D.a d i) * X₀ -
        X₀ * tensorLeg D.a d j (H D.a d i))) = tensorTruncMk D.a d n N 0 := fun N ↦ by
      have hy := h0 N (truncSym D.a d N (freeH i)) (truncCounit_freeGen D.a d N i).1
      rw [LegActions.adjointPowerAct_primitive (truncComul_H D.a d N i)
        (truncCounit_freeGen D.a d N i).1, hS, truncAntipode_H] at hy
      simp only [truncSym, AlgHom.comp_apply, map_sum, map_add, map_mul, map_neg,
        truncPower_inLeg, truncPower_universalInvariant] at hy
      simp only [map_zero, map_sum, map_sub, map_mul]
      rw [← hy]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_neg, sub_eq_add_neg]; rfl
    simpa [map_sum, tensorToRoot_tensorLeg, hx] using tensorToRoot_eq_of_forall key
  · have key : ∀ N, tensorTruncMk D.a d n N (∑ j,
        (((List.finRange n).filter (· < j)).map fun l ↦
          tensorLeg D.a d l (kElement D.a d i true)).prod *
        (tensorLeg D.a d j (E D.a d i) * X₀ - tensorLeg D.a d j (kElement D.a d i true) * X₀ *
          tensorLeg D.a d j (kElement D.a d i false * E D.a d i)) *
        (((List.finRange n).filter (· < j)).map fun l ↦
          tensorLeg D.a d l (kElement D.a d i false)).prod) =
        tensorTruncMk D.a d n N 0 := fun N ↦ by
      have hy := h0 N (truncSym D.a d N (freeE i)) (truncCounit_freeGen D.a d N i).2.1
      rw [LegActions.adjointPowerAct_leftSkew (truncComul_E D.a d N i) (truncComul_K D.a d N i i).1
        (truncCounit_freeGen D.a d N i).2.1, hS, hS, truncAntipode_E,
        (truncAntipode_K D.a d N i).1] at hy
      simp only [truncK, truncSym, AlgHom.comp_apply, map_sum, map_add, map_mul, map_neg,
        truncPower_inLeg, truncPower_prod_inLeg, truncPower_universalInvariant] at hy
      simp only [map_zero, map_sum, map_sub, map_mul]
      rw [← hy]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [kElement, E, if_true, Bool.false_eq_true, if_false, mul_neg, sub_eq_add_neg]
        rfl
    simpa [map_sum, tensorToRoot_tensorLeg, tensorToRoot_prod_tensorLeg, hx] using
      tensorToRoot_eq_of_forall key
  · have key : ∀ N, tensorTruncMk D.a d n N (∑ j,
        (((List.finRange n).filter (j < ·)).map fun l ↦
          tensorLeg D.a d l (kElement D.a d i false)).prod *
        (tensorLeg D.a d j (F D.a d i) * X₀ * tensorLeg D.a d j (kElement D.a d i true) -
          X₀ * tensorLeg D.a d j (F D.a d i * kElement D.a d i true)) *
        (((List.finRange n).filter (j < ·)).map fun l ↦
          tensorLeg D.a d l (kElement D.a d i true)).prod) =
        tensorTruncMk D.a d n N 0 := fun N ↦ by
      have hy := h0 N (truncSym D.a d N (freeF i)) (truncCounit_freeGen D.a d N i).2.2
      rw [LegActions.adjointPowerAct_rightSkew (truncComul_F D.a d N i) (truncComul_K D.a d N i i).2
        (truncCounit_K D.a d N i i).2 (truncCounit_freeGen D.a d N i).2.2, hS, hS, truncAntipode_F,
        (truncAntipode_K D.a d N i).2] at hy
      simp only [truncK, truncSym, AlgHom.comp_apply, map_sum, map_add, map_mul, map_neg,
        truncPower_inLeg, truncPower_prod_inLeg, truncPower_universalInvariant] at hy
      simp only [map_zero, map_sum, map_sub, map_mul]
      rw [← hy]
      exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [kElement, F, if_true, Bool.false_eq_true, if_false, mul_neg, sub_eq_add_neg]
        rfl
    simpa [map_sum, tensorToRoot_tensorLeg, tensorToRoot_prod_tensorLeg, hx] using
      tensorToRoot_eq_of_forall key

end Canon.FormalQuantumGroup

end
