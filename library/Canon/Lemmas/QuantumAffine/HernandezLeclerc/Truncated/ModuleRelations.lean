/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Membership
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.Truncated.Ordering

/-!
# The relations used by truncations on a module

On a module over the quantum affine algebra the lowering currents satisfy their exchange relation,
as do the raising currents, and currents at two orthogonal nodes commute.  A simple module has a
highest vector with the monomial on top of its q-character.

## Main statements

* `QuantumGroup.QuantumAffine.hasCurrentExchange_loopAction`.
* `QuantumGroup.QuantumAffine.commute_lsmul_x_of_cartan_eq_zero`.
* `QuantumGroup.QuantumAffine.exists_highest_of_hasTopMonomial`.
-/

open Module

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The exchange relation of two currents on a module. -/
theorem lsmul_x_exchange' (s : ℤˣ) (i j : I) (a l : ℤ) :
    let X : I → ℤ → End ℂ V := fun i n => Algebra.lsmul ℂ ℂ V (x C q s i n)
    X i (a + 1) * X j l -
        ((q ^ ((s : ℤ) * ((C.d i : ℤ) * C.cartan i j)) : ℂˣ) : ℂ) • (X j l * X i (a + 1)) =
      ((q ^ ((s : ℤ) * ((C.d i : ℤ) * C.cartan i j)) : ℂˣ) : ℂ) • (X i a * X j (l + 1)) -
        X j (l + 1) * X i a := by
  intro X
  have hrel := congrArg (Algebra.lsmul ℂ ℂ V) (mk_eq_of_rel (C := C) (q := q)
    (u := freeX s i (a + 1) * freeX s j l -
      ((qPow C q i ^ ((s : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (freeX s j l * freeX s i (a + 1)))
    (v := _) (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨s, i, j, a, l, rfl, rfl⟩))
  have hT : qPow C q i ^ ((s : ℤ) * C.cartan i j) = q ^ ((s : ℤ) * ((C.d i : ℤ) * C.cartan i j)) := by
    rw [qPow, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  simp only [map_sub, map_mul, map_smul, hT] at hrel
  exact hrel

/-- Currents of the same sign at orthogonal nodes commute. -/
theorem commute_lsmul_x_of_cartan_eq_zero (s : ℤˣ) {i j : I} (hij : i ≠ j)
    (hC : C.cartan i j = 0) (a b : ℤ) :
    Commute (Algebra.lsmul ℂ ℂ V (x C q s i a)) (Algebra.lsmul ℂ ℂ V (x C q s j b)) := by
  have key : ∀ (m : ℕ) (hm : C.serreExp i j = m) (r : Fin m → ℤ),
      mk C q (freeSerre C q s i j r b) = 0 := by
    rintro m rfl r
    exact (mk_eq_of_rel (C := C) (q := q) (u := freeSerre C q s i j r b) (v := 0)
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
        ⟨s, i, j, r, b, hij, rfl, rfl⟩)).trans (map_zero _)
  have h := key 1 (by simp [CartanDatum.serreExp, hC]) fun _ => a
  simp [freeSerre, Finset.sum_range_succ, qBinomial] at h
  have h' : x C q s j b * x C q s i a = x C q s i a * x C q s j b := by
    simp only [x]
    rw [← sub_eq_zero, sub_eq_add_neg]
    simpa [map_mul] using h
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, h']

/-- The lowering currents of a module satisfy their exchange relation, as do the raising ones. -/
theorem hasCurrentExchange_loopAction (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) :
    (loopAction C q V hc hq).HasCurrentExchange ∧
      (loopAction C q V hc hq).swap.HasCurrentExchange := by
  refine ⟨fun i j a l => ?_, fun i j a l => ?_⟩
  · simpa [loopAction] using lsmul_x_exchange' (C := C) (q := q) (V := V) (-1) i j a l
  · simpa [loopAction, LoopAction.swap, inv_zpow] using
      lsmul_x_exchange' (C := C) (q := q) (V := V) 1 i j a l

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- An element has one monomial on top. -/
theorem eq_of_hasTopMonomial (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {P : QCharacterRing I}
    {m m' : I × ℂˣ →₀ ℤ} (hm : HasTopMonomial C q P m) (hm' : HasTopMonomial C q P m') : m = m' := by
  obtain ⟨z, hz, hmz⟩ := hm'.2 m (by rw [hm.1]; exact one_ne_zero)
  obtain ⟨z', hz', hz''⟩ := hm.2 _ (by rw [hm'.1]; exact one_ne_zero)
  have h0 : z + z' = 0 := by
    rw [hmz] at hz''
    exact left_eq_add.mp (hz''.trans (add_assoc _ z z'))
  have hz0 : z = 0 := by_contra fun hne => (rightNegative_of_mem_lowerCone hC hq hz).add_ne_zero
    (rightNegative_of_mem_lowerCone hC hq hz') hne h0
  rw [hmz, hz0, add_zero]

/-- A simple module has a highest vector for the monomial on top of its q-character. -/
theorem exists_highest_of_hasTopMonomial (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (L : TypeOneModule C q) [IsSimpleModule (QuantumAffine C q) L] {m : I × ℂˣ →₀ ℤ}
    (hm : HasTopMonomial C q (qCharacter C q L) m) :
    ∃ v : L, v ≠ 0 ∧ (∀ i n, x C q 1 i n • v = 0) ∧
      ∀ y, (loopAction C q L L.typeOne.1 (qPow_sub_inv_ne_zero hq)).cartan y v =
        monomialEigen C.d q m y • v := by
  obtain ⟨P, hP, -, v, hv, -⟩ := exists_hasDrinfeldTuple (V := (L : Type)) hC hq L.typeOne
  obtain ⟨μ, hμ, htop⟩ := exists_hasTopMonomial_of_isHighestLWeightVector hC hq L hv
  refine ⟨v, hv.1, hv.2.2.1, fun y => ?_⟩
  rw [eq_of_hasTopMonomial hC hq hm htop]
  exact cartan_eq_of_isHighestLWeightVector L.typeOne.1 (qPow_sub_inv_ne_zero hq) hμ hv y

end QuantumGroup.QuantumAffine
