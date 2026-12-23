/-
The weight spaces of a finite-dimensional representation of `U_h(sl₂)`.
-/
import Canon.Lemmas.SharedLemmasB.TwinsHadicSlTwo
import Canon.Lemmas.QuantumSl2.UhRibbon.Scalar
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Weight spaces of a representation of `U_h(sl₂)`

Let `e`, `f`, `h` be operators on a free module `V` of finite rank over `ℚ⟦X⟧` that satisfy the
relations of the generators of `U_h(sl₂)`.  We show that `V` is the direct sum of its weight spaces
`V_l = {x | h x = l x}`, `l` an integer, and that only finitely many of them are nonzero.  The
operators `e` and `f` move the weight by `2` and `-2`, and `e f - f e` acts on `V_l` by the quantum
integer `[l]`.

## Main results

* `ComparisonTheorems.RepresentationRing.isInternal_weightSpace`: the weight decomposition.
* `ComparisonTheorems.RepresentationRing.e_f_apply`: the commutator of `e` and `f` on a weight space.
-/

open PowerSeries QuantumSl2 QuantumSl2.CartanSeries QuantumSl2.UhRibbon SharedLemmasB.HadicSlTwo

noncomputable section

namespace ComparisonTheorems.RepresentationRing

/-- The quantum integer `[c]` of a nonzero number `c` is a unit of `ℚ⟦X⟧`. -/
theorem isUnit_quantumScalar {c : ℚ} (hc : c ≠ 0) : IsUnit (quantumScalar c) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_quantumScalar]
  exact hc.isUnit

variable {V : Type*} [AddCommGroup V] [Module ℚ⟦X⟧ V]

/-- The weight space `V_l` of an operator `h`: the vectors on which `h` acts by the integer `l`. -/
def weightSpace (h : Module.End ℚ⟦X⟧ V) (l : ℤ) : Submodule ℚ⟦X⟧ V :=
  h.eigenspace (l : ℚ⟦X⟧)

/-- A vector has weight `l` when `h` acts on it by `l`. -/
theorem mem_weightSpace {h : Module.End ℚ⟦X⟧ V} {l : ℤ} {x : V} :
    x ∈ weightSpace h l ↔ h x = (l : ℚ⟦X⟧) • x :=
  Module.End.mem_eigenspace_iff

section TorsionFree

variable [Module.IsTorsionFree ℚ⟦X⟧ V] (h : Module.End ℚ⟦X⟧ V)

/-- The weight spaces are independent. -/
theorem iSupIndep_weightSpace : iSupIndep (weightSpace h) :=
  have : CharZero ℚ⟦X⟧ := algebraRat.charZero _
  h.eigenspaces_iSupIndep.comp (f := fun l : ℤ => (l : ℚ⟦X⟧)) Int.cast_injective

/-- Only finitely many weight spaces are nonzero. -/
theorem finite_setOf_weightSpace_ne_bot [Module.Finite ℚ⟦X⟧ V] :
    {l | weightSpace h l ≠ ⊥}.Finite :=
  WellFoundedGT.finite_ne_bot_of_iSupIndep (iSupIndep_weightSpace h)

variable {h}

/-- A vector has weight `l` as soon as a nonzero multiple of it has. -/
theorem mem_weightSpace_of_smul_mem {l : ℤ} {c : ℚ⟦X⟧} (hc : c ≠ 0) {x : V}
    (hx : c • x ∈ weightSpace h l) : x ∈ weightSpace h l := by
  rw [mem_weightSpace] at hx ⊢
  refine smul_right_injective V hc ?_
  dsimp only
  rw [← map_smul, hx, smul_comm]

end TorsionFree

variable [Module.Free ℚ⟦X⟧ V] [Module.Finite ℚ⟦X⟧ V] {e f h : Module.End ℚ⟦X⟧ V}

/-- The operator `e` raises the weight by `2`. -/
theorem e_mem (t : IsTriple e f h) {l : ℤ} {x : V} (hx : x ∈ weightSpace h l) :
    e x ∈ weightSpace h (l + 2) := by
  rw [mem_weightSpace] at hx ⊢
  have key := LinearMap.congr_fun t.h_mul_e x
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hx, map_smul,
    LinearMap.smul_apply, map_ofNat] at key
  rw [key, ← add_smul, Int.cast_add, Int.cast_ofNat]

/-- The operator `f` lowers the weight by `2`. -/
theorem f_mem (t : IsTriple e f h) {l : ℤ} {x : V} (hx : x ∈ weightSpace h l) :
    f x ∈ weightSpace h (l - 2) := by
  rw [mem_weightSpace] at hx ⊢
  have key := LinearMap.congr_fun t.h_mul_f x
  rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hx, map_smul,
    LinearMap.smul_apply, map_neg, map_ofNat] at key
  rw [key, ← add_smul, Int.cast_sub, Int.cast_ofNat, sub_eq_add_neg]

/-- A representation is the sum of its weight spaces. -/
theorem iSup_weightSpace (t : IsTriple e f h) : ⨆ l, weightSpace h l = ⊤ := by
  rw [← iSup_ker_sub_eq_top t]
  refine iSup_congr fun l => ?_
  rw [weightSpace, Module.End.eigenspace_def, ← Algebra.algebraMap_eq_smul_one,
    map_intCast (C : ℚ →+* ℚ⟦X⟧)]

/-- **The weight decomposition**: a representation is the direct sum of its weight spaces. -/
theorem isInternal_weightSpace (t : IsTriple e f h) : DirectSum.IsInternal (weightSpace h) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace h)
    (iSup_weightSpace t)

/-- The series `(exp (X h / 2) - exp (-X h / 2)) / X` acts on the vectors of weight `l` by its value
at `l`. -/
theorem sinhQuot_apply {l : ℤ} {x : V} (hx : x ∈ weightSpace h l) :
    sinhQuot h x = sinhQuot (C (l : ℚ) : ℚ⟦X⟧) • x := by
  have hpow : ∀ k : ℕ, (h ^ k) x = ((C (l : ℚ) : ℚ⟦X⟧) ^ k) • x := fun k => by
    induction k with
    | zero => rw [pow_zero, pow_zero, one_smul, Module.End.one_apply]
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, mem_weightSpace.1 hx, smul_smul, pow_succ,
        map_intCast]
  have e1 : sinhQuot h x = LinearMap.applyₗ (R := ℚ⟦X⟧) x (sinhQuot h) := rfl
  have e2 : ∀ c : ℚ⟦X⟧, c • x = LinearMap.toSpanSingleton ℚ⟦X⟧ V x c := fun _ => rfl
  rw [e1, e2, sinhQuot, sinhQuot, Hadic.map_hsum, Hadic.map_hsum]
  refine Hadic.hsum_congr _ fun k => ?_
  rw [map_smul, map_smul, ← e2, ← hpow]
  rfl

/-- The commutator of `e` and `f` acts on the vectors of weight `l` by the quantum integer `[l]`. -/
theorem e_f_apply (t : IsTriple e f h) {l : ℤ} {x : V} (hx : x ∈ weightSpace h l) :
    e (f x) = f (e x) + quantumScalar l • x := by
  rw [quantumScalar, mul_smul, ← sinhQuot_apply hx]
  exact LinearMap.congr_fun t.e_mul_f x

end ComparisonTheorems.RepresentationRing

end
