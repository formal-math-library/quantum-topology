/-
Values of the iterated coproducts of the h-adic quantum group, and their legs.
-/
import Canon.Export.QuantumGroup.DrinfeldLattice
import Canon.Lemmas.Export.QuantumGroup.DrinfeldLattice.CoproductValues
import Canon.Lemmas.Export.QuantumGroup.DrinfeldLattice.Defects

/-!
# The iterated coproducts of `U_h(𝔤)` on the generators

The iterated coproduct `Export.iteratedComul k C t n` sends `E_i`, `F_i` and `H_i` to sums of pure
tensors over the legs.  Alternating sums over the subsets of a finite set are inverted.

## Main statements

* `Export.iteratedComul_values_E`, `Export.iteratedComul_values_F`, `Export.iteratedComul_values_H`:
  the values on the generators.
* `Finset.sum_powerset_neg_one_pow_smul_eq`: the inversion of sums over subsets.
-/

open PowerSeries QuantumGroup
open scoped TensorProduct

namespace Finset

/-- If `f S` is the sum of the values of `g` at the subsets of `S`, then `g S` is the alternating
sum of the values of `f` at these subsets. -/
theorem sum_powerset_neg_one_pow_smul_eq {ι M : Type*} [DecidableEq ι] [AddCommGroup M]
    {f g : Finset ι → M} (h : ∀ S, ∑ T ∈ S.powerset, g T = f S) (S : Finset ι) :
    ∑ T ∈ S.powerset, (-1 : ℤ) ^ (S.card - T.card) • f T = g S := by
  induction S using Finset.induction_on generalizing f g with
  | empty => simp [← h]
  | insert a S ha ih =>
    have h1 := ih (f := fun T => ∑ U ∈ T.powerset, g (insert a U)) (g := fun T => g (insert a T))
      fun _ => rfl
    rw [← h1, sum_powerset_insert ha, ← sum_add_distrib]
    refine sum_congr rfl fun T hT => ?_
    have hTS := card_le_card (mem_powerset.1 hT)
    have haT : a ∉ T := fun h => ha (mem_powerset.1 hT h)
    rw [card_insert_of_notMem ha, card_insert_of_notMem haT, Nat.add_sub_add_right,
      Nat.sub_add_comm hTS, pow_succ, mul_neg_one, ← h, ← h, sum_powerset_insert haT, neg_smul,
      smul_add]
    abel

end Finset

namespace Export

open DrinfeldLattice

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {t : k⟦X⟧}

/-- Splitting off the first leg: the recursion of the iterated coproducts. -/
private theorem iteratedComul_succ_eq (n : ℕ) :
    iteratedComul k C t (n + 1) = nextPower k C t (iteratedComul k C t n) := by
  have hs : tailLegs k (UhB k C t) n = shift k C t n := by
    refine Hadic.completion_algHom_ext k fun s => ?_
    rw [tailLegs, shift, Hadic.completionMap_toCompletion, Hadic.completionLift_toCompletion]
    simp [tailPower, tailPowerLinear, PiTensorProduct.liftAlgHom]
  have hp (a b : UhB k C t) : prependLeg k C t n (iteratedComul k C t n) (a ⊗ₜ[k⟦X⟧] b) =
      squareToPower k C t (iteratedComul k C t n) (Hadic.tmul k a b) := by
    rw [prependLeg_tmul, squareToPower_tmul, hs]
    rfl
  refine UhB.hom_ext (fun i => ?_) (fun i => ?_) fun i => ?_
  · simp only [iteratedComul, UhB.lift_E, UhB.tensE, nextPower, AlgHom.comp_apply, UhB.comul_E,
      map_add, hp]
  · simp only [iteratedComul, UhB.lift_F, UhB.tensF, nextPower, AlgHom.comp_apply, UhB.comul_F,
      map_add, hp]
  · simp only [iteratedComul, UhB.lift_H, UhB.tensH, nextPower, AlgHom.comp_apply, UhB.comul_H,
      map_add, hp]

/-- A pure tensor of order zero is `1`. -/
private theorem pure_zero (e : Fin 0 → UhB k C t) : pure k e = 1 :=
  (congrArg (pure k) (Subsingleton.elim e 1)).trans (map_one (Hadic.toCompletion k _))

/-- The value at `E_i`. -/
theorem iteratedComul_values_E (n : ℕ) (i : I) :
    iteratedComul k C t n (UhB.E k C t i) = ∑ l : Fin n, pure k fun j : Fin n =>
      if j < l then (UhB.K k C t i : UhB k C t) else if j = l then UhB.E k C t i else 1 := by
  induction n with
  | zero => simp [iteratedComul, UhB.counit_E]
  | succ n ih => rw [iteratedComul_succ_eq, nextPower_E _ i ih]

/-- The value at `K_i⁻¹`. -/
theorem iteratedComul_values_K_inv (n : ℕ) (i : I) :
    iteratedComul k C t n (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) =
      pure k fun _ => (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  induction n with
  | zero => simp [iteratedComul, UhB.counit_K_inv, pure_zero]
  | succ n ih => rw [iteratedComul_succ_eq, nextPower_K_inv _ i ih]

/-- The value at `F_i`. -/
theorem iteratedComul_values_F (n : ℕ) (i : I) :
    iteratedComul k C t n (UhB.F k C t i) = ∑ l : Fin n, pure k fun j : Fin n =>
      if j < l then 1 else if j = l then UhB.F k C t i
        else (((UhB.K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := by
  induction n with
  | zero => simp [iteratedComul, UhB.counit_F]
  | succ n ih => rw [iteratedComul_succ_eq, nextPower_F _ i ih (iteratedComul_values_K_inv n i)]

/-- The value at `H_i`. -/
theorem iteratedComul_values_H (n : ℕ) (i : I) :
    iteratedComul k C t n (UhB.H k C t i) = ∑ l : Fin n, pure k fun j : Fin n =>
      if j = l then UhB.H k C t i else 1 := by
  induction n with
  | zero => simp [iteratedComul, UhB.counit_H]
  | succ n ih => rw [iteratedComul_succ_eq, nextPower_H _ i ih]

end Export
