import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Spectrum
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.ExchangeRelations

/-!
# Operators given place by place

The tensor product of one operator for each place commutes with the actions at the places whose
operators are equivariant, and the exchange of two places permutes the family. Products of
operators at single places are of this kind, and so is the sum over all colourings of the
products of their operators.

## Main definitions

* `Canon.FiniteType.KZ.colourAt`: an operator at the place with given number.

## Main results

* `Canon.FiniteType.KZ.map_commute_placeLie`, `Canon.FiniteType.KZ.exchange_mul_map`.
* `Canon.FiniteType.KZ.prod_ofFn_colourAt`
-/

open scoped TensorProduct
open Function

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Canon.FiniteType.KZ

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}

variable (n) in
/-- The operator `A` at the place numbered `j`, the identity if there is none. -/
def colourAt (A : Module.End ℂ V) (j : ℕ) : Module.End ℂ (⨂[ℂ] _ : Fin n, V) :=
  PiTensorProduct.map fun a => if (a : ℕ) = j then A else 1

/-- An operator at a place that exists. -/
theorem colourAt_eq_placeEnd (A : Module.End ℂ V) (a : Fin n) :
    colourAt n A a = placeEnd V a A :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by
    simp only [colourAt, LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod,
      placeEnd_tprod]
    congr 1
    funext c
    rcases eq_or_ne c a with rfl | h
    · simp
    · simp [update_of_ne h, Fin.val_ne_of_ne h])

/-- Outside the places the operator is the identity. -/
theorem colourAt_of_le (A : Module.End ℂ V) {j : ℕ} (h : n ≤ j) : colourAt n A j = 1 := by
  rw [colourAt, show (fun a : Fin n => if (a : ℕ) = j then A else 1) = fun _ => 1 from
    funext fun a => if_neg (by omega)]
  exact PiTensorProduct.map_one

/-- The tensor product of a family commutes with an operator at a place that commutes with the
member there. -/
theorem map_commute_placeEnd {f : Fin n → Module.End ℂ V} {a : Fin n} {A : Module.End ℂ V}
    (h : Commute (f a) A) : Commute (PiTensorProduct.map f) (placeEnd V a A) := by
  have e : placeEnd V a A = PiTensorProduct.map (update (fun _ => (1 : Module.End ℂ V)) a A) := by
    rw [← colourAt_eq_placeEnd, colourAt]
    congr 1
    funext c
    rcases eq_or_ne c a with rfl | hc
    · simp
    · simp [update_of_ne hc, Fin.val_ne_of_ne hc]
  rw [e, Commute, SemiconjBy, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext c
  rcases eq_or_ne c a with rfl | hc
  · simp [h.eq]
  · simp [update_of_ne hc]

/-- The exchange permutes the family. -/
theorem exchange_mul_map (i : Fin (n - 1)) (f : Fin n → Module.End ℂ V) :
    exchange V i * PiTensorProduct.map f =
      PiTensorProduct.map (fun a => f (placeSwap i a)) * exchange V i :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by
    simp [Module.End.mul_apply, exchange_tprod, comp_def])

/-- Operators at consecutive places make up the tensor product of the family. -/
theorem prod_ofFn_colourAt : ∀ {m : ℕ} (F : Fin m → Module.End ℂ V) (s : ℕ),
    (List.ofFn fun j : Fin m => colourAt n (F j) (s + j)).prod =
      PiTensorProduct.map fun a : Fin n =>
        if h : s ≤ (a : ℕ) ∧ (a : ℕ) < s + m then F ⟨a - s, by omega⟩ else 1
  | 0, F, s => by
    rw [List.ofFn_zero, List.prod_nil]
    refine (PiTensorProduct.map_one.symm.trans (congrArg _ ?_))
    exact funext fun a : Fin n => Eq.symm (by rw [dif_neg (by omega)])
  | m + 1, F, s => by
    rw [List.ofFn_succ, List.prod_cons]
    have ih := prod_ofFn_colourAt (fun j => F j.succ) (s + 1)
    simp only [Fin.val_succ, ← add_assoc, add_right_comm s _ 1] at ih ⊢
    rw [ih, colourAt, ← PiTensorProduct.map_mul]
    refine congrArg _ (funext fun a => ?_)
    simp only [Fin.val_zero, add_zero]
    rcases eq_or_ne (a : ℕ) s with e | e
    · rw [if_pos e, dif_neg (by omega), dif_pos (by omega), mul_one]
      exact congrArg F (Fin.ext (by simp [e]))
    · rw [if_neg e, one_mul]
      by_cases h : s + 1 ≤ (a : ℕ) ∧ (a : ℕ) < s + 1 + m
      · rw [dif_pos h, dif_pos (by omega)]
        exact congrArg F (Fin.ext (by simp; omega))
      · rw [dif_neg h, dif_neg (by omega)]

/-- A sum over the first places. -/
theorem sum_filter_lt {A : Type*} [AddCommMonoid A] {k : ℕ} (hk : k ≤ n) (g : Fin n → A) :
    ∑ a ∈ ({a | (a : ℕ) < k} : Finset (Fin n)), g a = ∑ j : Fin k, g (Fin.castLE hk j) := by
  rw [show ({a | (a : ℕ) < k} : Finset (Fin n)) = Finset.univ.map (Fin.castLEEmb hk) by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun h => ⟨⟨a, h⟩, Fin.ext rfl⟩, fun ⟨b, hb⟩ => hb ▸ b.isLt⟩, Finset.sum_map]
  rfl

/-- The products of choices from families fix a vector that each family's sum fixes. -/
theorem sum_prod_ofFn_apply_eq {W R : Type*} [AddCommGroup W] [Module ℂ W] [Fintype R] {v : W} :
    ∀ {m : ℕ} (f : Fin m → R → Module.End ℂ W), (∀ j, ∑ r, f j r v = v) →
      ∑ r : Fin m → R, (List.ofFn fun j => f j (r j)).prod v = v
  | 0, f, _ => by simp
  | m + 1, f, hf => by
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => R).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.prod_cons, Module.End.mul_apply, ← map_sum,
      sum_prod_ofFn_apply_eq (fun i => f i.succ) fun i => hf i.succ, hf 0]

/-- An eigen-relation at a place makes the tensor product of a family an eigen-operator. -/
theorem placeEnd_mul_map_of_eigen {f : Fin n → Module.End ℂ V} {a : Fin n} {A : Module.End ℂ V}
    {c : ℂ} (h : A * f a = c • f a) :
    placeEnd V a A * PiTensorProduct.map f = c • PiTensorProduct.map f :=
  PiTensorProduct.ext (MultilinearMap.ext fun v => by
    have e : A (f a (v a)) = c • f a (v a) := LinearMap.congr_fun h (v a)
    simp only [LinearMap.compMultilinearMap_apply, Module.End.mul_apply, LinearMap.smul_apply,
      PiTensorProduct.map_tprod, placeEnd_tprod, e, MultilinearMap.map_update_smul, update_eq_self])

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [LieRingModule g V] [LieModule ℂ g V]

/-- The tensor product of a family commutes with the action at a place where the member is
equivariant. -/
theorem map_commute_placeLie {f : Fin n → Module.End ℂ V} {a : Fin n}
    (h : ∀ (x : g) y, f a ⁅x, y⁆ = ⁅x, f a y⁆) (x : g) :
    Commute (PiTensorProduct.map f) (placeLie g V a x) :=
  map_commute_placeEnd (LinearMap.ext fun y => by simp [Module.End.mul_apply, h])

end Canon.FiniteType.KZ

end
