import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multiplicative maps out of a finite tensor product of algebras

A family of multiplicative linear maps `F i : A i →ₙₐ[R] B`, `i : Fin n`, which need not preserve
the units and whose values for different indices commute, induces a multiplicative linear map
`⨂[R] i, A i →ₙₐ[R] B` that sends a pure tensor `a₀ ⊗ ⋯ ⊗ a_{n-1}` to the ordered product
`F 0 a₀ * ⋯ * F (n - 1) a_{n-1}` (`PiTensorProduct.liftNonUnitalAlgHom`). If all the maps send
the unit to one element `ε`, the induced map sends the unit to `ε` and restricts to `F j` on the
`j`-th factor (`liftNonUnitalAlgHom_one`, `liftNonUnitalAlgHom_mulSingle`).
-/

open scoped TensorProduct

/-- The ordered product of the products `f i * g i` of two families is the product of the
ordered products of `f` and of `g`, if `g i` commutes with `f j` for `i ≠ j`. -/
theorem List.prod_ofFn_mul_of_commute {B : Type*} [Monoid B] :
    ∀ {n : ℕ} (f g : Fin n → B), (∀ i j, i ≠ j → Commute (g i) (f j)) →
      (List.ofFn fun i => f i * g i).prod = (List.ofFn f).prod * (List.ofFn g).prod
  | 0, _, _, _ => by simp
  | n + 1, f, g, h => by
    have ih := List.prod_ofFn_mul_of_commute (fun i : Fin n => f i.succ) (fun i => g i.succ)
      fun i j hij => h i.succ j.succ fun e => hij (Fin.succ_injective n e)
    have hc : Commute (g 0) (List.ofFn fun i : Fin n => f i.succ).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact h 0 j.succ (Fin.succ_ne_zero j).symm
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
      List.prod_cons, ih, mul_assoc, mul_assoc, ← mul_assoc (g 0), hc.eq, mul_assoc]

/-- The ordered product of a family in which all members but one are equal to an idempotent
`ε` that the remaining member absorbs on both sides is that member. -/
theorem List.prod_ofFn_eq_of_absorb {B : Type*} [Monoid B] (ε : B) :
    ∀ {n : ℕ} (f : Fin n → B) (j : Fin n), ε * f j = f j → f j * ε = f j →
      (∀ j', j' ≠ j → f j' = ε) → (List.ofFn f).prod = f j
  | 0, _, j, _, _, _ => j.elim0
  | n + 1, f, j, hl, hr, hf => by
    rw [List.ofFn_succ, List.prod_cons]
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · have h1 : (fun i : Fin n => f i.succ) = fun _ => ε :=
        funext fun i => hf i.succ (Fin.succ_ne_zero i)
      have h2 : ∀ m : ℕ, f 0 * ε ^ m = f 0 := fun m => by
        induction m with
        | zero => rw [pow_zero, mul_one]
        | succ m ih => rw [pow_succ, ← mul_assoc, ih, hr]
      rw [h1, List.ofFn_const, List.prod_replicate, h2]
    · rw [hf 0 (Fin.succ_ne_zero j').symm,
        List.prod_ofFn_eq_of_absorb ε (fun i : Fin n => f i.succ) j' hl hr
          fun i hi => hf i.succ fun e => hi (Fin.succ_injective n e),
        hl]

namespace PiTensorProduct

variable {n : ℕ} {R : Type*} [CommSemiring R] {A : Fin n → Type*} [∀ i, Semiring (A i)]
  [∀ i, Algebra R (A i)] {B : Type*} [Semiring B] [Algebra R B]

/-- The multiplicative linear map out of a finite tensor product of algebras induced by
multiplicative linear maps `F i` on the factors whose values for different indices commute: a
pure tensor `a₀ ⊗ ⋯ ⊗ a_{n-1}` goes to the ordered product `F 0 a₀ * ⋯ * F (n - 1) a_{n-1}`.
The maps `F i` need not preserve the units. -/
noncomputable def liftNonUnitalAlgHom (F : ∀ i, A i →ₙₐ[R] B)
    (h : ∀ i j, i ≠ j → ∀ x y, Commute (F i x) (F j y)) : (⨂[R] i, A i) →ₙₐ[R] B :=
  let f : (⨂[R] i, A i) →ₗ[R] B :=
    lift ((MultilinearMap.mkPiAlgebraFin R n B).compLinearMap fun i => (F i : A i →ₗ[R] B))
  { toFun := f
    map_smul' := f.map_smul
    map_zero' := f.map_zero
    map_add' := f.map_add
    map_mul' := fun x y => by
      have key : ∀ a b : ∀ i, A i, f (tprod R a * tprod R b) = f (tprod R a) * f (tprod R b) :=
        fun a b => by
          rw [tprod_mul_tprod]
          simp only [f, lift.tprod, MultilinearMap.compLinearMap_apply,
            MultilinearMap.mkPiAlgebraFin_apply, Pi.mul_apply]
          have := List.prod_ofFn_mul_of_commute (fun i => F i (a i)) (fun i => F i (b i))
            fun i j hij => h i j hij (b i) (a j)
          simpa using this
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r a =>
        induction y using PiTensorProduct.induction_on with
        | smul_tprod s b =>
          rw [smul_tprod_mul_smul_tprod, map_smul, map_smul, map_smul, ← tprod_mul_tprod, key,
            smul_mul_smul_comm]
        | add y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
      | add x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx'] }

/-- The induced map sends a pure tensor to the ordered product of the values of the maps on
its factors. -/
theorem liftNonUnitalAlgHom_tprod (F : ∀ i, A i →ₙₐ[R] B)
    (h : ∀ i j, i ≠ j → ∀ x y, Commute (F i x) (F j y)) (a : ∀ i, A i) :
    liftNonUnitalAlgHom F h (tprod R a) = (List.ofFn fun i => F i (a i)).prod := by
  simp [liftNonUnitalAlgHom]

/-- If all the maps send the unit to one element `ε`, then the induced map sends an element
of the `j`-th factor, with units in the other factors, to its image under the `j`-th map. -/
theorem liftNonUnitalAlgHom_mulSingle (F : ∀ i, A i →ₙₐ[R] B)
    (h : ∀ i j, i ≠ j → ∀ x y, Commute (F i x) (F j y)) (ε : B) (hF : ∀ i, F i 1 = ε)
    (j : Fin n) (x : A j) :
    liftNonUnitalAlgHom F h (tprod R (Pi.mulSingle j x)) = F j x := by
  rw [liftNonUnitalAlgHom_tprod]
  have hx : F j x = F j ((Pi.mulSingle j x : ∀ i, A i) j) := by rw [Pi.mulSingle_eq_same]
  rw [hx]
  refine List.prod_ofFn_eq_of_absorb ε (fun i => F i ((Pi.mulSingle j x : ∀ i, A i) i)) j ?_ ?_ ?_
  · rw [← hF j, ← map_mul, one_mul]
  · rw [← hF j, ← map_mul, mul_one]
  · intro i hi
    rw [Pi.mulSingle_eq_of_ne hi, hF]

/-- If all the maps send the unit to one element `ε` and there is at least one factor, then
the induced map sends the unit to `ε`. -/
theorem liftNonUnitalAlgHom_one {n : ℕ} {A : Fin (n + 1) → Type*} [∀ i, Semiring (A i)]
    [∀ i, Algebra R (A i)] (F : ∀ i, A i →ₙₐ[R] B)
    (h : ∀ i j, i ≠ j → ∀ x y, Commute (F i x) (F j y)) (ε : B) (hF : ∀ i, F i 1 = ε) :
    liftNonUnitalAlgHom F h 1 = ε := by
  rw [one_def, liftNonUnitalAlgHom_tprod]
  have h1 : (fun i => F i ((1 : ∀ i, A i) i)) = fun _ => ε := funext hF
  have h2 : IsIdempotentElem ε := by
    rw [IsIdempotentElem, ← hF 0, ← map_mul, one_mul]
  rw [h1, List.ofFn_const, List.prod_replicate]
  exact h2.pow_succ_eq n

end PiTensorProduct
