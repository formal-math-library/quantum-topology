import Canon.Other.Proofs.Lemmas.Algebra.TensorLegs.Merge
import Canon.Other.Proofs.Lemmas.HopfAlgebra.RadfordGrouplike

/-!
# Actions of a Hopf algebra on the legs of its tensor powers

A Hopf algebra acts on a tensor power of itself by multiplying one leg from the left, or from the
right through the antipode, and several of these actions are combined by convolution. The adjoint
action is the convolution of the two actions on one leg. Linear maps intertwining actions
intertwine their convolutions, and an action fixing a vector may be dropped at that vector.

## Main definitions

* `Canon.LegActions.sideAct`: the action on one side of one leg.
* `Canon.LegActions.Intertwines`: a linear map carrying one action to another.

## Main statements

* `Canon.LegActions.Intertwines.mul`, `Canon.LegActions.Intertwines.prod`: convolutions.
* `Canon.LegActions.mul_apply_of_fixed`: dropping an action that fixes a vector.
* `Canon.LegActions.mul_eq_lift_comul`: the convolution of two commuting actions by algebra maps.
-/

noncomputable section

open scoped TensorProduct
open Coalgebra HopfAlgebra WithConv Canon.LegMerge

namespace Canon.LegActions

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

section Conv

variable {V V' : Type*} [AddCommGroup V] [Module k V] [AddCommGroup V'] [Module k V']

/-- The linear map `T` carries the action `φ` to the action `ψ`. -/
def Intertwines (T : V →ₗ[k] V') (φ : WithConv (H →ₗ[k] Module.End k V))
    (ψ : WithConv (H →ₗ[k] Module.End k V')) : Prop :=
  ∀ y v, T (φ y v) = ψ y (T v)

namespace Intertwines

variable {T : V →ₗ[k] V'} {φ φ' : WithConv (H →ₗ[k] Module.End k V)}
  {ψ ψ' : WithConv (H →ₗ[k] Module.End k V')}

theorem one (T : V →ₗ[k] V') :
    Intertwines T (1 : WithConv (H →ₗ[k] Module.End k V))
      (1 : WithConv (H →ₗ[k] Module.End k V')) := fun y v ↦ by
  simp [Algebra.algebraMap_eq_smul_one]

/-- Convolutions of intertwined actions are intertwined. -/
theorem mul (h : Intertwines T φ ψ) (h' : Intertwines T φ' ψ') :
    Intertwines T (φ * φ') (ψ * ψ') := fun y v ↦ by
  rw [(ℛ k y).convMul_apply, (ℛ k y).convMul_apply]
  simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [h, h']

/-- Convolutions of lists of intertwined actions are intertwined. -/
theorem prod {α : Type*} (f : α → WithConv (H →ₗ[k] Module.End k V))
    (g : α → WithConv (H →ₗ[k] Module.End k V')) :
    ∀ (L : List α), (∀ e ∈ L, Intertwines T (f e) (g e)) →
      Intertwines T (L.map f).prod (L.map g).prod
  | [], _ => by simpa using one T
  | e :: L, h => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    exact (h e (by simp)).mul (prod f g L fun e' he' ↦ h e' (List.mem_cons_of_mem _ he'))

end Intertwines

/-- An action that fixes a vector and commutes with the ones to its right may be dropped there. -/
theorem mul_apply_of_fixed {φ ψ : WithConv (H →ₗ[k] Module.End k V)} {v : V}
    (hc : ∀ y z, Commute (φ y) (ψ z)) (hv : ∀ y, φ y v = counit (R := k) y • v) (y : H) :
    (φ * ψ) y v = ψ y v := by
  calc (φ * ψ) y v
      = ∑ i ∈ (ℛ k y).index, φ ((ℛ k y).left i) (ψ ((ℛ k y).right i) v) := by
        rw [(ℛ k y).convMul_apply]
        simp
    _ = ∑ i ∈ (ℛ k y).index, counit (R := k) ((ℛ k y).left i) • ψ ((ℛ k y).right i) v :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Module.End.mul_apply, (hc _ _).eq, Module.End.mul_apply, hv, map_smul]
    _ = ψ (∑ i ∈ (ℛ k y).index, counit (R := k) ((ℛ k y).left i) • (ℛ k y).right i) v := by
        simp
    _ = ψ y v := by rw [sum_counit_smul (ℛ k y)]

/-- The convolution at a vector only depends on the right action at that vector. -/
theorem mul_apply_congr (φ : WithConv (H →ₗ[k] Module.End k V))
    {ψ ψ' : WithConv (H →ₗ[k] Module.End k V)} {v : V} (h : ∀ y, ψ y v = ψ' y v) (y : H) :
    (φ * ψ) y v = (φ * ψ') y v := by
  rw [(ℛ k y).convMul_apply, (ℛ k y).convMul_apply]
  simp [h]

/-- Actions commuting with all members of a list commute with their convolution. -/
theorem commute_prod {α : Type*} (f : α → WithConv (H →ₗ[k] Module.End k V))
    (A : Module.End k V) : ∀ (L : List α), (∀ e ∈ L, ∀ z, Commute A (f e z)) →
      ∀ z, Commute A ((L.map f).prod z)
  | [], _, z => by
    simpa using Algebra.commute_algebraMap_right _ A
  | e :: L, h, z => by
    rw [List.map_cons, List.prod_cons, (ℛ k z).convMul_apply]
    exact Commute.sum_right _ _ _ fun i _ ↦ (h e (by simp) _).mul_right
      (commute_prod f A L (fun e' he' ↦ h e' (List.mem_cons_of_mem _ he')) _)

/-- The convolution of two commuting actions by algebra maps is their product at the coproduct. -/
theorem mul_eq_lift_comul (f g : H →ₐ[k] Module.End k V) (h : ∀ x y, Commute (f x) (g y))
    (y : H) :
    (toConv f.toLinearMap * toConv g.toLinearMap) y =
      Algebra.TensorProduct.lift f g h (comul y) := by
  rw [(ℛ k y).convMul_apply, ← (ℛ k y).eq, map_sum]
  simp

end Conv

variable {N : ℕ}

/-- The action on one leg: left multiplication on the side `true`, and right multiplication
through the antipode on the side `false`. -/
def sideAct (e : Fin N × Bool) : H →ₐ[k] Module.End k (⨂[k] _ : Fin N, H) :=
  if e.2 then (Algebra.lmul k _).comp (inLeg e.1)
  else AlgHom.ofLinearMap
    ((LinearMap.mul k (⨂[k] _ : Fin N, H)).flip ∘ₗ (inLeg e.1).toLinearMap ∘ₗ antipode k)
    (LinearMap.ext fun z ↦ by simp [antipode_one, -PiTensorProduct.singleAlgHom_apply])
    (fun x y ↦ LinearMap.ext fun z ↦ by
      simp [antipode_mul_antidistrib, mul_assoc, -PiTensorProduct.singleAlgHom_apply])

theorem sideAct_true (p : Fin N) (y : H) (z : ⨂[k] _ : Fin N, H) :
    sideAct (k := k) (p, true) y z = inLeg p y * z := rfl

theorem sideAct_false (p : Fin N) (y : H) (z : ⨂[k] _ : Fin N, H) :
    sideAct (k := k) (p, false) y z = z * inLeg p (antipode k y) := rfl

/-- The action on one leg of an elementary tensor. -/
theorem sideAct_tprod (e : Fin N × Bool) (y : H) (f : Fin N → H) :
    sideAct (k := k) e y (PiTensorProduct.tprod k f) = PiTensorProduct.tprod k
      (Function.update f e.1 (if e.2 then y * f e.1 else f e.1 * antipode k y)) := by
  obtain ⟨p, b⟩ := e
  cases b <;>
  · simp only [sideAct_true, sideAct_false, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (funext fun j ↦ ?_)
    rcases eq_or_ne j p with rfl | hj <;> simp [*]

/-- Different sides of legs commute. -/
theorem commute_sideAct {e e' : Fin N × Bool} (h : e ≠ e') (x y : H) :
    Commute (sideAct (k := k) e x) (sideAct e' y) := by
  obtain ⟨p, b⟩ := e
  obtain ⟨p', b'⟩ := e'
  refine LinearMap.ext fun z ↦ ?_
  simp only [Module.End.mul_apply]
  cases b <;> cases b' <;> simp only [sideAct_true, sideAct_false, mul_assoc]
  · rw [(commute_inLeg (fun e : p = p' ↦ h (by rw [e])) _ _).eq]
  · rw [← mul_assoc, (commute_inLeg (fun e : p = p' ↦ h (by rw [e])) _ _).eq, mul_assoc]

end Canon.LegActions

end
