import Canon.Hadic.Core
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalTensorPower

/-!
# Completed tensor powers as completions

`Canon.FormalQuantumGroup.TensorPower a d n` is presented by series over the tensor power of a free
algebra.  For every algebra `A` over `k⟦ℏ⟧` isomorphic to `Canon.FormalQuantumGroup a d` it is the
`ℏ`-adic completion `Hadic.completedPower k A n` of the `n`-th tensor power of `A`.

## Main definitions and results

* `leg`: an algebra in a leg of its completed tensor power.
* `power`: the isomorphism of algebras; `power_tensorLeg`: it takes legs to legs.
-/

noncomputable section

namespace Published3.Links.CompletedPower

open PowerSeries Canon Canon.FormalQuantumGroup
open Published3.Links.FormalQuantumGroup (powerLift powerLift_tensorLeg algHom_ext_legs)

open scoped TensorProduct

variable {I : Type*} {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A] {n : ℕ}

section Leg

variable (k A) in
/-- An algebra in a leg of its completed tensor power. -/
def leg (i : Fin n) : A →ₐ[k⟦X⟧] Hadic.completedPower k A n :=
  (Hadic.toCompletion k (⨂[k⟦X⟧] _ : Fin n, A)).comp
    (PiTensorProduct.singleAlgHom (R := k⟦X⟧) (A := fun _ => A) i)

/-- Different legs commute. -/
theorem commute_leg {i j : Fin n} (hij : i ≠ j) (x y : A) :
    Commute (leg k A i x) (leg k A j y) :=
  (commute_singleAlgHom (k := k⟦X⟧) hij x y).map (Hadic.toCompletion k _)

/-- Maps out of a completed tensor power are determined by their values on the legs. -/
theorem completedPower_algHom_ext {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] {f g : Hadic.completedPower k A n →ₐ[k⟦X⟧] B}
    (h : ∀ i x, f (leg k A i x) = g (leg k A i x)) : f = g :=
  Hadic.completion_algHom_ext k fun s =>
    DFunLike.congr_fun (f := f.comp (Hadic.toCompletion k _)) (g := g.comp (Hadic.toCompletion k _))
      (PiTensorProduct.algHom_ext fun i => AlgHom.ext (h i)) s

end Leg

variable [Algebra ℚ k] {a : I → I → ℤ} {d : I → kˣ}
  (e : Canon.FormalQuantumGroup a d ≃ₐ[k⟦X⟧] A)

variable (n) in
/-- The legs of the completion, on the presented tensor power. -/
def powerHom : TensorPower a d n →ₐ[k⟦X⟧] Hadic.completedPower k A n :=
  powerLift (fun i => (leg k A i).comp e.toAlgHom) fun i j hij x y => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    exact commute_leg hij _ _

variable (n) in
/-- The legs of the presented tensor power, on the completion. -/
def powerInv : Hadic.completedPower k A n →ₐ[k⟦X⟧] TensorPower a d n :=
  Hadic.completionLift k (tensorPowerLift
    (fun i => (tensorLeg a d i).comp e.symm.toAlgHom) fun i j hij x y => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply]
      exact commute_tensorLeg_of_ne hij _ _)

theorem powerHom_tensorLeg (i : Fin n) (x : Canon.FormalQuantumGroup a d) :
    powerHom n e (tensorLeg a d i x) = leg k A i (e x) :=
  powerLift_tensorLeg _ _ i x

theorem powerInv_leg (i : Fin n) (x : A) :
    powerInv n e (leg k A i x) = tensorLeg a d i (e.symm x) := by
  rw [powerInv, leg, AlgHom.comp_apply, Hadic.completionLift_toCompletion, tensorPowerLift_single]
  rfl

variable (n) in
/-- **The completed tensor powers.**  The presented tensor power is the `ℏ`-adic completion of the
tensor power over `k⟦ℏ⟧`. -/
def power : TensorPower a d n ≃ₐ[k⟦X⟧] Hadic.completedPower k A n :=
  AlgEquiv.ofAlgHom (powerHom n e) (powerInv n e)
    (completedPower_algHom_ext fun i x => by
      rw [AlgHom.comp_apply, powerInv_leg, powerHom_tensorLeg, e.apply_symm_apply, AlgHom.id_apply])
    (algHom_ext_legs fun i x => by
      rw [AlgHom.comp_apply, powerHom_tensorLeg, powerInv_leg, e.symm_apply_apply, AlgHom.id_apply])

/-- Legs go to legs. -/
@[simp]
theorem power_tensorLeg (i : Fin n) (x : Canon.FormalQuantumGroup a d) :
    power n e (tensorLeg a d i x) = leg k A i (e x) :=
  powerHom_tensorLeg e i x

end Published3.Links.CompletedPower
