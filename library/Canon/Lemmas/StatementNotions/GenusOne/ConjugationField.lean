/-
Vector fields of the conjugation action of a group.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.Lemmas.Comodule.Dual

/-!
# Fields of the conjugation action

A tangent vector `v` at the unit moves the functions of a group by conjugation: the right-invariant
derivation of `v` minus the left-invariant one.

## Main definitions

* `HopfAlgebra.PointDerivation.conjugationField`: the derivation.

## Main results

* `HopfAlgebra.PointDerivation.conjugationField_comatrix`: on the entries of a representation it is
  the commutator with the matrix of `v`.
-/

noncomputable section

open Coalgebra TensorProduct HopfAlgebra WithConv

namespace HopfAlgebra.PointDerivation

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The right-invariant derivation `(v ⊗ id) ∘ Δ` of a point derivation. -/
def rightInvariant (v : PointDerivation k H) : Derivation k H H :=
  Derivation.mk' (TensorProduct.lid k H ∘ₗ (toForm k H v).rTensor H ∘ₗ comul) fun a b ↦ by
    let Z : H ⊗[k] H →ₗ[k] H := TensorProduct.lid k H ∘ₗ (toForm k H v).rTensor H
    let V : H ⊗[k] H →ₗ[k] H := TensorProduct.lid k H ∘ₗ (counit (R := k) (A := H)).rTensor H
    have hV (f : H) : V (comul f) = f := by simp [V]
    have h (s t : H ⊗[k] H) : Z (s * t) = V s * Z t + V t * Z s := by
      induction s using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]; ring
      | tmul a b =>
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]; ring
        | tmul c d =>
          simp only [Z, V, LinearMap.comp_apply, LinearEquiv.coe_coe,
            Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, toForm_mul,
            TensorProduct.lid_tmul, Algebra.smul_def, map_add, map_mul]
          ring
    change Z (comul (a * b)) = a * Z (comul b) + b * Z (comul a)
    rw [Bialgebra.comul_mul, h, hV, hV]

/-- The values of a right-invariant derivation. -/
theorem rightInvariant_apply (v : PointDerivation k H) (f : H) :
    rightInvariant v f = TensorProduct.lid k H ((toForm k H v).rTensor H (comul f)) :=
  rfl

/-- The derivation of the functions along the conjugation by a tangent vector. -/
def conjugationField : PointDerivation k H →ₗ[k] Derivation k H H where
  toFun v := rightInvariant v - leftInvariant v
  map_add' v w := Derivation.ext fun f ↦ by
    simp only [Derivation.sub_apply, Derivation.add_apply, rightInvariant_apply,
      leftInvariant_apply, map_add, LinearMap.rTensor_add, LinearMap.lTensor_add,
      LinearMap.add_apply]
    ring
  map_smul' c v := Derivation.ext fun f ↦ by
    simp only [Derivation.sub_apply, Derivation.smul_apply, rightInvariant_apply,
      leftInvariant_apply, map_smul, LinearMap.rTensor_smul, LinearMap.lTensor_smul,
      LinearMap.smul_apply, RingHom.id_apply, smul_sub]

theorem conjugationField_apply (v : PointDerivation k H) (f : H) :
    conjugationField v f = rightInvariant v f - leftInvariant v f :=
  rfl

/-- The value of a linear form is that of its commutator with the tangent vector. -/
theorem apply_conjugationField (χ : H →ₗ[k] k) (v : PointDerivation k H) (f : H) :
    χ (conjugationField v f) =
      (toConv (toForm k H v) * toConv χ - toConv χ * toConv (toForm k H v)).ofConv f := by
  rw [conjugationField_apply, map_sub, ofConv_sub, LinearMap.sub_apply, rightInvariant_apply,
    leftInvariant_apply, LinearMap.convMul_apply, LinearMap.convMul_apply]
  congr 1 <;>
  · induction comul (R := k) f using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [mul_comm]

section Field

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- On the entries of a representation the field is the commutator with the matrix of `v`. -/
theorem conjugationField_comatrix {d : ℕ} {c : Fin d → Fin d → H}
    (hc : FDComod.IsComatrix (k := k) c) (v : PointDerivation k H) (i j : Fin d) :
    conjugationField v (c i j) =
      ∑ l, (toForm k H v (c i l) • c l j - toForm k H v (c l j) • c i l) := by
  rw [conjugationField_apply, rightInvariant_apply, leftInvariant_apply, hc.1]
  simp [map_sum, Finset.sum_sub_distrib]

/-- The field of a bracket is the commutator of the fields, up to the sign. -/
theorem conjugationField_lie (v w : PointDerivation k H) (f : H) : conjugationField ⁅v, w⁆ f =
    conjugationField w (conjugationField v f) - conjugationField v (conjugationField w f) := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff k _).1 fun χ ↦ ?_)
  have h : toConv (toForm k H ⁅v, w⁆) = toConv (toForm k H v) * toConv (toForm k H w) -
      toConv (toForm k H w) * toConv (toForm k H v) := rfl
  have e (u : PointDerivation k H) (χ : WithConv (H →ₗ[k] k)) (g : H) :
      χ.ofConv (conjugationField u g) =
        (toConv (toForm k H u) * χ - χ * toConv (toForm k H u)).ofConv g :=
    apply_conjugationField χ.ofConv u g
  have key (a b x : WithConv (H →ₗ[k] k)) : (a * b - b * a) * x - x * (a * b - b * a) =
      a * (b * x - x * b) - (b * x - x * b) * a - (b * (a * x - x * a) - (a * x - x * a) * b) := by
    simp only [mul_sub, sub_mul, mul_assoc]
    abel
  rw [map_sub, map_sub, sub_eq_zero]
  refine (e _ (toConv χ) f).trans (Eq.trans ?_ (congrArg₂ (· - ·)
    ((e _ (toConv χ) _).trans (e _ _ f)) ((e _ (toConv χ) _).trans (e _ _ f))).symm)
  rw [h, key]
  rfl

end Field

end HopfAlgebra.PointDerivation

end
