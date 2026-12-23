import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.Bialgebra.Equiv

noncomputable section

open TensorProduct Coalgebra

namespace UqSl2.HopfTransport

universe u v w

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R] [Ring A] [Ring B] [HopfAlgebra R A]
  [Algebra R B]

/-- The coalgebra structure maps of `A`, transported to `B` along `e`. -/
abbrev transportCoalgebraStruct (e : A ≃ₐ[R] B) : CoalgebraStruct R B where
  comul := map e.toLinearMap e.toLinearMap ∘ₗ comul ∘ₗ e.symm.toLinearMap
  counit := counit ∘ₗ e.symm.toLinearMap

/-- `e` as a coalgebra equivalence onto the transported structure maps. -/
abbrev transportCoalgEquiv (e : A ≃ₐ[R] B) :
    letI := transportCoalgebraStruct e; A ≃ₗc[R] B :=
  letI := transportCoalgebraStruct e
  { e.toLinearEquiv with
    counit_comp := by ext x; exact congrArg (counit (R := R) (A := A)) (e.symm_apply_apply x)
    map_comp_comul := by
      ext x
      change _ = map _ _ (comul (e.symm (e x)))
      rw [e.symm_apply_apply]; rfl }

theorem mul'_comp_map (e : A ≃ₐ[R] B) :
    LinearMap.mul' R B ∘ₗ map e.toLinearMap e.toLinearMap = e.toLinearMap ∘ₗ LinearMap.mul' R A :=
  TensorProduct.ext' fun a b => by simp

theorem linearMap_comp (e : A ≃ₐ[R] B) :
    e.toLinearMap ∘ₗ Algebra.linearMap R A = Algebra.linearMap R B := by
  ext; simp

theorem mul'_rTensor_comp_map (e : A ≃ₐ[R] B) :
    LinearMap.mul' R B ∘ₗ (e.toLinearMap ∘ₗ HopfAlgebra.antipode R ∘ₗ e.symm.toLinearMap).rTensor B
      ∘ₗ map e.toLinearMap e.toLinearMap =
        e.toLinearMap ∘ₗ LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).rTensor A :=
  TensorProduct.ext' fun a b => by simp

theorem mul'_lTensor_comp_map (e : A ≃ₐ[R] B) :
    LinearMap.mul' R B ∘ₗ (e.toLinearMap ∘ₗ HopfAlgebra.antipode R ∘ₗ e.symm.toLinearMap).lTensor B
      ∘ₗ map e.toLinearMap e.toLinearMap =
        e.toLinearMap ∘ₗ LinearMap.mul' R A ∘ₗ (HopfAlgebra.antipode R).lTensor A :=
  TensorProduct.ext' fun a b => by simp

/-- The Hopf algebra structure of `A`, transported to `B` along `e`. -/
abbrev transportHopfAlgebra (e : A ≃ₐ[R] B) : HopfAlgebra R B :=
  letI := transportCoalgebraStruct e
  letI : Coalgebra R B := (transportCoalgEquiv e).toCoalgebra
  letI : Bialgebra R B := Bialgebra.mk' R B
    (by change counit (e.symm 1) = 1; simp)
    (fun {a b} => by change counit (e.symm (a * b)) = counit (e.symm a) * counit (e.symm b); simp)
    (by
      change map e.toLinearMap e.toLinearMap (comul (e.symm 1)) = 1
      simp [Algebra.TensorProduct.one_def])
    (fun {a b} => by
      change map e.toLinearMap e.toLinearMap (comul (e.symm (a * b))) =
        map e.toLinearMap e.toLinearMap (comul (e.symm a)) *
          map e.toLinearMap e.toLinearMap (comul (e.symm b))
      rw [map_mul, Bialgebra.comul_mul]
      exact map_mul (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom) _ _)
  { antipode := e.toLinearMap ∘ₗ HopfAlgebra.antipode R ∘ₗ e.symm.toLinearMap
    mul_antipode_rTensor_comul := by
      ext x
      change LinearMap.mul' R B ((e.toLinearMap ∘ₗ HopfAlgebra.antipode R ∘ₗ
        e.symm.toLinearMap).rTensor B (map e.toLinearMap e.toLinearMap
          (comul (R := R) (A := A) (e.symm x)))) = algebraMap R B (counit (R := R) (e.symm x))
      have h1 := LinearMap.congr_fun (mul'_rTensor_comp_map e) (comul (R := R) (e.symm x))
      have h2 := LinearMap.congr_fun
        (HopfAlgebra.mul_antipode_rTensor_comul (R := R) (A := A)) (e.symm x)
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1, h2]
      simp
    mul_antipode_lTensor_comul := by
      ext x
      change LinearMap.mul' R B ((e.toLinearMap ∘ₗ HopfAlgebra.antipode R ∘ₗ
        e.symm.toLinearMap).lTensor B (map e.toLinearMap e.toLinearMap
          (comul (R := R) (A := A) (e.symm x)))) = algebraMap R B (counit (R := R) (e.symm x))
      have h1 := LinearMap.congr_fun (mul'_lTensor_comp_map e) (comul (R := R) (e.symm x))
      have h2 := LinearMap.congr_fun
        (HopfAlgebra.mul_antipode_lTensor_comul (R := R) (A := A)) (e.symm x)
      simp only [LinearMap.comp_apply] at h1 h2
      rw [h1, h2]
      simp }

/-- `e` as a bialgebra equivalence onto the transported structure. -/
abbrev transportBialgEquiv (e : A ≃ₐ[R] B) : letI := transportHopfAlgebra e; A ≃ₐc[R] B :=
  letI := transportHopfAlgebra e
  BialgEquiv.ofAlgEquiv e
    (by ext x; exact congrArg (counit (R := R) (A := A)) (e.symm_apply_apply x))
    (by
      ext x
      change _ = map e.toLinearMap e.toLinearMap (comul (R := R) (e.symm (e x)))
      rw [e.symm_apply_apply]; rfl)

theorem transport_comul_apply (e : A ≃ₐ[R] B) (x : A) :
    letI := transportHopfAlgebra e
    comul (R := R) (e x) = map e.toLinearMap e.toLinearMap (comul (R := R) x) := by
  change map e.toLinearMap e.toLinearMap (comul (R := R) (e.symm (e x))) = _
  rw [e.symm_apply_apply]

theorem transport_counit_apply (e : A ≃ₐ[R] B) (x : A) :
    letI := transportHopfAlgebra e
    counit (R := R) (e x) = counit (R := R) x :=
  congrArg (counit (R := R) (A := A)) (e.symm_apply_apply x)

theorem transport_antipode_apply (e : A ≃ₐ[R] B) (x : A) :
    letI := transportHopfAlgebra e
    HopfAlgebra.antipode R (e x) = e (HopfAlgebra.antipode R x) :=
  congrArg (e ∘ HopfAlgebra.antipode R) (e.symm_apply_apply x)

end UqSl2.HopfTransport
