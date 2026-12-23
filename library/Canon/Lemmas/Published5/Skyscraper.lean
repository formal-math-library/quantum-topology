/-
The equivariant modules supported at the trivial homomorphism.
-/
import Canon.Lemmas.Published5.Conjugation

/-!
# Representations as equivariant modules

The trivial homomorphism from `Γ` to `G` is a fixed point of the conjugation action of `G` on the
representation variety `Hom(Γ, G)`.  A representation of `G` is therefore an equivariant module on
the representation variety, supported at this point.

## Main results

* `Published5.EquivariantModule.skyscraper V`: the equivariant module of a representation `V`.
-/

open AffineGroup TensorProduct

universe u

noncomputable section

namespace Published5

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Γ : Type u} [Group Γ]

/-- The conjugation action fixes the trivial homomorphism. -/
theorem map_eval_one_conjugation (f : HomCoordinateRing k H Γ) :
    Algebra.TensorProduct.map (HomCoordinateRing.eval (1 : Γ →* Points k H k)) (AlgHom.id k H)
      (conjugation k H Γ f) = HomCoordinateRing.eval (1 : Γ →* Points k H k) f ⊗ₜ[k] (1 : H) := by
  refine AlgHom.congr_fun (φ₁ := (Algebra.TensorProduct.map _ _).comp (conjugation k H Γ))
    (φ₂ := Algebra.TensorProduct.includeLeft.comp (HomCoordinateRing.eval _))
    (HomCoordinateRing.algHom_ext fun γ => ?_) f
  rw [Points.map_comp, map_conjugation_universal, map_mul, map_mul, ← Points.map_comp,
    Algebra.TensorProduct.map_comp_includeLeft, Points.map_comp,
    HomCoordinateRing.map_eval_universal]
  simp

/-- The **skyscraper** of a representation `V` at the trivial homomorphism: the functions on the
representation variety act on `V` through their values at the trivial homomorphism. -/
def EquivariantModule.skyscraper (V : Comod.{u, u, u} k H) : EquivariantModule k H Γ :=
  let _ : Module (HomCoordinateRing k H Γ) V.carrier :=
    Module.compHom _ (HomCoordinateRing.eval (1 : Γ →* Points k H k)).toRingHom
  have : IsScalarTower k (HomCoordinateRing k H Γ) V.carrier := .of_algebraMap_smul fun c v =>
    congrArg (· • v) ((HomCoordinateRing.eval (1 : Γ →* Points k H k)).commutes c)
  { rep := V
    module := Module.compHom _ (HomCoordinateRing.eval (1 : Γ →* Points k H k)).toRingHom
    isScalarTower := this
    coact_smul := fun f v => by
      have h := rTensor_tensorSMul (H := H) (HomCoordinateRing.eval (1 : Γ →* Points k H k))
        (LinearMap.id : V.carrier →ₗ[k] V.carrier) (fun _ _ => rfl) (conjugation k H Γ f)
        (V.coact v)
      rw [LinearMap.rTensor_id_apply, LinearMap.rTensor_id_apply, map_eval_one_conjugation,
        ← mul_one (HomCoordinateRing.eval _ f), ← smul_eq_mul, ← TensorProduct.smul_tmul',
        map_smul, LinearMap.smul_apply] at h
      exact (V.coact.map_smul _ v).trans ((congrArg _ (tensorSMul_one _)).symm.trans h.symm) }

end Published5
