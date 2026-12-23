import Canon.Lemmas.TensorCat.Column.CentralIdempotent
import Canon.Lemmas.TensorCat.ComponentRing
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.DrinfeldCenterCat
import Canon.TensorCat.TC.Cells

/-!
# The centre of an indecomposable finite tensor category is a tensor category

The endomorphisms of the unit object of the Drinfeld centre of `C` are the endomorphisms of the unit
object of `C` that act in the same way from both sides.  When `C` is indecomposable, the only
idempotents among them are `0` and the identity.  So over an algebraically closed field they are the
scalars, provided that the centre is a locally finite category.

## Main results

* `TensorCat.isTensor_drinfeldCenter_of_isIndecomposable`: for a rigid monoidal linear category.
* `TensorCat.FinTensorCat.isTensor_centre`: for a finite tensor category.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable {k : Type w} [Field k] [IsAlgClosed k]

/-- Over an algebraically closed field the Drinfeld centre of an indecomposable rigid monoidal
category is a tensor category when it is locally finite. -/
theorem isTensor_drinfeldCenter_of_isIndecomposable {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RigidCategory C] [HasBinaryBiproducts C] [IsIdempotentComplete C]
    (hC : MonoidalCategory.IsIndecomposable C) [IsLocallyFinite k (DrinfeldCenter C)] :
    IsTensor k (DrinfeldCenter C) := by
  let := IsLocallyFinite.toAbelian k (DrinfeldCenter C)
  have h1 (X : DrinfeldCenter C) := tensorLeft_preservesFiniteLimits_of_rigid X
  have h2 (X : DrinfeldCenter C) := tensorLeft_preservesFiniteColimits_of_rigid X
  have h3 (X : DrinfeldCenter C) := tensorRight_preservesFiniteLimits_of_rigid X
  have h4 (X : DrinfeldCenter C) := tensorRight_preservesFiniteColimits_of_rigid X
  refine { rigid := ⟨inferInstance⟩, monoidalPreadditiveB := inferInstance,
           monoidalLinear := inferInstance,
           unit_end := bijective_algebraMap_unitEnd k (fun h => ?_) fun e he => ?_ }
  · obtain ⟨X, hX⟩ := hC.1
    have h' : 𝟙 (𝟙_ C) = 0 :=
      congrArg (DrinfeldCenter.forget C).map ((IsZero.iff_id_eq_zero _).1 h)
    rw [IsZero.iff_id_eq_zero] at hX
    refine hX ?_
    calc 𝟙 X = (λ_ X).inv ≫ 𝟙 (𝟙_ C) ▷ X ≫ (λ_ X).hom := by simp
      _ = 0 := by rw [h']; simp
  · let f : 𝟙_ C ⟶ 𝟙_ C := (DrinfeldCenter.forget C).map e
    have hf (X : C) : (λ_ X).inv ≫ f ▷ X ≫ (λ_ X).hom = (ρ_ X).inv ≫ X ◁ f ≫ (ρ_ X).hom := by
      have h : f ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv = ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ f :=
        DrinfeldCenter.halfBraiding_comm e X
      rw [Iso.inv_comp_eq, ← cancel_mono (ρ_ X).inv, Category.assoc, h]
      simp
    have hff : f ≫ f = f := ((DrinfeldCenter.forget C).map_comp e e).symm.trans (congrArg _ he)
    exact (CentralSummand.eq_zero_or_eq_id_of_isIndecomposable hC hff hf).imp
      (fun h => (DrinfeldCenter.forget C).map_injective h)
      fun h => (DrinfeldCenter.forget C).map_injective h

/-- Over an algebraically closed field the centre of an indecomposable finite tensor category is a
tensor category when it is locally finite. -/
theorem FinTensorCat.isTensor_centre (C : FinTensorCat.{w, v, u} k)
    (hC : MonoidalCategory.IsIndecomposable C.carrier)
    [h : IsLocallyFinite k (DrinfeldCenter.linearMonoidalCat k C.carrier)] :
    IsTensor k (DrinfeldCenter.linearMonoidalCat k C.carrier) := by
  obtain ⟨_⟩ := C.rigid
  have := IsLocallyFinite.hasFiniteBiproducts k C.carrier
  have := hasBinaryBiproducts_of_finite_biproducts C.carrier
  have := SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite k (C := C.carrier)
  have : IsLocallyFinite k (DrinfeldCenter C.carrier) := h
  exact isTensor_drinfeldCenter_of_isIndecomposable hC

end TensorCat
