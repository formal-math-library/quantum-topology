/-
The dimension of the category of local modules.
-/
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.Lemmas.TensorCat.WittGroup.LagrangianCenter

/-!
# The dimension of the category of local modules

The Frobenius–Perron dimension of the category of local modules over a condensable algebra, from
that of the category and of the algebra.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory Semisimple MonObj
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u u₁ u₂ u₃

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]

section Package

/-- The dimension of the local modules over an algebra of dimension `d` is that of the category
divided by `d ^ 2`. -/
theorem LocalMod.FPdimCat_mul_FPdim_sq {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsFusion k C] {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsFusion k (LocalMod A)]
    (hC : HasTrivialMugerCenter C) (hA : IsCondensable k A) :
    FPdimCat k (LocalMod A) * FPdim A ^ 2 = FPdimCat k C := by
  have : IsIdempotentComplete C :=
    SemisimpleAbelian.isIdempotentComplete_of_isLocallyFinite (k := k)
  have hP : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  obtain ⟨hZ, -⟩ := ProjMod.isFusion_drinfeldCenter k hA
  have h := (LocalMod.isDeligneProduct_central_prod_centerLift k hC hA).FPdimCat_eq_mul
  have h2 := ProjMod.FPdimCat_drinfeldCenter_mul_FPdim_sq k (C := C) (A := A)
  rw [h] at h2
  refine mul_left_cancel₀ (ne_of_gt (lt_of_lt_of_le one_pos
    (one_le_FPdimCat_of_isFusion k C))) ?_
  rw [← _root_.mul_assoc, h2, sq]

end Package

end TensorCat
