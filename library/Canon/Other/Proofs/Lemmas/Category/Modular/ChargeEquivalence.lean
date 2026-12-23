import Canon.Other.Proofs.Category.Modular.CentralCharge
import Canon.Other.Proofs.Lemmas.Category.Modular.BraidedImage

/-!
# The central charge under braided equivalences

A braided equivalence of pre-modular categories with positive dimensions preserves the
multiplicative central charge.
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [BraidedCategory D]
  [RibbonCategory D] [IsFusionCategory ℂ D]

/-- A braided equivalence between categories with positive dimensions preserves the multiplicative
central charge. -/
theorem multiplicativeCentralCharge_eq_of_isEquivalence (hC : HasPositiveDimensions C)
    (hD : HasPositiveDimensions D) (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear ℂ]
    [F.IsEquivalence] : multiplicativeCentralCharge C = multiplicativeCentralCharge D := by
  classical
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have : Finite (SimpleClass D) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have := IsMultifusionCategory.toIsSemisimpleCategory ℂ (C := C)
  have := simple_unit ℂ (C := C)
  have := simple_unit ℂ (C := D)
  obtain ⟨eC⟩ := nonempty_unitClass_iso (k := ℂ) (C := C)
  obtain ⟨eD⟩ := nonempty_unitClass_iso (k := ℂ) (C := D)
  obtain ⟨hg, hd⟩ := gaussSum_and_sphericalDim_of_generating F hC hD fun Y =>
    ⟨F.objPreimage Y, ⟨Retract.ofIso (F.objObjPreimageIso Y).symm⟩⟩
  have hw : imageWeight F (unitClass ℂ D) = 1 := by
    rw [imageWeight, Finset.sum_eq_single (unitClass ℂ C)]
    · rw [multiplicity_congr ℂ (F.mapIso eC ≪≫ (Functor.Monoidal.εIso F).symm ≪≫ eD.symm),
        multiplicity_simple, SimpleClass.mk_rep, if_pos rfl, qdim_unitClass]
      simp
    · intro s _ hs
      have := simple_obj F s.rep
      rw [multiplicity_simple, if_neg, Nat.cast_zero, mul_zero]
      intro h
      obtain ⟨i⟩ := SimpleClass.rep_mk (F.obj s.rep)
      refine hs (SimpleClass.eq_of_iso (F.preimageIso (i.symm ≪≫
        eqToIso (congrArg SimpleClass.rep h) ≪≫ eD ≪≫ Functor.Monoidal.εIso F) ≪≫ eC.symm))
    · simp
  rw [hw, Complex.ofReal_one, one_mul] at hg hd
  rw [multiplicativeCentralCharge, multiplicativeCentralCharge, hg, hd]

end Canon
