/-
A Drinfeld centre has a Lagrangian algebra.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.DrinfeldCenter.Regular
import Canon.Lemmas.TensorCat.CentralAlgebra.Central
import Canon.Lemmas.TensorCat.CentralAlgebra.Dimension
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.TensorCat.BraidedEquivalence

/-!
# A Drinfeld centre has a Lagrangian algebra

* `TensorCat.DrinfeldCenter.exists_forget_map_ne_zero`: the forgetful functor of the centre of a
  fusion category is surjective: every simple object receives a non-zero morphism from the
  underlying object of an object of the centre.
* `TensorCat.exists_condensable_FPdim_sq_eq_of_center`: a braided fusion category braided
  equivalent to the Drinfeld centre of a fusion category has a connected étale algebra `A` with
  `FPdim(A)² = FPdim(C)`: the value at `𝟙` of the right adjoint of the composite with the
  forgetful functor (Davydov, Müger, Nikshych and Ostrik, Proposition 4.8).
-/

universe w v u v' u'

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]

namespace DrinfeldCenter

include k in
/-- Every simple object of a fusion category receives a non-zero morphism from the underlying
object of some object of the Drinfeld centre. -/
theorem exists_forget_map_ne_zero [CharZero k] {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]
    (Y : D) [Simple Y] :
    ∃ (Z : DrinfeldCenter D) (f : (forget D).obj Z ⟶ Y), f ≠ 0 := by
  classical
  have hZ : IsFusion k (DrinfeldCenter D) := isFusion_of_isFusion_of_charZero k
  have hsplit : ∀ X : D, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X :=
    IsLocallyFinite.exists_eq_smul_id_of_simple k
  have := IsLocallyFinite.hasKernels k D
  have := fun X Y : D => IsLocallyFinite.finite_hom (k := k) X Y
  let _ : Fintype (SimpleClass D) :=
    @Fintype.ofFinite _ (SimpleClass.finite_of_isFiniteAbelian k D)
  let _ : Fintype (SimpleClass (DrinfeldCenter D)) :=
    @Fintype.ofFinite _ (SimpleClass.finite_of_isFiniteAbelian k _)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Y
  let y := SimpleClass.mk Y
  have hpos : 0 < ∑ z : SimpleClass (DrinfeldCenter D),
      CenterInduction.forgetMult k z y * CenterInduction.forgetMult k z y := by
    rw [CenterInduction.sum_forgetMult_mul_forgetMult']
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _)
      ⟨SimpleClass.unit k D, Finset.mem_univ _, ?_⟩
    refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_univ _, ?_⟩
    rw [SimpleClass.dual_unit, SimpleClass.fusionCoeff_unit_left k hsplit,
      SimpleClass.fusionCoeff_unit_right k hsplit, if_pos rfl]
    decide
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have h1 : CenterInduction.forgetMult k z y ≠ 0 := fun h0 => hz (by rw [h0, Nat.zero_mul])
  rw [CenterInduction.forgetMult, finrank_hom_comm_of_isSemisimple] at h1
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.1 (Nat.pos_of_ne_zero h1)
  exact ⟨z.out, f ≫ e.hom, fun h0 => hf ((cancel_mono e.hom).1 (h0.trans zero_comp.symm))⟩

end DrinfeldCenter

include k in
/-- A braided fusion category that is braided equivalent to the Drinfeld centre of a fusion
category has a connected étale algebra whose dimension squares to that of the category. -/
theorem exists_condensable_FPdim_sq_eq_of_center [CharZero k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]
    {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [MonoidalPreadditive D] [MonoidalLinear k D] [IsFusion k D]
    (h : IsBraidedEquivalent k C (DrinfeldCenter D)) :
    ∃ (A : C) (_ : MonObj A), IsCondensable k A ∧ FPdim A ^ 2 = FPdimCat k C := by
  have hZ : IsFusion k (DrinfeldCenter D) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hdim : FPdimCat k C = FPdimCat k D ^ 2 :=
    (FPdimCat_eq_of_isTensorEquivalent k h.isTensorEquivalent).trans
      (DrinfeldCenter.FPdimCat_eq_sq k)
  obtain ⟨G, hG, hGt, hGe⟩ := h
  have := hGt.additive
  have := hGt.linear
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  let F := G ⋙ DrinfeldCenter.forget D
  obtain ⟨A, _, hA, hAdim⟩ := exists_condensable_of_central k G
  refine ⟨A, inferInstance, hA, ?_⟩
  have hFA : FPdimCat k C = FPdimCat k D * FPdim A :=
    FPdimCat_eq_mul_FPdim_of_surjective k F A hAdim fun Y _ => by
      obtain ⟨Z, f, hf⟩ := DrinfeldCenter.exists_forget_map_ne_zero k Y
      let i := (DrinfeldCenter.forget D).mapIso (G.objObjPreimageIso Z)
      exact ⟨G.objPreimage Z, i.hom ≫ f,
        fun h0 => hf ((cancel_epi i.hom).1 (h0.trans comp_zero.symm))⟩
  have hD : (1 : ℝ) ≤ FPdimCat k D := one_le_FPdimCat_of_isFusion k D
  rw [hFA, sq]
  rw [hFA, sq] at hdim
  rw [mul_left_cancel₀ (by linarith) hdim]

end TensorCat
