/-
The dual of a fusion 2-category along an algebra as large as the endomorphisms of the unit.
-/
import Canon.CategoryTheory.Monoidal.Fusion.Tannakian.Symmetric
import Canon.Lemmas.DrinfeldCenter.EmbeddingClass
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.CondensableDual
import Canon.Lemmas.TensorCat.FPdimCatOne
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.VecFusion

/-!
# Condensing all Tannakian point particles

The fibre functor of a Tannakian fusion category is represented by a condensable algebra, whose
dimension is that of the category. In a fusion 2-category, condensing an algebra as large as the
endomorphisms of the unit leaves only the identity: the endomorphisms of the unit of the dual lie
in the centre of a fusion category, whose dimension is now one.

* `FarTopology.Fusion.exists_isCondensable_of_isTannakian`: the algebra.
* `FarTopology.Fusion.exists_dual_of_FPdimCat_le`: the dual.
-/

universe w₀ w v u

open CategoryTheory MonoidalCategory Limits TensorCat

namespace FarTopology.Fusion

/-- A Tannakian fusion category has a condensable algebra of the dimension of the category. -/
theorem exists_isCondensable_of_isTannakian {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [BraidedCategory C] [IsFusion k C] (h : IsTannakian k C) :
    ∃ (A : C) (_ : MonObj A), IsCondensable k A ∧ FPdimCat k C = FPdim A := by
  obtain ⟨G, _, _, e, _, _⟩ := h
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have : IsFusion k (FGModuleCat.{w} k) := fgModuleCat_isFusion
  let F : C ⥤ FGModuleCat.{w} k := e.functor ⋙ Action.forget _ _
  let Φ := F ⋙ DrinfeldCenter.ofBraided (FGModuleCat.{w} k)
  have : (Φ ⋙ DrinfeldCenter.forget _).Additive := inferInstanceAs F.Additive
  have : (Φ ⋙ DrinfeldCenter.forget _).Linear k := inferInstanceAs (F.Linear k)
  obtain ⟨A, _, hA, hdim⟩ := exists_condensable_of_central k Φ
  have h1 := FrobeniusPerron.FPdimCat_fgModuleCat k
  refine ⟨A, inferInstance, hA, ?_⟩
  rw [FPdimCat_eq_mul_FPdim_of_surjective k F A hdim fun Y _ => ?_, h1, one_mul]
  obtain ⟨i⟩ := nonempty_iso_unit_of_FPdimCat_eq_one k h1 Y
  let j := i ≪≫ Functor.Monoidal.εIso F
  exact ⟨𝟙_ C, j.inv, fun h => id_nonzero Y (by rw [← j.hom_inv_id, h, comp_zero])⟩

open Bicategory HigherFusion HigherFusion.Reduction FurtherProofs.EmergentFermions

/-- **The dual along an algebra as large as the endomorphisms of the unit** is a fusion 2-category
whose unit has no simple endomorphism but the identity. -/
theorem exists_dual_of_FPdimCat_le {M : Type u} [Bicategory.{w, v} M] {k : Type w₀} [Field k]
    [IsAlgClosed k] [CharZero k] [∀ a b : M, Preadditive (a ⟶ b)]
    [∀ a b : M, CategoryTheory.Linear k (a ⟶ b)] [LocallyLinear k M] {MC : MonoidalBicategory M}
    (hM : IsFusionTwoCategory k MC)
    (θ : MC.tensorUnit.lApp MC.tensorUnit.unit ≅ MC.tensorUnit.rApp MC.tensorUnit.unit)
    (L : EndMonoidal MC.tensorUnit.unit) [MonObj L]
    (hL : letI := UnitBraiding.endSwapBraided MC.tensorUnit θ; IsCondensable k L)
    (h : haveI := isFusion_endUnit hM; FPdimCat k (EndMonoidal MC.tensorUnit.unit) ≤ FPdim L) :
    ∃ (_ : (algModule MC (monadMul L) (monadUnit L)).IsLinear k)
      (_ : LocallyLinear k (LinearModuleEnd k (algModule MC (monadMul L) (monadUnit L)))),
      IsFusionTwoCategory k
        (LinearModuleEnd.monoidal k (algModule MC (monadMul L) (monadUnit L))) ∧
      ∀ f : (LinearModuleEnd.tensorUnit k (algModule MC (monadMul L) (monadUnit L))).unit ⟶
          (LinearModuleEnd.tensorUnit k (algModule MC (monadMul L) (monadUnit L))).unit,
        Simple f → Nonempty (f ≅ 𝟙 _) := by
  have := isFusion_endUnit hM
  obtain ⟨_, _, _, -, -, -, -, -, hD, E, _, _, _, _, _, -, -, G, _, -, -, _, _, _, hl, hdim, -⟩ :=
    exists_dual_of_isCondensable hM θ L hL
  refine ⟨inferInstance, inferInstance, hD, fun f hf => ?_⟩
  have : IsFusion k (EndMonoidal (LinearModuleEnd.tensorUnit k
    (algModule MC (monadMul L) (monadUnit L))).unit) := isFusion_endUnit hD
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := IsMultitensor.monoidalLinear (k := k) (C := E)
  have := DrinfeldCenter.isFusion_of_isFusion_of_charZero (C := E) k
  have hE : FPdimCat k E = 1 := le_antisymm
    (le_of_mul_le_mul_right ((hdim.trans h).trans_eq (one_mul _).symm)
      (zero_lt_one.trans_le ((one_le_FPdimCat_of_isFusion k _).trans h)))
    (one_le_FPdimCat_of_isFusion k E)
  have : G.Additive := Functor.additive_of_comp_faithful G (DrinfeldCenter.forget E)
  have : G.Linear k := ⟨fun f c => (DrinfeldCenter.forget E).map_injective
    ((hl.map_smul f c).trans ((DrinfeldCenter.forget E).map_smul c _).symm)⟩
  have := simple_map_of_full k G f
  obtain ⟨e⟩ := nonempty_iso_unit_of_FPdimCat_eq_one k
    (by rw [DrinfeldCenter.FPdimCat_eq_sq, hE, one_pow]) (G.obj f)
  exact ⟨G.preimageIso (e ≪≫ Functor.Monoidal.εIso G)⟩

end FarTopology.Fusion
