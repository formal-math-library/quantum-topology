/-
Modular data carried back along braided equivalences.
-/
import Canon.Lemmas.TensorCat.Equivalence.Modular
import Canon.TensorCat.ModularTensorCategory
import Canon.TensorCat.SameModularData
import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence

/-!
# Modular data carried back along braided equivalences

* `HaveSameModularData.symm`, `HaveSameModularData.trans`: the relation is symmetric and
  transitive.
* `haveSameModularData_of_preservesTwist`: a braided linear equivalence that preserves the twists
  preserves the modular data.
* `IsModularTensorCategory.of_preservesTwist`: it carries modular tensor categories to modular
  tensor categories.
* `exists_twist_of_isBraidedEquivalent`: a category braided equivalent to a modular tensor
  category with a positive twist has such a twist itself, with the same modular data.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]

section Relation

variable [RightRigidCategory C]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θ'' : 𝟭 E ≅ 𝟭 E}

/-- Having the same modular data is symmetric. -/
theorem HaveSameModularData.symm (h : HaveSameModularData k θ θ') :
    HaveSameModularData k θ' θ := by
  obtain ⟨hC, hD, f, hS, hT⟩ := h
  exact ⟨hD, hC, f.symm, fun a b => by rw [← hS, f.apply_symm_apply, f.apply_symm_apply],
    fun a => by rw [← hT, f.apply_symm_apply]⟩

/-- Having the same modular data is transitive. -/
theorem HaveSameModularData.trans (h : HaveSameModularData k θ θ')
    (h' : HaveSameModularData k θ' θ'') : HaveSameModularData k θ θ'' := by
  obtain ⟨hC, -, f, hS, hT⟩ := h
  obtain ⟨-, hE, g, hS', hT'⟩ := h'
  exact ⟨hC, hE, f.trans g, fun a b => (hS' _ _).trans (hS a b), fun a => (hT' _).trans (hT a)⟩

variable (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.IsEquivalence]

/-- A braided linear equivalence that preserves the twists preserves the modular data. -/
theorem haveSameModularData_of_preservesTwist (h : PreservesTwist F θ θ')
    (hθ : IsPremodular k θ) : HaveSameModularData k θ θ' :=
  ⟨hθ, (isPremodular_iff_of_preservesTwist k F h).1 hθ,
    Equiv.ofBijective _ (SimpleClass.map_bijective F), sMatrix_map k F h,
    twistScalar_out_map k F h⟩

omit [IsAlgClosed k] in
/-- A braided linear equivalence that preserves the twists carries a modular tensor category to
one. -/
theorem IsModularTensorCategory.of_preservesTwist (h : PreservesTwist F θ θ')
    (hθ : IsModularTensorCategory k θ) : IsModularTensorCategory k θ' := by
  classical
  obtain ⟨hpre, hfin, hS⟩ := hθ
  let e := SimpleClass.equivOfEquivalence F.asEquivalence
  let _ : Fintype (SimpleClass D) := Fintype.ofEquiv _ e
  refine ⟨(isPremodular_iff_of_preservesTwist k F h).1 hpre, inferInstance, ?_⟩
  rw [← sMatrix_reindex k F h, Matrix.reindex_apply]
  exact (Matrix.isUnit_submatrix_equiv _ _).2 hS

end Relation

/-- A category braided equivalent to a modular tensor category with a positive twist has right
duals and such a twist, with the same rank and the same modular data. -/
theorem exists_twist_of_isBraidedEquivalent
    {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear ℂ D]
    [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D]
    (h : IsBraidedEquivalent ℂ C D) {θ' : 𝟭 D ≅ 𝟭 D} (hmod : IsModularTensorCategory ℂ θ')
    (hpos : IsPositiveTwist (RingHom.id ℂ) θ') :
    ∃ (_ : RightRigidCategory C) (θ : 𝟭 C ≅ 𝟭 C),
      IsModularTensorCategory ℂ θ ∧ IsPositiveTwist (RingHom.id ℂ) θ ∧ rank C = rank D ∧
        HaveSameModularData ℂ θ θ' := by
  obtain ⟨G, hG, ⟨hadd, hlin, -⟩, hE⟩ := h.symm
  obtain ⟨F, hF, -, hFE⟩ := h
  let _ : RightRigidCategory C :=
    rightRigidCategoryOfEquivalence (F := F) F.asEquivalence.toAdjunction
  obtain ⟨θ, hθ⟩ := exists_preservesTwist_of_isEquivalence G θ'
  exact ⟨inferInstance, θ, hmod.of_preservesTwist G hθ,
    (isPositiveTwist_map_iff G hθ).1 hpos, (rank_eq_of_equivalence G.asEquivalence).symm,
    (haveSameModularData_of_preservesTwist G hθ hmod.1).symm⟩

end TensorCat
