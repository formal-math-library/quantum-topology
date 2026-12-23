/-
Categorical Morita equivalence of fusion categories is an equivalence relation.
-/
import Canon.Lemmas.Bimod.UnderlyingFrobenius
import Canon.Lemmas.Bimod.UnderlyingMonoidal
import Canon.Lemmas.Ostrik.Main
import Canon.Lemmas.Ostrik.Symmetry
import Canon.Lemmas.TensorCat.MoritaRefl
import Canon.Lemmas.TensorCat.MoritaUniverse

/-!
# Categorical Morita equivalence of fusion categories

For fusion categories over an algebraically closed field, with objects and morphisms in
arbitrary universes, categorical Morita equivalence is the relation of being the category of
bimodules over a separable algebra, and it is an equivalence relation.

* `TensorCat.isMoritaEquivalent_bimodCat`: a fusion category `C` is Morita equivalent to the
  category of bimodules over a separable algebra of `C`, when these form a tensor category.
* `TensorCat.IsMoritaEquivalent.exists_isSpecialFrobenius`: a fusion category Morita equivalent
  to `C` is tensor equivalent to the category of bimodules over a connected special Frobenius
  algebra of `C` (a theorem of Ostrik).
* `TensorCat.isMoritaEquivalent_iff_exists_isSeparableAlgebra`: the two together.
* `TensorCat.IsMoritaEquivalent.symm`: symmetry.
* `TensorCat.IsMoritaEquivalent.trans`: transitivity.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable {k : Type w} [Field k]

section Algebra

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C] [MonoidalPreadditive C] [MonoidalLinear k C] [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]

/-- A fusion category `C` is Morita equivalent to every tensor category that is tensor
equivalent to the category of bimodules over a separable algebra of `C`: the right modules of
the algebra form an exact module category over `C` whose dual category is the category of
bimodules with the opposite tensor product. -/
theorem isMoritaEquivalent_bimodCat (hD : IsTensor k D) (A : Mon C)
    (hsep : IsSeparableAlgebra A.X) (h : IsTensorEquivalent k D (BimodCatB A)) :
    IsMoritaEquivalent k C D := by
  obtain ⟨M, _, _, _, _, hM, hAM, -, -⟩ := BimodCatB.exists_isExactModuleCategory k A hsep
  exact IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion hD M (h.trans hAM)

/-- **Ostrik's theorem.** A fusion category `D` that is Morita equivalent to a fusion category
`C` over an algebraically closed field is tensor equivalent to the category of bimodules over
a connected special Frobenius algebra of `C`. -/
theorem IsMoritaEquivalent.exists_isSpecialFrobenius [IsAlgClosed k] [IsFusion k D]
    (h : IsMoritaEquivalent k C D) :
    ∃ A : Mon C, IsSpecialFrobenius A.X ∧ Module.finrank k (𝟙_ C ⟶ A.X) = 1 ∧
      IsTensorEquivalent k D (BimodCatB A) := by
  obtain ⟨-, -, M, _, _, _, _, hM, hDM⟩ := h
  obtain ⟨A, hfrob, hconn, hAD⟩ := exists_isSpecialFrobenius_isTensorEquivalent_bimodCat k hDM
  exact ⟨A, hfrob, hconn, hAD.symm⟩

/-- Fusion categories `C` and `D` over an algebraically closed field are Morita equivalent if
and only if `D` is tensor equivalent to the category of bimodules over a separable algebra of
`C`. -/
theorem isMoritaEquivalent_iff_exists_isSeparableAlgebra [IsAlgClosed k] [IsFusion k D] :
    IsMoritaEquivalent k C D ↔
      ∃ A : Mon C, IsSeparableAlgebra A.X ∧ IsTensorEquivalent k D (BimodCatB A) := by
  constructor
  · intro h
    obtain ⟨A, hfrob, -, hDA⟩ := h.exists_isSpecialFrobenius
    exact ⟨A, hfrob.isSeparableAlgebra, hDA⟩
  · rintro ⟨A, hsep, hDA⟩
    exact isMoritaEquivalent_bimodCat inferInstance A hsep hDA

end Algebra

section Relation

variable [IsAlgClosed k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [IsFusion k C]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [IsFusion k D]

/-- Categorical Morita equivalence of fusion categories over an algebraically closed field is
symmetric, whatever the universes of the two categories: if `D` is the category of bimodules
over a connected special Frobenius algebra `B` of `C`, then `C` is the dual category of `D`
with respect to the left `B`-modules. -/
theorem IsMoritaEquivalent.symm (h : IsMoritaEquivalent k C D) : IsMoritaEquivalent k D C := by
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have hco : HasCoequalizers C := IsMultitensor.hasCoequalizers k C
  have hL := IsMultitensor.preservesColimits_tensorLeft k (C := C)
  have hR := IsMultitensor.preservesColimits_tensorRight k (C := C)
  obtain ⟨B, hfrob, hconn, hDB⟩ := h.exists_isSpecialFrobenius
  have hfus : IsFusion k (BimodCatB B) := hDB.isFusion
  obtain ⟨N, _, _, _, _, hN, hCN, -, -⟩ :=
    BimodCatB.exists_isExactModuleCategory_symm k B hfrob hconn hfus
  obtain ⟨N', _, _, _, _, hN', hCN'⟩ :=
    exists_isExactModuleCategory_of_isTensorEquivalent hDB hCN
  exact IsMoritaEquivalent.of_isExactModuleCategory_of_isFusion inferInstance N' hCN'

variable {E : Type u₃} [Category.{v₃} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [IsFusion k E]

/-- Categorical Morita equivalence of fusion categories over an algebraically closed field is
transitive, whatever the universes of the three categories: if `D` is the category of
bimodules over an algebra `A` of `C` and `E` is the category of bimodules over an algebra of
`D`, then `E` is the category of bimodules over the underlying algebra of `C`. -/
theorem IsMoritaEquivalent.trans (h₁ : IsMoritaEquivalent k C D)
    (h₂ : IsMoritaEquivalent k D E) : IsMoritaEquivalent k C E := by
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have hco : HasCoequalizers C := IsMultitensor.hasCoequalizers k C
  have hL := IsMultitensor.preservesColimits_tensorLeft k (C := C)
  have hR := IsMultitensor.preservesColimits_tensorRight k (C := C)
  obtain ⟨A, hfrobA, -, hDA⟩ := h₁.exists_isSpecialFrobenius
  have hfusA : IsFusion k (BimodCatB A) := hDA.isFusion
  have hmpA : MonoidalPreadditive (BimodCatB A) := IsMultitensor.monoidalPreadditiveB k
  have hmlA : MonoidalLinear k (BimodCatB A) := IsMultitensor.monoidalLinear
  have hcoA : HasCoequalizers (BimodCatB A) := IsMultitensor.hasCoequalizers k (BimodCatB A)
  have hLA := IsMultitensor.preservesColimits_tensorLeft k (C := BimodCatB A)
  have hRA := IsMultitensor.preservesColimits_tensorRight k (C := BimodCatB A)
  obtain ⟨-, -, M, _, _, _, _, hM, hEM⟩ := h₂
  obtain ⟨M', _, _, _, _, hM', hEM'⟩ :=
    exists_isExactModuleCategory_of_isTensorEquivalent hDA.symm hEM
  obtain ⟨B, hfrobB, -, hBE⟩ := exists_isSpecialFrobenius_isTensorEquivalent_bimodCat k hEM'
  have hfrob : IsSpecialFrobenius (Bimod.underlyingMon B).X :=
    isSpecialFrobenius_underlyingMon hfrobA B hfrobB
  exact isMoritaEquivalent_bimodCat inferInstance (Bimod.underlyingMon B)
    hfrob.isSeparableAlgebra
    (hBE.symm.trans (BimodCatB.isTensorEquivalent_underlyingMon k A hfusA B))

end Relation

end TensorCat
