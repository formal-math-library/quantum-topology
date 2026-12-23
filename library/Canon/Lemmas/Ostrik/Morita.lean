/-
Consequences of Ostrik's theorem for categorical Morita equivalence and solvability.
-/
import Canon.Lemmas.Ostrik.Bridge
import Canon.Lemmas.Ostrik.Symmetry
import Canon.Lemmas.Bimod.Transitivity
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.SmallModuleCategory

/-!
# Morita equivalence, algebras and solvability

`TensorCat.IsAlgebraDual k D C`: the category `D` is tensor equivalent to the fusion category
of bimodules over a connected special Frobenius algebra of `C`.

* `TensorCat.isAlgebraDual_of_isMoritaEquivalent` (Ostrik): a fusion category Morita equivalent
  to `C₀` is the category of bimodules over a connected special Frobenius algebra of any model
  of `C₀`.
* `TensorCat.IsMoritaEquivalent.symm_of_isFusion`: categorical Morita equivalence of fusion
  categories is symmetric.
* `TensorCat.IsSolvable.of_isTensorEquivalent'`: solvability passes along tensor equivalences
  between categories whose objects live in different universes.
* `TensorCat.IsSolvable.of_isMoritaEquivalent`, `TensorCat.IsSolvable.of_isMoritaEquivalent_left`:
  solvability passes along categorical Morita equivalences, in both directions.
* `TensorCat.IsAlgebraDual.isSolvable_iff`: the bimodules over a connected special Frobenius
  algebra of `C` form a solvable category exactly when `C` is solvable.
* `TensorCat.IsSolvable.exists_isAlgebraDual`: a solvable fusion category is the category of
  bimodules over a connected special Frobenius algebra of a cyclically nilpotent fusion
  category.
-/

universe w v u u₀ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

/-- `D` is (tensor equivalent to) the bimodules over a connected special Frobenius algebra of
`C`, and these form a fusion category. -/
def IsAlgebraDual (k : Type w) [Field k] (D : Type u₂) [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] : Prop :=
  ∃ (_ : MonoidalPreadditive C) (_ : MonoidalLinear k C) (_ : HasCoequalizers C)
    (_ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X))
    (_ : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)) (B : Mon C),
    IsSpecialFrobenius B.X ∧ Module.finrank k (𝟙_ C ⟶ B.X) = 1 ∧ IsFusion k (BimodCatB B) ∧
      IsTensorEquivalent k D (BimodCatB B)

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- **Ostrik's theorem.** A fusion category `D` Morita equivalent to the fusion category `C₀`
is the category of bimodules over a connected special Frobenius algebra of any model `C` of
`C₀`. -/
theorem isAlgebraDual_of_isMoritaEquivalent {C₀ : Type u₀} [Category.{v} C₀] [Preadditive C₀]
    [Linear k C₀] [MonoidalCategory C₀] [IsFusion k C₀] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    (e : IsTensorEquivalent k C₀ C) {D : Type u₂} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] [IsFusion k D] (h : IsMoritaEquivalent k C₀ D) :
    IsAlgebraDual k D C := by
  obtain ⟨-, -, M₀, _, _, _, _, hM₀, hDM⟩ := h
  obtain ⟨M, _, _, _, _, hM, hDM'⟩ :=
    exists_isExactModuleCategory_of_isTensorEquivalent e.symm hDM
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have hco : HasCoequalizers C := IsMultitensor.hasCoequalizers k C
  have hL := IsMultitensor.preservesColimits_tensorLeft k (C := C)
  have hR := IsMultitensor.preservesColimits_tensorRight k (C := C)
  obtain ⟨A, hfrob, hconn, hA⟩ := exists_isSpecialFrobenius_isTensorEquivalent_bimodCat k hDM'
  exact ⟨hmp, hml, hco, hL, hR, A, hfrob, hconn, hA.symm.isFusion, hA.symm⟩

/-- Categorical Morita equivalence of fusion categories is symmetric. -/
theorem IsMoritaEquivalent.symm_of_isFusion {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] {D : Type u₂} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
    (h : IsMoritaEquivalent k C D) : IsMoritaEquivalent k D C := by
  obtain ⟨C', _, _, _, _, hC', e'⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, max u v, u} k C
  obtain ⟨hmp, hml, hco, hL, hR, B, hfrob, hconn, hfus, hDB⟩ :=
    isAlgebraDual_of_isMoritaEquivalent k e'.symm h
  obtain ⟨M, _, _, _, _, hM, hCM, hss, hfin⟩ :=
    BimodCatB.exists_isExactModuleCategory_symm k B hfrob hconn hfus
  obtain ⟨M₀, _, _, _, _, hM₀, hMM₀⟩ := exists_small_isExactModuleCategory k hDB M hss hfin
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance, M₀, inferInstance, inferInstance, inferInstance,
    inferInstance, hM₀, (e'.symm.trans hCM).trans hMM₀⟩

/-- Solvability passes along tensor equivalences between categories whose objects live in
different universes. -/
theorem IsSolvable.of_isTensorEquivalent' {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] {C' : Type u₂} [Category.{v} C'] [Preadditive C']
    [Linear k C'] [MonoidalCategory C'] (h : IsSolvable k C) (e : IsTensorEquivalent k C' C) :
    IsSolvable k C' := by
  have hC : IsFusion k C := h.1
  have hC' : IsFusion k C' := e.symm.isFusion
  obtain ⟨C'', _, _, _, _, hC'', e''⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, max u₂ v, u₂} k C'
  exact isSolvable_of_hasSolvableAlgebra k C' C'' e''.symm
    (hasSolvableAlgebra_of_isSolvable k C C'' (e.symm.trans e''.symm) h)

/-- A fusion category that is categorically Morita equivalent to a solvable fusion category is
solvable. -/
theorem IsSolvable.of_isMoritaEquivalent {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] {D : Type u₂} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
    (h : IsMoritaEquivalent k C D) (hD : IsSolvable k D) : IsSolvable k C := by
  obtain ⟨C', _, _, _, _, hC', e'⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, max u v, u} k C
  obtain ⟨hmp, hml, hco, hL, hR, B, hfrob, hconn, hfus, hDB⟩ :=
    isAlgebraDual_of_isMoritaEquivalent k e'.symm h
  exact isSolvable_of_hasSolvableAlgebra k C C' e'.symm
    (HasSolvableAlgebra.of_bimodCat k B hfrob hfus
      (hasSolvableAlgebra_of_isSolvable k D (BimodCatB B) hDB hD))

/-- The bimodules over a connected special Frobenius algebra of `C` form a solvable category
exactly when `C` is solvable. -/
theorem IsAlgebraDual.isSolvable_iff {D : Type u₂} [Category.{v} D] [Preadditive D]
    [Linear k D] [MonoidalCategory D] {C : Type (max u v)} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] (h : IsAlgebraDual k D C) :
    IsSolvable k D ↔ IsSolvable k C := by
  obtain ⟨hmp, hml, hco, hL, hR, B, hfrob, hconn, hfus, hDB⟩ := h
  constructor
  · intro hD
    have hDf : IsFusion k D := hD.1
    exact isSolvable_of_hasSolvableAlgebra.{w, v, max u v} k C C (IsTensorEquivalent.refl k C)
      (HasSolvableAlgebra.of_bimodCat k B hfrob hfus
        (hasSolvableAlgebra_of_isSolvable k D (BimodCatB B) hDB hD))
  · intro hC
    obtain ⟨M, _, _, _, _, hM, hCM, -, -⟩ :=
      BimodCatB.exists_isExactModuleCategory_symm k B hfrob hconn hfus
    have hmor : IsMoritaEquivalent k (BimodCatB B) C :=
      ⟨⟨inferInstance, inferInstance⟩, inferInstance, M, inferInstance, inferInstance, inferInstance,
        inferInstance, hM, hCM⟩
    exact (IsSolvable.of_isMoritaEquivalent k hmor hC).of_isTensorEquivalent' k hDB

/-- A fusion category that a solvable fusion category is categorically Morita equivalent to is
solvable. -/
theorem IsSolvable.of_isMoritaEquivalent_left {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] {D : Type u₂} [Category.{v} D]
    [Preadditive D] [Linear k D] [MonoidalCategory D] [IsFusion k D]
    (h : IsMoritaEquivalent k C D) (hC : IsSolvable k C) : IsSolvable k D := by
  obtain ⟨C', _, _, _, _, hC', e'⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, max u v, u} k C
  exact (IsAlgebraDual.isSolvable_iff k (isAlgebraDual_of_isMoritaEquivalent k e'.symm h)).2
    (hC.of_isTensorEquivalent' k e')

/-- A solvable fusion category is the category of bimodules over a connected special Frobenius
algebra of a cyclically nilpotent fusion category. -/
theorem IsSolvable.exists_isAlgebraDual {A : Type u} [Category.{v} A] [Preadditive A]
    [Linear k A] [MonoidalCategory A] (h : IsSolvable k A) :
    ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : Preadditive D) (_ : Linear k D)
      (_ : MonoidalCategory D), IsFusion k D ∧ IsCyclicallyNilpotent k D ∧
        IsAlgebraDual k A D := by
  obtain ⟨hA, N, _, _, _, _, hN, hcyc, hmor⟩ := h
  obtain ⟨D, _, _, _, _, hD, e⟩ :=
    exists_small_isFusion_isTensorEquivalent.{w, v, max u v, u} k N
  exact ⟨D, inferInstance, inferInstance, inferInstance, inferInstance, hD,
    IsCyclicallyNilpotent.of_isTensorEquivalent k hcyc e.symm,
    isAlgebraDual_of_isMoritaEquivalent k e.symm (IsMoritaEquivalent.symm_of_isFusion k hmor)⟩

end TensorCat
