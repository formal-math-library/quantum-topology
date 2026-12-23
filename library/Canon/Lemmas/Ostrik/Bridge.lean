/-
A solvable fusion category has a solvable algebra.
-/
import Canon.Lemmas.Ostrik.Main
import Canon.Lemmas.Bimod.SolvableAlgebra
import Canon.TensorCat.Solvable

/-!
# Solvable fusion categories have solvable algebras

A solvable fusion category `C₀` is categorically Morita equivalent to a cyclically nilpotent
fusion category `D`: the category `D` is the dual of `C₀` with respect to an exact module
category. By Ostrik's theorem `D` is then the category of bimodules over a special Frobenius
algebra of any model `C` of `C₀`, so that `C` has a solvable algebra. This is the converse of
`TensorCat.isSolvable_of_hasSolvableAlgebra`.

* `TensorCat.hasSolvableAlgebra_of_isSolvable`: the statement.
-/

universe w v u u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k]

/-- A model `C` of a solvable fusion category `C₀` has a solvable algebra: a special Frobenius
algebra whose category of bimodules is a cyclically nilpotent fusion category. -/
theorem hasSolvableAlgebra_of_isSolvable (C₀ : Type u) [Category.{v} C₀] [Preadditive C₀]
    [Linear k C₀] [MonoidalCategory C₀] [IsFusion k C₀] (C : Type u₂) [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    (e : IsTensorEquivalent k C₀ C) (h : IsSolvable k C₀) : HasSolvableAlgebra k C := by
  obtain ⟨-, D, _, _, _, _, hD, hcyc, -, -, M₀, _, _, _, _, hM₀, hDM⟩ := h
  obtain ⟨M, _, _, _, _, hM, hDM'⟩ :=
    exists_isExactModuleCategory_of_isTensorEquivalent e.symm hDM
  have hmp : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB k
  have hml : MonoidalLinear k C := IsMultitensor.monoidalLinear
  have hco : HasCoequalizers C := IsMultitensor.hasCoequalizers k C
  have hL := IsMultitensor.preservesColimits_tensorLeft k (C := C)
  have hR := IsMultitensor.preservesColimits_tensorRight k (C := C)
  obtain ⟨A, hfrob, -, hA⟩ := exists_isSpecialFrobenius_isTensorEquivalent_bimodCat k hDM'
  exact ⟨hmp, hml, hco, hL, hR, A, hfrob, hA.symm.isFusion,
    IsCyclicallyNilpotent.of_isTensorEquivalent k hcyc hA.symm⟩

end TensorCat
