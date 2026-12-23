import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.EssentiallyConstant
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GammaSegalFields
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.SegalSquare

/-!
# Bordisms with a tangential structure are symmetric monoidal

Tangential structures are fields of classes, so they inherit the symmetric monoidal Segal
conditions of bordisms with fields.
-/

open CategoryTheory Opposite

namespace Canon

open Bordism

variable {n : ℕ}

/-- Bordisms with fields of any kind form a symmetric monoidal `n`-fold Segal space. -/
theorem isSymmetricMonoidalNFoldSegalSpace_fieldStructure (D : FieldType n) :
    (StructuredFamily.gammaSpace (fieldStructure D)).IsSymmetricMonoidalNFoldSegalSpace :=
  ⟨fun m ↦ ⟨⟨fun k ↦ kanComplex_fieldStructure D (SegalGamma.mk m, k),
      fun i k ↦ isSegalSpace_direction_fieldStructure (kanComplex_fieldStructure D) m i k⟩,
      fun i k hk ↦ isWeakEquivalence_toZeroAbove_gammaSpace _ m i k hk⟩,
    isWeakEquivalence_segalMap_fieldStructure D⟩

/-- Bordisms with a tangential structure form a symmetric monoidal `n`-fold Segal space. -/
theorem isSymmetricMonoidalNFoldSegalSpace_pBordStructured (P : Type) [TopologicalSpace P]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
    [ContinuousConstSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] :
    (PBordStructured n P).IsSymmetricMonoidalNFoldSegalSpace :=
  have := isIso_ofTangentialStructure (n := n) (P := P)
  (isSymmetricMonoidalNFoldSegalSpace_fieldStructure (structureClassType n P)).of_iso
    (asIso (ofTangentialStructure n P)).symm

/-- Bordisms structured by the frames of a space with an action form a symmetric monoidal
`n`-fold Segal space. -/
theorem isSymmetricMonoidalNFoldSegalSpace_pBordGroupStructured {G : Type} [Group G]
    (χ : G →* Matrix.orthogonalGroup (Fin n) ℝ) (E : Type) [TopologicalSpace E] [MulAction G E]
    [ContinuousConstSMul G E] :
    (PBordGroupStructured χ E).IsSymmetricMonoidalNFoldSegalSpace :=
  isSymmetricMonoidalNFoldSegalSpace_pBordStructured (AssociatedFrame χ E)

end Canon
