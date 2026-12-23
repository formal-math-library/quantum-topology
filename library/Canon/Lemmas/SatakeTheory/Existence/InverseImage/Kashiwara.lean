import Canon.ClassicalLanglands.DModule.PushforwardModule
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.DerivedHom
import Canon.Lemmas.SatakeTheory.Existence.InverseImage.EmbeddingUnit
import Canon.Lemmas.SatakeTheory.IndProper.ClosedImmersion.Comparison

/-!
# The inverse image of a direct image along a closed immersion

For a closed immersion `g` of smooth schemes the extraordinary inverse image of the direct image of
a D-module is the module, naturally in all D-modules.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Mustaţă, D-modules and singularities, Theorem 6.20, Proposition 6.24; Miličić, Lectures
on Algebraic Theory of D-Modules, Theorem 8.13.

## Main results

* `SatakeTheory.nonempty_pushforwardDModule_shriekPullback_iso`.
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands DerivedCategory SatakeTheory.ClosedImmersion

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] (g : X ⟶ Y) [IsClosedImmersion g.left]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Kashiwara's equivalence**: the extraordinary inverse image of a direct image. -/
theorem nonempty_pushforwardDModule_shriekPullback_iso (n : ℤ) :
    Nonempty (pushforwardDModule g ⋙ singleFunctor _ n ⋙ shriekPullback g ≅
      singleFunctor _ n) := by
  obtain ⟨e⟩ := SixOperations.nonempty_minusEmbeddingRestrictionShriekIso g
    (functionSetting_isSheaf g) (isPresentedByPullbacks_transferBimoduleLeft g)
    fun p _ => nonempty_isoOn_topBimodule_of_isClosedImmersion g p
  exact nonempty_embeddingImage_comp_iso g.left.isClosedEmbedding
    (isAnnihilated_sheafTensor_transferBimoduleLeft g)
    (isStalkFlat_transferBimoduleLeft_of_isClosedImmersion g)
    (isKashiwaraNear_transferBimoduleLeft g) e n

end SatakeTheory
