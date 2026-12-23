/-
Graded vector spaces on two elements as crossed extensions of vector spaces.
-/
import Canon.Lemmas.TensorCat.GCrossed.OfBraidedVecG
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.Semion
import Canon.TensorCat.Picard.CrossedExtension

/-!
# `Vec_{ℤ/2}` as an extension of vector spaces

For an abelian 3-cocycle `ζ` on a finite abelian group `A` the category `Vec_A^ζ`, graded by `A`
itself with trivial action, is a braided `A`-crossed extension of its component of degree `1`,
which consists of the sums of copies of the unit.

* `TensorCat.VecG.selfExtension ζ`: this extension.
* `TensorCat.VecG.exists_extension_vecZModTwo`: for the semion cocycle on `ℤ/2`, the object of
  the non-trivial degree squares to the unit and braids with itself by `i`, while every object of
  the trivial component is supported in degree `1`.
-/

noncomputable section

open CategoryTheory MonoidalCategory groupCohomology groupCohomology.mulAbelianCocycles₃

namespace TensorCat.VecG

variable {A : Type} [CommGroup A] [Finite A] (ζ : mulAbelianCocycles₃ A ℂˣ)

/-- `Vec_A^ζ` as a braided `A`-crossed fusion category, graded by `A`. -/
def selfCrossedFusion : BraidedGCrossedFusion.{0, 0, 0, 1} ℂ A where
  carrier := VecG ℂ (toCocycle ζ)
  crossed := crossedOfHom ζ (MonoidHom.id A)

theorem selfCrossedFusion_isFaithful : (selfCrossedFusion ζ).crossed.grading.IsFaithful :=
  (gradingOfHom_isFaithful_iff (k := ℂ) (ω := toCocycle ζ) (MonoidHom.id A)).2
    Function.surjective_id

/-- `Vec_A^ζ` as an extension of its component of degree `1`. -/
def selfExtension :
    letI := (selfCrossedFusion ζ).crossed.trivialComponentBraided
    BraidedGCrossedExtension ℂ A
      ((selfCrossedFusion ζ).crossed.grading.component 1).FullSubcategory :=
  letI := (selfCrossedFusion ζ).crossed.trivialComponentBraided
  { total := selfCrossedFusion ζ
    isFaithful := selfCrossedFusion_isFaithful ζ
    emb := 𝟭 _
    isTensorFunctor :=
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
    isEquivalence := inferInstance
    map_braiding := fun X Y => by simp }

/-- **The example `Vec_{ℤ/2}`.** -/
theorem exists_extension_vecZModTwo :
    ∃ L : VecG ℂ (toCocycle semion),
      (selfCrossedFusion semion).crossed.grading.component genTwo L ∧
      ¬ (selfCrossedFusion semion).crossed.grading.component 1 L ∧
      Nonempty (L ⊗ L ≅ single ℂ (toCocycle semion) (1 : Multiplicative (ZMod 2))) ∧
      (∀ X : ((selfCrossedFusion semion).crossed.grading.component 1).FullSubcategory,
        ∀ i : X.obj.ι, X.obj.deg i = 1) ∧
      (β_ L L).hom = Complex.I • 𝟙 (L ⊗ L) := by
  refine ⟨single ℂ (toCocycle semion) genTwo, fibre_single (MonoidHom.id _) genTwo, fun h => ?_,
    ⟨(singleTensorIso genTwo genTwo).trans (eqToIso (by rw [genTwo_mul_genTwo]))⟩,
    fun X i => X.property i, ?_⟩
  · exact one_ne_genTwo (h default).symm
  · rw [braiding_single_self, semion_braid, if_pos ⟨rfl, rfl⟩]
    rfl

end TensorCat.VecG

end
