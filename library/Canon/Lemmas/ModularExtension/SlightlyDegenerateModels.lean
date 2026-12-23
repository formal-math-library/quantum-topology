/-
Slightly degenerate pointed models, their global dimensions and embeddings, used to test
minimal modular extensions of slightly degenerate braided fusion categories.
-/
import Canon.Lemmas.ModularExtension.MugerMinimal
import Canon.Lemmas.ModularExtension.ToricSqExtension
import Canon.Lemmas.TensorCat.Equivalence.GlobalDim
import Canon.Lemmas.TensorCat.MugerCenterDim
import Canon.Lemmas.TensorCat.SlightlyDegenerate
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# Slightly degenerate categories: dimension of the Müger centre, fermions, pointed models

General facts:

* `TensorCat.braiding_self_eq_neg_id_of_braided`: a braided additive functor sends an object
  with self-braiding `-𝟙` to such an object.
* `TensorCat.IsSlightlyDegenerate.globalDim_mugerCenter`: the Müger centre of a slightly
  degenerate braided fusion category over the complex numbers has global dimension `2`.
* `TensorCat.IsSlightlyDegenerate.exists_fermion_not_mugerCenter_map`: a braided additive
  functor from a slightly degenerate category to a braided fusion category with trivial Müger
  centre sends the transparent fermion to an object that is not transparent.

Pointed models:

* `TensorCat.VecG.isSlightlyDegenerate_sVec`, `TensorCat.VecG.isSlightlyDegenerate_sVecToric`:
  the model of super vector spaces and its product with the toric code are slightly
  degenerate.
* `TensorCat.VecG.not_isSlightlyDegenerate_one`: the graded vector spaces of a finite abelian
  group with the exchange of the factors as braiding are not slightly degenerate.
* `TensorCat.VecG.repToToric`, `TensorCat.VecG.sVecToToricSq`: the embedding of the
  `ℤ/2`-graded vector spaces with trivial braiding in the toric code, along the first factor,
  and of super vector spaces in the square of the toric code.
* `TensorCat.VecG.globalDim_sVecToric`, `TensorCat.VecG.globalDim_toricSq`: the values `8` and
  `16`.
-/

universe w v v₁ v₂ u u₁ u₂

open CategoryTheory MonoidalCategory

namespace TensorCat

/-- A braided additive functor sends an object whose self-braiding is `-𝟙` to an object whose
self-braiding is `-𝟙`. -/
theorem braiding_self_eq_neg_id_of_braided {C : Type u₁} [Category.{v₁} C] [Preadditive C]
    [MonoidalCategory C] [BraidedCategory C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    [MonoidalCategory D] [BraidedCategory D] (F : C ⥤ D) [F.Braided] [F.Additive] (X : C)
    (h : (β_ X X).hom = -𝟙 (X ⊗ X)) :
    (β_ (F.obj X) (F.obj X)).hom = -𝟙 (F.obj X ⊗ F.obj X) := by
  have h1 := F.map_braiding X X
  rw [h, F.map_neg, F.map_id] at h1
  calc (β_ (F.obj X) (F.obj X)).hom
      = (Functor.LaxMonoidal.μ F X X ≫ Functor.OplaxMonoidal.δ F X X) ≫
          (β_ (F.obj X) (F.obj X)).hom ≫
            Functor.LaxMonoidal.μ F X X ≫ Functor.OplaxMonoidal.δ F X X := by
        rw [Functor.Monoidal.μ_δ, Category.id_comp, Category.comp_id]
    _ = Functor.LaxMonoidal.μ F X X ≫
          (Functor.OplaxMonoidal.δ F X X ≫ (β_ (F.obj X) (F.obj X)).hom ≫
            Functor.LaxMonoidal.μ F X X) ≫ Functor.OplaxMonoidal.δ F X X := by
        simp only [Category.assoc]
    _ = -𝟙 _ := by
        rw [← h1, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
          Functor.Monoidal.μ_δ]

section Complex

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C]

/-- The Müger centre of a slightly degenerate braided fusion category over the complex
numbers has global dimension `2`, the global dimension of the category of super vector
spaces. -/
theorem IsSlightlyDegenerate.globalDim_mugerCenter [RightRigidCategory C]
    (h : IsSlightlyDegenerate ℂ C) :
    globalDim ℂ (mugerCenter C).FullSubcategory = 2 := by
  obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h
  have := isFusion_mugerCenter ℂ (C := C)
  have : IsFusion ℂ (SuperVec ℂ).1 := VecG.isFusion
  let _ : RightRigidCategory (SuperVec ℂ).1 := inferInstanceAs (RightRigidCategory
    (VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))))
  rw [← globalDim_eq_of_equivalence ℂ F]
  exact VecG.globalDim_sVec

/-- A braided additive functor from a slightly degenerate braided fusion category to a braided
fusion category with trivial Müger centre does not keep the fermion transparent: some
transparent object of the source with self-braiding `-𝟙` has an image that is not
transparent. -/
theorem IsSlightlyDegenerate.exists_fermion_not_mugerCenter_map {M : Type u₂}
    [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M] [BraidedCategory M]
    [IsFusion ℂ M] (h : IsSlightlyDegenerate ℂ C) (hM : HasTrivialMugerCenter M) (ι : C ⥤ M)
    [ι.Braided] [ι.Additive] :
    ∃ δ : C, mugerCenter C δ ∧ (β_ δ δ).hom = -𝟙 (δ ⊗ δ) ∧ ¬ mugerCenter M (ι.obj δ) := by
  obtain ⟨δ, hδ, hβ, ⟨t⟩, -⟩ := h.exists_fermion
  refine ⟨δ, hδ, hβ, fun hι => ?_⟩
  exact not_hasTrivialMugerCenter_of_fermion (k := ℂ) two_ne_zero hι
    (braiding_self_eq_neg_id_of_braided ι δ hβ)
    ((Functor.Monoidal.μIso ι δ δ) ≪≫ ι.mapIso t ≪≫ (Functor.Monoidal.εIso ι).symm) hM

end Complex

namespace VecG

open groupCohomology

section Models

variable (k : Type) [Field k]

/-- The model of super vector spaces is slightly degenerate: all its objects are transparent,
so that it is its own Müger centre. -/
theorem isSlightlyDegenerate_sVec :
    IsSlightlyDegenerate k (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k))) :=
  isBraidedEquivalent_mugerCenter k
    (VecG k (mulAbelianCocycles₃.toCocycle (sVecCocycle k)))
    fun _ => by rw [mugerCenter_sVec]; trivial

/-- When `2 ≠ 0`, the product of super vector spaces and the toric code is slightly
degenerate: its transparent objects are those of the first factor. -/
theorem isSlightlyDegenerate_sVecToric (h2 : (2 : k) ≠ 0) :
    IsSlightlyDegenerate k (VecG k (mulAbelianCocycles₃.toCocycle (sVecToricCocycle k))) := by
  have := pushforward_sVecToSVecToric_full k
  exact (isBraidedEquivalent_mugerCenter_of_essImage k
    (pushforward (sVecToSVecToric k).toCocycleHom) (essImage_sVecToSVecToric k h2)).symm

/-- When `2 ≠ 0`, the graded vector spaces of a finite abelian group with the exchange of the
two factors as braiding are not slightly degenerate: no object has self-braiding `-𝟙` and
tensor square the unit object. -/
theorem not_isSlightlyDegenerate_one (h2 : (2 : k) ≠ 0) (G : Type) [CommGroup G] [Finite G] :
    ¬ IsSlightlyDegenerate k
      (VecG k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))) := by
  intro h
  obtain ⟨X, hX, hβ, he, -⟩ := h.exists_fermion
  exact not_exists_transparent_fermion h2 (fun _ _ => rfl) ⟨X, hX, hβ, he⟩

end Models

section Embeddings

variable (k : Type*) [CommRing k]

/-- The embedding `a ↦ (a, 0)` of the `ℤ/2`-graded vector spaces with the exchange of the two
factors as braiding in the toric code: the braiding `(-1)^(a b')` of the toric code is
trivial on the first factor. -/
def repToToric :
    AbelianCocycleHom (1 : mulAbelianCocycles₃ (Multiplicative (ZMod 2)) kˣ) (toricCocycle k)
    where
  toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.inl (ZMod 2) (ZMod 2))
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change zsign k (a.toAdd * 0) = 1
    rw [mul_zero, zsign_zero]

/-- The embedding along the first factor of the toric code is injective on degrees. -/
theorem repToToric_injective : Function.Injective (repToToric k).toMonoidHom := fun _ _ h =>
  Multiplicative.toAdd.injective (congrArg (fun p => (Multiplicative.toAdd p).1) h)

/-- The embedding `a ↦ (a, a, 0, 0)` of the model of super vector spaces in the square of the
toric code: the diagonal embedding in the first factor. -/
def sVecToToricSq : AbelianCocycleHom (sVecCocycle k) (toricSqCocycle k) where
  toMonoidHom := AddMonoidHom.toMultiplicative
    ((AddMonoidHom.id (ZMod 2)).prod ((AddMonoidHom.id (ZMod 2)).prod 0))
  map_cocycle _ _ _ := rfl
  map_braid a b := by
    change zsign k (a.toAdd * b.toAdd + 0 * 0) = zsign k (a.toAdd * b.toAdd)
    rw [mul_zero, add_zero]

/-- The embedding of super vector spaces in the square of the toric code is injective on
degrees. -/
theorem sVecToToricSq_injective : Function.Injective (sVecToToricSq k).toMonoidHom :=
  fun _ _ h =>
    Multiplicative.toAdd.injective (congrArg (fun p => (Multiplicative.toAdd p).1) h)

end Embeddings

/-- The product of super vector spaces and the toric code has global dimension `8`. -/
theorem globalDim_sVecToric :
    globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))) = 8 := by
  rw [globalDim_eq_card]
  simp

/-- The square of the toric code has global dimension `16`. -/
theorem globalDim_toricSq :
    globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))) = 16 := by
  rw [globalDim_eq_card]
  simp

end VecG

end TensorCat
