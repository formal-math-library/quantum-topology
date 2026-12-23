/-
Braided linear monoidal categories generated under finite direct sums by the same braided
category are braided equivalent.
-/
import Canon.Lemmas.CategoryTheory.MatMonoidal.MapMat
import Canon.Lemmas.TensorCat.Functor

/-!
# Uniqueness of the braided additive envelope

Let `L` be a braided monoidal `k`-linear category with bilinear tensor product. A braided
additive envelope of `L` is a braided monoidal `k`-linear category `W` with finite direct sums
and a fully faithful `k`-linear braided monoidal functor `J : L ⥤ W` such that every object of
`W` is a finite direct sum of objects `J l`.

* `TensorCat.isBraidedEquivalent_mat`: a braided monoidal linear category with finite direct
  sums is braided equivalent to its additive envelope `Mat_ W`.
* `TensorCat.isBraidedEquivalent_mat_of_fullyFaithful`: for a braided additive envelope
  `J : L ⥤ W`, the functor `J.mapMat_ : Mat_ L ⥤ Mat_ W` is a braided equivalence.
* `TensorCat.isBraidedEquivalent_of_fullyFaithful_of_biproduct`: two braided additive envelopes
  of `L` are braided equivalent.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] CategoryTheory.Mat_.instMonoidalCategoryStruct_canon
  CategoryTheory.Mat_.instMonoidalCategory_canon TensorCat.matCompletionLinear
  CategoryTheory.Mat_.embeddingFunctorMonoidal CategoryTheory.Mat_.embeddingBraided
  CategoryTheory.Mat_.mapMatMonoidal CategoryTheory.Mat_.mapMatBraided

universe w v u₀ u₁ u₂

namespace TensorCat

section Equivalence

variable {A : Type u₀} [Category.{v} A] [Preadditive A]
  {W : Type u₁} [Category.{v} W] [Preadditive W] [HasFiniteBiproducts W]

omit [HasFiniteBiproducts W] in
/-- Every object of a category is a direct sum of one object: itself. -/
theorem exists_bicone_id (Z : W) :
    ∃ (n : ℕ) (a : Fin n → W) (b : Bicone fun i => (𝟭 W).obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z) :=
  ⟨1, fun _ => Z, biproduct.bicone fun _ : Fin 1 => Z, ⟨biproduct.isBilimit _⟩,
    ⟨biproductUniqueIso fun _ : Fin 1 => Z⟩⟩

variable (W) in
/-- The embedding of a preadditive category with finite direct sums into its additive envelope
is an equivalence. -/
theorem isEquivalence_embedding : (Mat_.embedding W).IsEquivalence := by
  have := matLift_isEquivalence (𝟭 W) exists_bicone_id
  have : (Mat_.embedding W ⋙ matLift (𝟭 W)).IsEquivalence :=
    Functor.isEquivalence_of_iso (embeddingMatLiftIso (𝟭 W)).symm
  exact Functor.isEquivalence_of_comp_right (Mat_.embedding W) (matLift (𝟭 W))

/-- A fully faithful additive functor to a category with finite direct sums, each of whose
objects is a finite direct sum of values of the functor, induces an equivalence of additive
envelopes. -/
theorem isEquivalence_mapMat (J : A ⥤ W) [J.Additive] [J.Full] [J.Faithful]
    (hgen : ∀ Z : W, ∃ (n : ℕ) (a : Fin n → A) (b : Bicone fun i => J.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) : J.mapMat_.IsEquivalence := by
  have := matLift_isEquivalence (𝟭 W) exists_bicone_id
  have := matLift_isEquivalence J hgen
  have : (J.mapMat_ ⋙ matLift (𝟭 W)).IsEquivalence :=
    inferInstanceAs (matLift J).IsEquivalence
  exact Functor.isEquivalence_of_comp_right J.mapMat_ (matLift (𝟭 W))

end Equivalence

section Braided

variable (k : Type w) [Field k]
  {L : Type u₀} [Category.{v} L] [Preadditive L] [Linear k L] [MonoidalCategory L]
  [MonoidalPreadditive L] [BraidedCategory L]
  {W : Type u₁} [Category.{v} W] [Preadditive W] [Linear k W] [MonoidalCategory W]
  [MonoidalPreadditive W] [BraidedCategory W] [HasFiniteBiproducts W]
  {W' : Type u₂} [Category.{v} W'] [Preadditive W'] [Linear k W'] [MonoidalCategory W']
  [MonoidalPreadditive W'] [BraidedCategory W'] [HasFiniteBiproducts W']

variable (W) in
/-- A braided monoidal linear category with finite direct sums is braided equivalent to its
additive envelope. -/
theorem isBraidedEquivalent_mat : IsBraidedEquivalent k W (Mat_ W) := by
  have := Mat_.embedding_linear (C := W) k
  have := isEquivalence_embedding W
  exact ⟨Mat_.embedding W, Mat_.embeddingBraided, IsTensorFunctor.of_isEquivalence _,
    inferInstance⟩

/-- A fully faithful linear braided functor `J : L ⥤ W` to a category with finite direct sums,
each of whose objects is a finite direct sum of values of `J`, induces a braided equivalence
of additive envelopes. -/
theorem isBraidedEquivalent_mat_of_fullyFaithful (J : L ⥤ W) [J.Braided] [J.Additive]
    [J.Linear k] [J.Full] [J.Faithful]
    (hgen : ∀ Z : W, ∃ (n : ℕ) (a : Fin n → L) (b : Bicone fun i => J.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) :
    IsBraidedEquivalent k (Mat_ L) (Mat_ W) := by
  have := isEquivalence_mapMat J hgen
  exact ⟨J.mapMat_, Mat_.mapMatBraided J, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- **Uniqueness of the braided additive envelope.** Let `J : L ⥤ W` and `J' : L ⥤ W'` be fully
faithful linear braided monoidal functors from a braided linear monoidal category `L` to
braided linear monoidal categories with finite direct sums, such that every object of `W` is a
finite direct sum of values of `J` and every object of `W'` one of values of `J'`. Then `W` and
`W'` are braided equivalent. -/
theorem isBraidedEquivalent_of_fullyFaithful_of_biproduct (J : L ⥤ W) [J.Braided] [J.Additive]
    [J.Linear k] [J.Full] [J.Faithful] (J' : L ⥤ W') [J'.Braided] [J'.Additive] [J'.Linear k]
    [J'.Full] [J'.Faithful]
    (hgen : ∀ Z : W, ∃ (n : ℕ) (a : Fin n → L) (b : Bicone fun i => J.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z))
    (hgen' : ∀ Z : W', ∃ (n : ℕ) (a : Fin n → L) (b : Bicone fun i => J'.obj (a i)),
      Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)) :
    IsBraidedEquivalent k W W' :=
  ((isBraidedEquivalent_mat k W).trans
      (isBraidedEquivalent_mat_of_fullyFaithful k J hgen).symm).trans
    ((isBraidedEquivalent_mat_of_fullyFaithful k J' hgen').trans
      (isBraidedEquivalent_mat k W').symm)

end Braided

end TensorCat
