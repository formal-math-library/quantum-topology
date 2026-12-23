/-
The embedding of super vector spaces in a super-modular category, and its fermion.
-/
import Canon.Lemmas.ModularExtension.Mext.ProductSide
import Canon.Lemmas.ModularExtension.SlightlyDegenerateModels

/-!
# The copy of super vector spaces in a super-modular category

The Müger centre of a super-modular category `B` is braided equivalent to the category of super
vector spaces.  The inverse of such an equivalence, followed by the inclusion of the Müger
centre, is a braided full embedding `η` of super vector spaces in `B` whose essential image is
the Müger centre.  The image of the fermion under such an embedding is a transparent fermion of
`B`, and the transparent simple objects of `B` are the unit object and this fermion.

* `TensorCat.SVec.fermion_of_embedding`: for a linear braided full embedding `η` of super
  vector spaces in a braided fusion category `B` whose essential image is the Müger centre of
  `B`, the object `η ψ` is transparent, its braiding with itself is `-𝟙`, its tensor square is
  the unit object, and every transparent simple object of `B` is isomorphic to the unit object
  or to `η ψ`.
* `TensorCat.SVec.exists_embedding_of_isBraidedEquivalent`,
  `TensorCat.IsSuperModular.exists_embedding_sVec`: a super-modular category has such an
  embedding.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

section Embedding

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]

/-- Let `η` be a linear braided full embedding of super vector spaces in a braided fusion
category `B` over `ℂ` whose essential image is the Müger centre of `B`, and let `ψ` be the
fermion.  Then `η ψ` is transparent, its braiding with itself is `-𝟙`, its tensor square is
isomorphic to the unit object, and every transparent simple object of `B` is isomorphic to the
unit object or to `η ψ`. -/
theorem SVec.fermion_of_embedding (η : SVec.1 ⥤ B) [η.Braided] [η.Additive] [η.Linear ℂ]
    [η.Full] [η.Faithful] (hη : mugerCenter B = η.essImage) :
    mugerCenter B (η.obj SVec.fermion) ∧
      (β_ (η.obj SVec.fermion) (η.obj SVec.fermion)).hom = -𝟙 _ ∧
      Nonempty (η.obj SVec.fermion ⊗ η.obj SVec.fermion ≅ 𝟙_ B) ∧
      ∀ c : B, Simple c → mugerCenter B c →
        Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ η.obj SVec.fermion) := by
  refine ⟨?_, braiding_self_eq_neg_id_of_braided η _ SVec.braiding_fermion_fermion, ?_, ?_⟩
  · rw [hη]
    exact η.obj_mem_essImage _
  · obtain ⟨t⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
    exact ⟨Functor.Monoidal.μIso η _ _ ≪≫ η.mapIso t ≪≫ (Functor.Monoidal.εIso η).symm⟩
  · intro c hc hcm
    rw [hη] at hcm
    obtain ⟨X, ⟨i⟩⟩ := hcm
    have hX : Simple X := by
      refine simple_of_finrank_end_eq_one ℂ X ?_
      rw [← finrank_hom_map ℂ η X X]
      have hs : Simple (η.obj X) := Simple.of_iso i
      obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := ℂ) (C := B)
      have := fun X Y : B => IsLocallyFinite.finite_hom (k := ℂ) X Y
      exact finrank_endomorphism_simple_eq_one ℂ (η.obj X)
    rcases SVec.nonempty_iso_unit_or_fermion_of_simple X with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
    · exact Or.inl ⟨i.symm ≪≫ η.mapIso φ ≪≫ (Functor.Monoidal.εIso η).symm⟩
    · exact Or.inr ⟨i.symm ≪≫ η.mapIso φ⟩

/-- A braided fusion category whose Müger centre is braided equivalent to super vector spaces
has a linear braided full embedding of super vector spaces with the Müger centre as essential
image. -/
theorem SVec.exists_embedding_of_isBraidedEquivalent
    (h : IsBraidedEquivalent ℂ (mugerCenter B).FullSubcategory SVec.1) :
    ∃ (η : SVec.1 ⥤ B) (_ : η.Braided), η.Additive ∧ η.Linear ℂ ∧ η.Full ∧ η.Faithful ∧
      mugerCenter B = η.essImage := by
  obtain ⟨e, hB, hA, hL⟩ := (isBraidedEquivalent_iff ℂ _ _).1 h
  let _ := inverseBraided e
  have hT := IsTensorFunctor.of_isEquivalence (k := ℂ) e.inverse
  have := hT.1
  have := hT.2.1
  refine ⟨e.inverse ⋙ (mugerCenter B).ι, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, ?_⟩
  ext X
  constructor
  · intro hX
    exact ⟨e.functor.obj ⟨X, hX⟩,
      ⟨(mugerCenter B).ι.mapIso (e.unitIso.app ⟨X, hX⟩).symm⟩⟩
  · rintro ⟨Y, ⟨i⟩⟩
    exact (mugerCenter B).prop_of_iso i (e.inverse.obj Y).property

end Embedding

section SuperModular

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B] {θ : 𝟭 B ≅ 𝟭 B}

/-- **Super vector spaces embed in a super-modular category.**  A super-modular category `B`
has a braided functor from the category of super vector spaces that is additive, linear, full
and faithful, and whose essential image is the Müger centre of `B`: the inverse of a braided
equivalence of the Müger centre with super vector spaces, followed by the inclusion. -/
theorem IsSuperModular.exists_embedding_sVec (h : IsSuperModular B θ) :
    ∃ (η : SVec.1 ⥤ B) (_ : η.Braided), η.Additive ∧ η.Linear ℂ ∧ η.Full ∧ η.Faithful ∧
      mugerCenter B = η.essImage :=
  SVec.exists_embedding_of_isBraidedEquivalent h.2.2

end SuperModular

end TensorCat
