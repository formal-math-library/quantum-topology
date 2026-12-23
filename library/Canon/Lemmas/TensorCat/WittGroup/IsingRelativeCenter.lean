/-
Ising braided categories are sent to relative centres by the product with super vector spaces.
-/
import Canon.Lemmas.TensorCat.WittGroup.FermionEmbedding
import Canon.Lemmas.TensorCat.WittGroup.RelativeCenters
import Canon.Lemmas.TensorCat.WittRelation.CenterSquare

/-!
# Ising braided categories and relative centres

* `TensorCat.IsIsingBraided.exists_relativeCenter`: for an Ising braided category `I` over an
  algebraically closed field of characteristic zero, some product of `I` and super vector
  spaces is a relative centre: the centralizer of the fermion of `I^rev` in `Z(I)`.
-/

noncomputable section

universe v

open CategoryTheory MonoidalCategory

namespace TensorCat

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]

/-- **The product of an Ising braided category and super vector spaces is a relative centre.** -/
theorem IsIsingBraided.exists_relativeCenter {I : Type (v + 1)} [Category.{v} I] [Preadditive I]
    [Linear k I] [MonoidalCategory I] [BraidedCategory I] [IsFusion k I]
    (h : IsIsingBraided k I) :
    ∃ (Z : Type (v + 1)) (_ : Category.{v} Z) (_ : Preadditive Z) (_ : Linear k Z)
      (_ : MonoidalCategory Z) (_ : BraidedCategory Z) (_ : IsFusion k Z)
      (f : (SuperVec k).1 ⥤ Z) (_ : f.Braided),
      f.Additive ∧ f.Linear k ∧ f.Full ∧ f.Faithful ∧ f.essImage ≤ mugerCenter Z ∧
      (∃ (T : I × (SuperVec k).1 ⥤ Z) (_ : T.Monoidal),
        IsDeligneProduct k T ∧ IsProdBraided T ∧
          Nonempty (f ≅ CategoryTheory.Prod.sectR (𝟙_ I) (SuperVec k).1 ⋙ T)) ∧
      ∃ (B : Type (v + 1)) (_ : Category.{v} B) (_ : Preadditive B) (_ : Linear k B)
        (_ : MonoidalCategory B) (_ : MonoidalPreadditive B) (_ : MonoidalLinear k B)
        (s : (SuperVec k).1 ⥤ DrinfeldCenter B) (_ : s.Braided)
        (F : Z ⥤ (centralizer s.essImage).FullSubcategory) (_ : F.Braided),
        IsFusion k B ∧ s.Additive ∧ s.Linear k ∧
          (s ⋙ DrinfeldCenter.forget B).Full ∧ (s ⋙ DrinfeldCenter.forget B).Faithful ∧
          IsBraidedEquivalence k F ∧
          ∃ α : f ⋙ F ⋙ (centralizer s.essImage).ι ≅ s, NatTrans.IsMonoidal α.hom := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := I)
  have := IsMultitensor.monoidalLinear (k := k) (C := I)
  let _ : RigidCategory I := IsMultitensor.rigidCategory k I
  have : IsFusion k (DrinfeldCenter I) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  let i : I ⥤ DrinfeldCenter I := DrinfeldCenter.ofBraided I
  let j : RevBraided I ⥤ DrinfeldCenter I := DrinfeldCenter.ofReverseBraided I
  let _ : j.Braided := (DrinfeldCenter.ofReverseBraidedBundle I).2
  have : i.Additive := DrinfeldCenter.additive_ofBraided (C := I)
  have : i.Linear k := DrinfeldCenter.linear_ofBraided (C := I) k
  have : j.Additive := DrinfeldCenter.additive_ofReverseBraided (C := I)
  have : j.Linear k := DrinfeldCenter.linear_ofReverseBraided (C := I) k
  have h' : IsIsingBraided k (RevBraided I) := h
  obtain ⟨s₀, _, _, _, _, _, hs₀⟩ := h'.exists_superVec_embedding
  have hij : ∀ X Y, Centralize (i.obj X) (j.obj Y) :=
    DrinfeldCenter.centralize_ofBraided_ofReverseBraided (C := I)
  have hM : IsDeligneProduct k (i.prod j ⋙ tensor (DrinfeldCenter I)) :=
    DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_hasTrivialMugerCenter
      (IsIsingBraided.hasTrivialMugerCenter k h)
  let s := s₀ ⋙ j
  let s₁ : (SuperVec k).1 ⥤ I :=
    { obj := s₀.obj, map := s₀.map, map_id := s₀.map_id, map_comp := s₀.map_comp }
  have hiso : s₁ ≅ s ⋙ DrinfeldCenter.forget I :=
    NatIso.ofComponents (fun V => Iso.refl _) fun {X Y} g =>
      (Category.comp_id _).trans (Category.id_comp _).symm
  have : s₁.Full := ⟨fun {X Y} g => s₀.map_surjective g⟩
  have : s₁.Faithful := ⟨fun {X Y} g g' hg => s₀.map_injective hg⟩
  have : (s ⋙ DrinfeldCenter.forget I).Full := Functor.Full.of_iso hiso
  have : (s ⋙ DrinfeldCenter.forget I).Faithful := Functor.Faithful.of_iso hiso
  obtain ⟨hK, hfa, hfl, hff, hft, hfm, hrel⟩ := exists_relativeCenter_of_fusion k s
  obtain ⟨T, hTm, hTd, hTb, hTi⟩ :=
    exists_isDeligneProduct_centralizer i j s₀ hij hM hs₀ (centralizer_essImage_obj s)
  exact ⟨_, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hK,
    _, liftCentralizerBraided s, hfa, hfl, hff, hft, hfm, ⟨T, hTm, hTd, hTb, hTi⟩, hrel⟩

end TensorCat
