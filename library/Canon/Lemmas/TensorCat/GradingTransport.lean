/-
Transport of gradings along tensor equivalences.
-/
import Canon.TensorCat.Graded
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.Equivalence.Tensor
import Canon.Lemmas.TensorCat.SubcategoryLift
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.Algebra.Category.FGModuleCat.Basic

/-!
# Gradings and tensor equivalences

* `TensorCat.Grading.map`: the transport of a grading of `C` along a monoidal additive
  equivalence `F : C ⥤ C'`; it is faithful exactly when the original grading is
  (`TensorCat.Grading.map_isFaithful_iff`), and the components of degree `1` are tensor
  equivalent (`TensorCat.Grading.isTensorEquivalent_component_one_map`).
* `TensorCat.IsTensorEquivalent.trans_left`, `TensorCat.IsTensorEquivalent.trans_right`,
  `TensorCat.IsTensorEquivalent.trans_vec`: transitivity of tensor equivalence when two of
  the three categories share their universes, or the last one is the vector spaces.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory ObjectProperty

universe w' w v₁ v₂ u₁ u₂

namespace Grading

section Map

variable {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [MonoidalCategory C]
  {C' : Type u₂} [Category.{v₂} C'] [Preadditive C'] [MonoidalCategory C']

/-- The grading transported along a monoidal additive equivalence `F : C ⥤ C'`: an object of
`C'` has degree `g` when it is isomorphic to the image of an object of degree `g`. -/
def map (γ : Grading G C) (F : C ⥤ C') [F.Monoidal] [F.Additive] [F.Full] [F.Faithful]
    [F.EssSurj] : Grading G C' :=
  haveI : MonoidalPreadditive C' :=
    haveI := γ.monoidalPreadditive
    haveI : F.IsEquivalence := {}
    haveI : F.asEquivalence.functor.Monoidal := ‹F.Monoidal›
    haveI : F.asEquivalence.functor.Additive := ‹F.Additive›
    monoidalPreadditive_of_equivalence F.asEquivalence
  ofTensorAdditive (fun g X' => ∃ X, γ.component g X ∧ Nonempty (F.obj X ≅ X'))
  (tensor_mem := by
    rintro g h X' Y' ⟨X, hX, ⟨e⟩⟩ ⟨Y, hY, ⟨e'⟩⟩
    exact ⟨X ⊗ Y, γ.tensor_mem hX hY,
      ⟨(Functor.Monoidal.μIso F X Y).symm ≪≫ tensorIso e e'⟩⟩)
  (eq_zero_of_ne := by
    rintro g h hgh X' Y' ⟨X, hX, ⟨e⟩⟩ ⟨Y, hY, ⟨e'⟩⟩ f
    have h0 : F.preimage (e.hom ≫ f ≫ e'.inv) = 0 := γ.eq_zero_of_ne hgh hX hY _
    have h2 : e.hom ≫ f ≫ e'.inv = 0 := by
      rw [← F.map_preimage (e.hom ≫ f ≫ e'.inv), h0, F.map_zero]
    calc f = e.inv ≫ (e.hom ≫ f ≫ e'.inv) ≫ e'.hom := by simp
      _ = 0 := by rw [h2, zero_comp, comp_zero])
  (exists_decomposition := fun X' => by
    obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition (F.objPreimage X')
    exact ⟨n, d, fun i => F.obj (Y i), F.mapBicone b, fun i => ⟨Y i, hY i, ⟨Iso.refl _⟩⟩,
      ⟨isBilimitOfPreserves F hb⟩, ⟨(F.objObjPreimageIso X').symm ≪≫ F.mapIso e⟩⟩)
  (biproduct_mem := by
    intro g n Y' b' hb' hY'
    classical
    choose Y hY e using hY'
    have e := fun i => (e i).some
    let e₀ := F.objObjPreimageIso b'.pt
    let b : Bicone Y :=
      { pt := F.objPreimage b'.pt
        π := fun i => F.preimage (e₀.hom ≫ b'.π i ≫ (e i).inv)
        ι := fun i => F.preimage ((e i).hom ≫ b'.ι i ≫ e₀.inv)
        ι_π := fun i j => by
          apply F.map_injective
          rw [F.map_comp, F.map_preimage, F.map_preimage]
          by_cases hij : i = j
          · subst hij
            simp
          · simp [hij, bicone_ι_π_ne_assoc b' hij] }
    have hb : b.IsBilimit := isBilimitOfTotal b (by
      apply F.map_injective
      simp only [b, F.map_sum, F.map_comp, F.map_preimage, F.map_id]
      have := IsBilimit.total hb'
      calc ∑ i, (e₀.hom ≫ b'.π i ≫ (e i).inv) ≫ (e i).hom ≫ b'.ι i ≫ e₀.inv
          = e₀.hom ≫ (∑ i, b'.π i ≫ b'.ι i) ≫ e₀.inv := by
            simp [Preadditive.comp_sum, Preadditive.sum_comp]
        _ = 𝟙 _ := by rw [this]; simp)
    exact ⟨b.pt, γ.biproduct_mem g b hb hY, ⟨e₀⟩⟩)

@[simp]
theorem map_component (γ : Grading G C) (F : C ⥤ C') [F.Monoidal] [F.Additive] [F.Full]
    [F.Faithful] [F.EssSurj] (g : G) (X' : C') :
    (γ.map F).component g X' ↔ ∃ X, γ.component g X ∧ Nonempty (F.obj X ≅ X') :=
  Iff.rfl

/-- The image of an object of degree `g` has degree `g` for the transported grading. -/
theorem map_component_obj (γ : Grading G C) (F : C ⥤ C') [F.Monoidal] [F.Additive] [F.Full]
    [F.Faithful] [F.EssSurj] {g : G} {X : C} (hX : γ.component g X) :
    (γ.map F).component g (F.obj X) :=
  ⟨X, hX, ⟨Iso.refl _⟩⟩

/-- The transported grading is faithful exactly when the original one is. -/
theorem map_isFaithful_iff (γ : Grading G C) (F : C ⥤ C') [F.Monoidal] [F.Additive] [F.Full]
    [F.Faithful] [F.EssSurj] : (γ.map F).IsFaithful ↔ γ.IsFaithful := by
  constructor
  · intro h g
    obtain ⟨X', ⟨X, hX, ⟨e⟩⟩, hX'⟩ := h g
    exact ⟨X, hX, fun h0 => hX' ((F.map_isZero h0).of_iso e.symm)⟩
  · intro h g
    obtain ⟨X, hX, hX0⟩ := h g
    refine ⟨F.obj X, γ.map_component_obj F hX, fun h0 => hX0 ?_⟩
    rw [IsZero.iff_id_eq_zero] at h0 ⊢
    apply F.map_injective
    rw [F.map_id, h0, F.map_zero]

end Map

section Linear

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {C' : Type u₂} [Category.{v₂} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']

/-- The components of degree `1` of a grading and of its transport along a linear monoidal
equivalence are tensor equivalent. -/
theorem isTensorEquivalent_component_one_map (γ : Grading G C) (F : C ⥤ C') [F.Monoidal]
    [F.Additive] [F.Linear k] [F.Full] [F.Faithful] [F.EssSurj] :
    IsTensorEquivalent k (γ.component 1).FullSubcategory
      ((γ.map F).component 1).FullSubcategory :=
  SubcategoryLift.isTensorEquivalent ((γ.map F).component 1) ((γ.component 1).ι ⋙ F)
    (fun X => γ.map_component_obj F X.property)
    (fun _ ⟨X, hX, ⟨e⟩⟩ => ⟨⟨X, hX⟩, ⟨e⟩⟩)

end Linear

end Grading

section Trans

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {E : Type u₂} [Category.{v₂} E] [Preadditive E] [Linear k E] [MonoidalCategory E]

/-- Transitivity of tensor equivalence when the first two categories share their universes. -/
theorem IsTensorEquivalent.trans_left (h₁ : IsTensorEquivalent k C D)
    (h₂ : IsTensorEquivalent k D E) : IsTensorEquivalent k C E := by
  obtain ⟨F, hM, hF, hE⟩ := h₁
  obtain ⟨F', hM', hF', hE'⟩ := h₂
  have := hF.additive
  have := hF'.additive
  have := hF.linear
  have := hF'.linear
  exact ⟨F ⋙ F', inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- Transitivity of tensor equivalence when the last two categories share their universes. -/
theorem IsTensorEquivalent.trans_right (h₁ : IsTensorEquivalent k E C)
    (h₂ : IsTensorEquivalent k C D) : IsTensorEquivalent k E D := by
  obtain ⟨F, hM, hF, hE⟩ := h₁
  obtain ⟨F', hM', hF', hE'⟩ := h₂
  have := hF.additive
  have := hF'.additive
  have := hF.linear
  have := hF'.linear
  exact ⟨F ⋙ F', inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

/-- A category tensor equivalent to one that is tensor equivalent to `Vec` is tensor
equivalent to `Vec`. -/
theorem IsTensorEquivalent.trans_vec (h₁ : IsTensorEquivalent k E C)
    (h₂ : IsTensorEquivalent k C (FGModuleCat.{w} k)) :
    IsTensorEquivalent k E (FGModuleCat.{w} k) := by
  obtain ⟨F, hM, hF, hE⟩ := h₁
  obtain ⟨F', hM', hF', hE'⟩ := h₂
  have := hF.additive
  have := hF'.additive
  have := hF.linear
  have := hF'.linear
  exact ⟨F ⋙ F', inferInstance, IsTensorFunctor.of_isEquivalence _, inferInstance⟩

end Trans

end TensorCat
