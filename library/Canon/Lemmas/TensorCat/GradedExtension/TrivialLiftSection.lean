/-
An extension that realises the trivial lift has a section up to isomorphism.
-/
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.Lemmas.TensorCat.Picard.Presentation
import Canon.TensorCat.GradedExtension.Realisation

/-!
# Extensions realising the trivial lift

* `TensorCat.GradedExtension.exists_section_of_realises_trivial`: an extension that realises the
  trivial lift has objects `s g` of degree `g` with `s g ⊗ s h ≅ s (g * h)` and `s 1 ≅ 𝟙`.
* `TensorCat.GradedExtension.isEmpty_realisation_trivial`: so none does when some `g` of square
  one has no object `x` of degree `g` with `x ⊗ x ≅ 𝟙`.
-/

noncomputable section

namespace TensorCat.GradedExtension

open CategoryTheory MonoidalCategory

universe u

variable {k : Type u} [Field k] {C : FinTensorCat.{u, u, u + 1} k} {G : Type u} [Group G]
  {E : GradedExtension C G}

/-- An extension that realises the trivial lift has a section up to isomorphism. -/
theorem exists_section_of_realises_trivial
    (R : E.Realisation (brauerPicardPresentation C)
      (MonoidalFunctor.trivial (Discrete G) (EquivClassCat.invertible C).FullSubcategory)) :
    ∃ s : G → E.total.carrier, (∀ g, E.grading.component g (s g)) ∧
      (∀ g h, Nonempty (s g ⊗ s h ≅ s (g * h))) ∧ Nonempty (s 1 ≅ 𝟙_ E.total.carrier) := by
  let D := E.total.carrier
  let F : G → (C.carrier ⥤ D) := fun g => (R.comp g).toFunctor
  let s : G → D := fun g => (F g).obj (𝟙_ C.carrier)
  obtain ⟨l, -⟩ := EquivClassCat.isInduced_rep_leftUnitor (C := C) ⟨FinBimodCat.regular C⟩
  have hmul : ∀ g h (m : C.carrier), Nonempty ((F g).obj m ⊗ s h ≅ (F (g * h)).obj m) := by
    intro g h m
    obtain ⟨e, -⟩ := R.exists_tensor g h
    exact ⟨((e m (𝟙_ C.carrier)).symm ≪≫
      (F (g * h)).mapIso (l m (𝟙_ C.carrier) ≪≫ (ρ_ m :)) :)⟩
  refine ⟨s, fun g => (R.comp_essImage g _).2 ⟨_, ⟨Iso.refl _⟩⟩, fun g h => hmul g h _, ?_⟩
  obtain ⟨m, ⟨p⟩⟩ := (R.comp_essImage 1 _).1 E.grading.unit_mem
  obtain ⟨a⟩ := hmul 1 1 (show C.carrier from m)
  let p' : (F 1).obj m ≅ 𝟙_ D := p
  let a' : (F 1).obj m ⊗ s 1 ≅ (F 1).obj m := a ≪≫ eqToIso (by rw [mul_one])
  exact ⟨(λ_ (s 1)).symm ≪≫ (whiskerRightIso p' (s 1)).symm ≪≫ a' ≪≫ p'⟩

/-- No extension realises the trivial lift when some `g` of square one has no object `x` of
degree `g` with `x ⊗ x ≅ 𝟙`. -/
theorem isEmpty_realisation_trivial {g : G} (hg : g * g = 1)
    (h : ∀ x : E.total.carrier, E.grading.component g x → IsEmpty (x ⊗ x ≅ 𝟙_ E.total.carrier)) :
    IsEmpty (E.Realisation (brauerPicardPresentation C)
      (MonoidalFunctor.trivial (Discrete G) (EquivClassCat.invertible C).FullSubcategory)) := by
  refine ⟨fun R => ?_⟩
  obtain ⟨s, hs, hmul, ⟨e⟩⟩ := exists_section_of_realises_trivial R
  obtain ⟨i⟩ := hmul g g
  exact (h _ (hs g)).false (i ≪≫ eqToIso (by rw [hg]) ≪≫ e)

end TensorCat.GradedExtension

end
