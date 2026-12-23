/-
Full and faithful functors on planar webs from the webs with empty lower boundary.
-/
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.WebCategory.Bends
import Canon.Skein.Spider.TensorWord

/-!
# Bending strands under a functor

The cup and the cap pair a strand with its dual, so a morphism of webs is determined by the one
with the lower strands bent up.  A monoidal functor on webs is therefore full and faithful as
soon as it is bijective on the webs with empty lower boundary.

* `CategoryTheory.Functor.Monoidal.bijective_map_tensor`: bending under a monoidal functor.
* `Skein.PlanarWebCategory.strandPairing`: the pairing of a strand with its dual.
* `Skein.PlanarWebCategory.full_and_faithful_of_bijective_map`: the criterion.
* `Skein.PlanarWebCategory.essImage_eq_isTensorWord`: the essential image of a functor.
-/

universe u v w

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor.Monoidal

open LaxMonoidal OplaxMonoidal

variable {C : Type*} [Category C] [MonoidalCategory C] {D : Type*} [Category D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

/-- If a monoidal functor is bijective from `X` to `A ⊗ Z`, it is bijective from `A' ⊗ X` to
`Z`, where `A'` is paired with `A`. -/
theorem bijective_map_tensor (A A' X Z : C) [ExactPairing A A']
    (h : Function.Bijective (F.map : (X ⟶ A ⊗ Z) → _)) :
    Function.Bijective (F.map : (A' ⊗ X ⟶ Z) → _) := by
  let e := tensorLeftHomEquiv X A A' Z
  let := mapExactPairing F A A'
  let e' : (F.obj (A' ⊗ X) ⟶ F.obj Z) ≃ (F.obj X ⟶ F.obj (A ⊗ Z)) :=
    ((μIso F A' X).symm.homCongr (Iso.refl _)).trans
      ((tensorLeftHomEquiv (F.obj X) (F.obj A) (F.obj A') (F.obj Z)).trans
        ((Iso.refl _).homCongr (μIso F A Z)))
  have key : (F.map : (A' ⊗ X ⟶ Z) → _) = e'.symm ∘ F.map ∘ e := by
    funext f
    rw [Function.comp_apply, Function.comp_apply, Equiv.eq_symm_apply]
    change _ = F.map ((λ_ X).inv ≫ η_ A A' ▷ X ≫ (α_ _ _ _).hom ≫ A ◁ f)
    have hη : η_ (F.obj A) (F.obj A') = ε F ≫ F.map (η_ A A') ≫ δ F A A' := rfl
    simp only [e', hη, tensorLeftHomEquiv, Functor.map_comp, map_whiskerLeft, map_whiskerRight,
      map_associator, map_leftUnitor_inv, Equiv.trans_apply, Equiv.coe_fn_mk, Iso.homCongr_apply,
      Category.assoc]
    simp
  rw [key]
  exact e'.symm.bijective.comp (h.comp e.bijective)

end CategoryTheory.Functor.Monoidal

namespace Skein.PlanarWebCategory

open PresentedBicategory PlanarWebSignature

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} (rel : S.Relations K)

/-- A strand is paired with its dual by a cup and a cap. -/
@[reducible]
def strandPairing (d : S.Colour) :
    ExactPairing (ofColour rel (S.dual d)) (ofColour rel d) where
  coevaluation' := homMk (layer K [] (.cup (S.dual d)) [])
    (ι_mem_cells ⟨rfl, rfl, rfl, by simp [ofColour, Piece.cod, S.dual_dual, isDiag_nil_iff]⟩)
  evaluation' := homMk (layer K [] (.cap d) [])
    (ι_mem_cells ⟨rfl, rfl, rfl, by simp [Piece.cod, isDiag_nil_iff]⟩)
  coevaluation_evaluation' := by
    change _ ≫ eqToHom (congrArg mk (List.append_assoc [d] [S.dual d] [d]).symm) ≫ _ =
      eqToHom (congrArg mk (List.append_nil [d])) ≫ eqToHom (congrArg mk (List.nil_append [d]).symm)
    simp only [eqToHom_eq_homMk]
    refine Hom₂.mk_eq_mk_iff.2 ?_
    simpa [whisk_ι, layer, ofColour] using ((diagEq_zigzagRight rel d).sub_mem)
  evaluation_coevaluation' := by
    change _ ≫ eqToHom (congrArg mk (List.append_assoc [S.dual d] [d] [S.dual d])) ≫ _ =
      eqToHom (congrArg mk (List.nil_append [S.dual d])) ≫
        eqToHom (congrArg mk (List.append_nil [S.dual d]).symm)
    simp only [eqToHom_eq_homMk]
    refine Hom₂.mk_eq_mk_iff.2 ?_
    simpa [whisk_ι, layer, ofColour, S.dual_dual] using ((diagEq_zigzagLeft rel (S.dual d)).sub_mem)

variable {rel} {C : Type v} [Category.{w} C] [MonoidalCategory C]
  (F : PlanarWebCategory S rel ⥤ C) [F.Monoidal]

/-- A monoidal functor that is bijective on the webs with empty lower boundary is full and
faithful. -/
theorem full_and_faithful_of_bijective_map
    (h : ∀ t, Function.Bijective
      (F.map : ((⟨[]⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩) → _)) :
    F.Full ∧ F.Faithful := by
  have key : ∀ s t, Function.Bijective
      (F.map : ((⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩) → _) := by
    intro s
    induction s with
    | nil => exact h
    | cons d s ih =>
      intro t
      let := strandPairing rel d
      exact Functor.Monoidal.bijective_map_tensor F (ofColour rel (S.dual d)) (ofColour rel d)
        ⟨s⟩ ⟨t⟩ (ih _)
  exact ⟨⟨fun {X Y} => (key X.word Y.word).2⟩, ⟨fun {X Y} => (key X.word Y.word).1⟩⟩

/-- The values of a monoidal functor are the tensor products of the values of the colours. -/
theorem essImage_eq_isTensorWord {f : S.Colour → C} (e : ∀ c, F.obj (ofColour rel c) ≅ f c) :
    F.essImage = isTensorWord f := by
  ext Y
  constructor
  · rintro ⟨X, ⟨i⟩⟩
    exact ⟨X.word, ⟨i.symm ≪≫ wordIso F e X.word⟩⟩
  · rintro ⟨s, ⟨i⟩⟩
    exact ⟨⟨s⟩, ⟨wordIso F e s ≪≫ i.symm⟩⟩

end Skein.PlanarWebCategory
