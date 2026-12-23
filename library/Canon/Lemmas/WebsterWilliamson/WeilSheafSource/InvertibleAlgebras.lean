import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Objects with an isomorphism with their image under an endofunctor

Let `A` be an endofunctor of a category. The objects `V` with an isomorphism `A V ≅ V` are the
algebras of `A` with an invertible structure map. An equivalence that commutes with endofunctors is
an equivalence between the categories of these objects. It suffices that it is an equivalence
between the objects with some properties, if the endofunctors preserve them.

## Main definitions

* `CategoryTheory.whiskeringRightSquareIso`: a functor that commutes with endofunctors does so on
  diagrams.
* `CategoryTheory.Endofunctor.Algebra.invertible A P`: the objects with the property `P` and an
  isomorphism with their image under `A`.
* `CategoryTheory.Endofunctor.Algebra.mapInvertible`: the functor between the categories of these
  objects.

## Main results

* `CategoryTheory.Endofunctor.Algebra.isEquivalence_mapInvertible`
-/

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] {A : C ⥤ C} {B : D ⥤ D}

/-- If a functor commutes with endofunctors, then so does its composition with diagrams. -/
def whiskeringRightSquareIso (J : Type*) [Category* J] {G : C ⥤ D} (α : G ⋙ B ≅ A ⋙ G) :
    (Functor.whiskeringRight J _ _).obj G ⋙ (Functor.whiskeringRight J _ _).obj B ≅
      (Functor.whiskeringRight J _ _).obj A ⋙ (Functor.whiskeringRight J _ _).obj G :=
  (Functor.whiskeringRight J _ _).mapIso α

namespace Endofunctor.Algebra

variable {P : ObjectProperty C} {Q : ObjectProperty D}

variable (A P) in
/-- The objects with a property `P` and an isomorphism with their image under an endofunctor. -/
abbrev invertible : ObjectProperty (Algebra A) := fun V ↦ IsIso V.str ∧ P V.a

variable (H : C ⥤ D) (α : H ⋙ B ≅ A ⋙ H) (h : ∀ V, P V → Q (H.obj V))

/-- Let a functor `H` commute with endofunctors `A` and `B`. It takes an object with an isomorphism
with its image under `A` to one with an isomorphism with its image under `B`. -/
def mapInvertible : (invertible A P).FullSubcategory ⥤ (invertible B Q).FullSubcategory where
  obj V := ⟨⟨H.obj V.obj.a, α.hom.app V.obj.a ≫ H.map V.obj.str⟩,
    have := V.property.1
    inferInstance, h _ V.property.2⟩
  map {V W} f := ObjectProperty.homMk ⟨H.map f.hom.f, by
    have h₁ := α.hom.naturality f.hom.f
    dsimp at h₁ ⊢
    rw [reassoc_of% h₁, ← H.map_comp, f.hom.h, H.map_comp, Category.assoc]⟩

/-- Let a functor be an equivalence between the objects with the properties `P` and `Q`, and let it
commute with endofunctors. If the endofunctor preserves `P`, then the functor is an equivalence
between the objects with an isomorphism with their image under the endofunctor. -/
theorem isEquivalence_mapInvertible (hA : ∀ V, P V → P (A.obj V))
    [(Q.lift (P.ι ⋙ H) fun V ↦ h _ V.property).IsEquivalence] :
    (mapInvertible H α h).IsEquivalence := by
  let G : P.FullSubcategory ⥤ Q.FullSubcategory := Q.lift (P.ι ⋙ H) fun V ↦ h _ V.property
  have hH (V W : P.FullSubcategory) : Function.Bijective (H.map : (V.obj ⟶ W.obj) → _) := by
    refine ⟨fun f g e ↦ ?_, fun f ↦ ?_⟩
    · have e' : G.map (ObjectProperty.homMk f : V ⟶ W) = G.map (ObjectProperty.homMk g) :=
        ObjectProperty.hom_ext _ e
      exact congr(($(G.map_injective e')).hom)
    · obtain ⟨g, hg⟩ := G.map_surjective (ObjectProperty.homMk f : G.obj V ⟶ G.obj W)
      exact ⟨g.hom, congr(($hg).hom)⟩
  let A' (V : P.FullSubcategory) : P.FullSubcategory := ⟨A.obj V.obj, hA _ V.property⟩
  refine { faithful := ⟨fun {V W f g} e ↦ ?_⟩, full := ⟨fun {V W} f ↦ ?_⟩, essSurj := ⟨fun W ↦ ?_⟩ }
  · exact ObjectProperty.hom_ext _ (Algebra.ext
      ((hH ⟨_, V.property.2⟩ ⟨_, W.property.2⟩).injective congr(($e).hom.f)))
  · obtain ⟨g, hg⟩ := (hH ⟨_, V.property.2⟩ ⟨_, W.property.2⟩).surjective f.hom.f
    refine ⟨ObjectProperty.homMk ⟨g, (hH (A' ⟨_, V.property.2⟩) ⟨_, W.property.2⟩).injective ?_⟩,
      ObjectProperty.hom_ext _ (Algebra.ext hg)⟩
    have h₁ := α.hom.naturality g
    have h₂ : B.map (H.map g) ≫ α.hom.app W.obj.a ≫ H.map W.obj.str =
        (α.hom.app V.obj.a ≫ H.map V.obj.str) ≫ H.map g := by
      rw [hg]
      exact f.hom.h
    dsimp at h₁
    rw [← cancel_epi (α.hom.app V.obj.a), H.map_comp, ← reassoc_of% h₁, h₂, H.map_comp,
      Category.assoc]
  · obtain ⟨V, ⟨i'⟩⟩ := Functor.EssSurj.mem_essImage (F := G) ⟨W.obj.a, W.property.2⟩
    let i : H.obj V.obj ≅ W.obj.a := Q.ι.mapIso i'
    have := W.property.1
    let s : H.obj (A.obj V.obj) ≅ H.obj V.obj :=
      (α.app V.obj).symm ≪≫ B.mapIso i ≪≫ asIso W.obj.str ≪≫ i.symm
    obtain ⟨f, hf⟩ := (hH (A' V) V).surjective s.hom
    obtain ⟨g, hg⟩ := (hH V (A' V)).surjective s.inv
    have : IsIso f := ⟨g, (hH (A' V) (A' V)).injective (by simp [hf, hg]),
      (hH V V).injective (by simp [hf, hg])⟩
    refine ⟨⟨⟨V.obj, f⟩, this, V.property⟩, ⟨ObjectProperty.isoMk _ (isoMk i ?_)⟩⟩
    change B.map i.hom ≫ W.obj.str = (α.hom.app V.obj ≫ H.map f) ≫ i.hom
    simp [hf, s]

end Endofunctor.Algebra

end CategoryTheory
