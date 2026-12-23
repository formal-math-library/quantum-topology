/-
Monoidal functors on planar webs are morphisms of spiders.
-/
import Canon.Lemmas.WebCategory.WordIsoAppend

/-!
# Monoidal functors on planar webs preserve join, stitch and rotation

A monoidal functor on planar webs gives every element of a web space a tensor.  The tensor of two
webs side by side is the tensor product of their tensors, the tensor of a web with two neighbouring
ends stitched is the contraction of its tensor by the value of the cap, and the tensor of a rotated
web is the rotated tensor.  So the functor is a morphism of spiders.

## Main results

* `Skein.PlanarWebCategory.tensorOf_join`, `Skein.PlanarWebCategory.tensorOf_stitch`,
  `Skein.PlanarWebCategory.tensorOf_rotate`.
-/

open CategoryTheory MonoidalCategory

namespace Skein.PlanarWebCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe u v w

variable {K : Type u} [CommRing K] {S : PlanarWebSignature} {rel : S.Relations K}
  {C : Type v} [Category.{w} C] [MonoidalCategory C] (F : PlanarWebCategory S rel ⥤ C)
  [F.Monoidal] {f : S.Colour → C} (e : ∀ c, F.obj (ofColour rel c) ≅ f c)

/-- The value of a monoidal functor at a web between two words, a map between the tensor products
of the values of the colours. -/
def wordMap {s t : List S.Colour} (g : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩) :
    tensorWord f s ⟶ tensorWord f t :=
  (wordIso F e s).inv ≫ F.map g ≫ (wordIso F e t).hom

theorem wordMap_comp {s t r : List S.Colour} (g : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩)
    (h : (⟨t⟩ : PlanarWebCategory S rel) ⟶ ⟨r⟩) :
    wordMap F e (g ≫ h) = wordMap F e g ≫ wordMap F e h := by
  simp [wordMap]

theorem wordMap_tensor {s t s' t' : List S.Colour} (g : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩)
    (h : (⟨s'⟩ : PlanarWebCategory S rel) ⟶ ⟨t'⟩) :
    (tensorWordAppend f s s').hom ≫ wordMap F e (s := s ++ s') (t := t ++ t') (g ⊗ₘ h) =
      (wordMap F e g ⊗ₘ wordMap F e h) ≫ (tensorWordAppend f t t').hom := by
  have h₁ : (tensorWordAppend f s s').hom ≫ (wordIso F e (s ++ s')).inv =
      ((wordIso F e s).inv ⊗ₘ (wordIso F e s').inv) ≫
        μ F (⟨s⟩ : PlanarWebCategory S rel) ⟨s'⟩ := by
    rw [Iso.comp_inv_eq, Category.assoc, wordIso_append, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, Iso.inv_hom_id, id_tensorHom_id, Category.id_comp]
  have h₂ : μ F (⟨s⟩ : PlanarWebCategory S rel) ⟨s'⟩ ≫ F.map (g ⊗ₘ h) =
      (F.map g ⊗ₘ F.map h) ≫ μ F (⟨t⟩ : PlanarWebCategory S rel) ⟨t'⟩ := (μ_natural F g h).symm
  change (tensorWordAppend f s s').hom ≫ (wordIso F e (s ++ s')).inv ≫ F.map (g ⊗ₘ h) ≫
    (wordIso F e (t ++ t')).hom = _
  rw [reassoc_of% h₁, reassoc_of% h₂, wordIso_append]
  simp [wordMap]

theorem wordMap_id (s : List S.Colour) :
    wordMap F e (𝟙 (⟨s⟩ : PlanarWebCategory S rel)) = 𝟙 (tensorWord f s) := by
  simp [wordMap]

theorem wordMap_whiskerRight {s t : List S.Colour} (g : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩)
    (r : List S.Colour) :
    wordMap F e (s := s ++ r) (t := t ++ r) (g ▷ (⟨r⟩ : PlanarWebCategory S rel)) =
      (tensorWordAppend f s r).inv ≫ wordMap F e g ▷ tensorWord f r ≫
        (tensorWordAppend f t r).hom := by
  rw [Iso.eq_inv_comp, ← tensorHom_id, ← tensorHom_id, ← wordMap_id F e, ← wordMap_tensor]

theorem wordMap_whiskerLeft {s t : List S.Colour} (g : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩)
    (r : List S.Colour) :
    wordMap F e (s := r ++ s) (t := r ++ t) ((⟨r⟩ : PlanarWebCategory S rel) ◁ g) =
      (tensorWordAppend f r s).inv ≫ tensorWord f r ◁ wordMap F e g ≫
        (tensorWordAppend f r t).hom := by
  rw [Iso.eq_inv_comp, ← id_tensorHom, ← id_tensorHom, ← wordMap_id F e, ← wordMap_tensor]

/-- The tensor that a monoidal functor gives to an element of the web space of `s`. -/
def tensorOf {s : List S.Colour} (u : 𝟙_ (PlanarWebCategory S rel) ⟶ ⟨s⟩) :
    𝟙_ C ⟶ tensorWord f s :=
  ε F ≫ F.map u ≫ (wordIso F e s).hom

theorem tensorOf_comp {s t : List S.Colour} (u : 𝟙_ (PlanarWebCategory S rel) ⟶ ⟨s⟩)
    (g : (⟨s⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩) :
    tensorOf F e (u ≫ g) = tensorOf F e u ≫ wordMap F e g := by
  simp [tensorOf, wordMap]

/-- The pairing of the values of a colour and its dual that is the value of the cap. -/
def capValue (c : S.Colour) : f c ⊗ f (S.dual c) ⟶ 𝟙_ C :=
  ((e c).inv ⊗ₘ (e (S.dual c)).inv) ≫ μ F _ _ ≫ F.map (cap rel c) ≫ η F

/-- The copairing of the values of a colour and its dual that is the value of the cup. -/
def cupValue (c : S.Colour) : 𝟙_ C ⟶ f c ⊗ f (S.dual c) :=
  ε F ≫ F.map (cup rel c) ≫ δ F _ _ ≫ ((e c).hom ⊗ₘ (e (S.dual c)).hom)

/-- The tensor of two webs side by side is the tensor product of their tensors. -/
theorem tensorOf_join {s t : List S.Colour} (u : 𝟙_ (PlanarWebCategory S rel) ⟶ ⟨s⟩)
    (v : 𝟙_ (PlanarWebCategory S rel) ⟶ ⟨t⟩) :
    tensorOf F e (s := s ++ t) (u ⊗ₘ v) =
      (λ_ (𝟙_ C)).inv ≫ (tensorOf F e u ⊗ₘ tensorOf F e v) ≫ (tensorWordAppend f s t).hom :=
  (Iso.eq_inv_comp _).2 (wordMap_tensor F e (s := []) (s' := []) u v)

/-- The identification along a word with one letter. -/
theorem wordIso_singleton (c : S.Colour) :
    (wordIso F e [c]).hom = (e c).hom ≫ (ρ_ (f c)).inv := by
  have h : δ F (ofColour rel c) (𝟙_ _) ≫ F.obj (ofColour rel c) ◁ η F =
      (ρ_ (F.obj (ofColour rel c))).inv := by
    rw [Functor.OplaxMonoidal.right_unitality F (ofColour rel c)]
    exact ((congrArg (· ≫ δ F (ofColour rel c) (𝟙_ _) ≫ F.obj (ofColour rel c) ◁ η F)
      (F.map_id _)).trans (Category.id_comp _)).symm
  change δ F (ofColour rel c) (𝟙_ _) ≫ ((e c).hom ⊗ₘ η F) = _
  rw [tensorHom_def', reassoc_of% h, rightUnitor_inv_naturality]
  rfl

/-- The identification along a word with two letters. -/
theorem wordIso_pair (c d : S.Colour) :
    (wordIso F e [c, d]).hom =
      δ F (ofColour rel c) (ofColour rel d) ≫ ((e c).hom ⊗ₘ (e d).hom) ≫ f c ◁ (ρ_ (f d)).inv := by
  change δ F (ofColour rel c) (ofColour rel d) ≫ ((e c).hom ⊗ₘ (wordIso F e [d]).hom) = _
  rw [wordIso_singleton, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rfl

theorem wordMap_cap (c : S.Colour) :
    wordMap F e (s := [c, S.dual c]) (t := []) (cap rel c) =
      f c ◁ (ρ_ _).hom ≫ capValue F e c := by
  have h : δ F (ofColour rel c) (ofColour rel (S.dual c)) ≫ ((e c).hom ⊗ₘ (e (S.dual c)).hom) ≫
      capValue F e c = F.map (cap rel c) ≫ η F := by
    rw [capValue, tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, Iso.hom_inv_id, id_tensorHom_id,
      Category.id_comp, Functor.Monoidal.δ_μ_assoc]
  have h' : (δ F (ofColour rel c) (ofColour rel (S.dual c)) ≫ ((e c).hom ⊗ₘ (e (S.dual c)).hom) ≫
      f c ◁ (ρ_ _).inv) ≫ f c ◁ (ρ_ _).hom ≫ capValue F e c = F.map (cap rel c) ≫ η F := by
    rw [Category.assoc, Category.assoc, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp, h]
  exact (Iso.inv_comp_eq _).2 (h'.symm.trans (congrArg (· ≫ f c ◁ (ρ_ _).hom ≫ capValue F e c)
    (wordIso_pair F e c (S.dual c)).symm))

/-- A word with two letters before another word. -/
theorem tensorWordAppend_pair {α : Type*} (f : α → C) (c d : α) (t : List α) :
    (tensorWordAppend f [c, d] t).hom =
      (f c ◁ (ρ_ (f d)).hom) ▷ tensorWord f t ≫ (α_ (f c) (f d) (tensorWord f t)).hom := by
  change (α_ (f c) (f d ⊗ 𝟙_ C) (tensorWord f t)).hom ≫
    f c ◁ ((α_ (f d) (𝟙_ C) (tensorWord f t)).hom ≫ f d ◁ (λ_ (tensorWord f t)).hom) = _
  rw [triangle, associator_naturality_middle]

theorem wordMap_cap_whiskerRight (c : S.Colour) (t : List S.Colour) :
    wordMap F e (s := c :: S.dual c :: t) (t := t)
        (cap rel c ▷ (⟨t⟩ : PlanarWebCategory S rel)) =
      (α_ (f c) (f (S.dual c)) (tensorWord f t)).inv ≫
        capValue F e c ▷ tensorWord f t ≫ (λ_ _).hom := by
  refine (wordMap_whiskerRight F e (s := [c, S.dual c]) (t := []) (cap rel c) t).trans ?_
  have h : (f c ◁ (ρ_ (f (S.dual c))).hom ≫ capValue F e c) ▷ tensorWord f t ≫ (λ_ _).hom =
      ((f c ◁ (ρ_ (f (S.dual c))).hom) ▷ tensorWord f t ≫
        (α_ (f c) (f (S.dual c)) (tensorWord f t)).hom) ≫
          (α_ (f c) (f (S.dual c)) (tensorWord f t)).inv ≫
            capValue F e c ▷ tensorWord f t ≫ (λ_ _).hom := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight_assoc]
  refine (Iso.inv_comp_eq _).2 ?_
  rw [tensorWordAppend_pair, wordMap_cap]
  exact h

/-- The tensor of a web with two neighbouring ends stitched is the contraction of its tensor. -/
theorem tensorOf_stitch {c : S.Colour} {t : List S.Colour}
    (u : 𝟙_ (PlanarWebCategory S rel) ⟶ ⟨c :: S.dual c :: t⟩) :
    tensorOf F e (s := t) (u ≫ cap rel c ▷ (⟨t⟩ : PlanarWebCategory S rel)) =
      tensorOf F e u ≫ (α_ (f c) (f (S.dual c)) (tensorWord f t)).inv ≫
        capValue F e c ▷ tensorWord f t ≫ (λ_ _).hom :=
  (tensorOf_comp F e u (cap rel c ▷ (⟨t⟩ : PlanarWebCategory S rel))).trans
    (congrArg (tensorOf F e u ≫ ·) (wordMap_cap_whiskerRight F e c t))

theorem tensorOf_cup (c : S.Colour) :
    tensorOf F e (s := [c, S.dual c]) (cup rel c) = cupValue F e c ≫ f c ◁ (ρ_ _).inv := by
  refine (congrArg (ε F ≫ F.map (cup rel c) ≫ ·) (wordIso_pair F e c (S.dual c))).trans ?_
  simp only [cupValue, Category.assoc]
  rfl

/-- A letter before another word. -/
theorem tensorWordAppend_singleton {α : Type*} (f : α → C) (c : α) (t : List α) :
    (tensorWordAppend f [c] t).hom = (ρ_ (f c)).hom ▷ tensorWord f t :=
  triangle (f c) (tensorWord f t)

theorem wordMap_whiskerLeft_tensorOf (c : S.Colour) {s : List S.Colour}
    (u : 𝟙_ (PlanarWebCategory S rel) ⟶ ⟨s⟩) :
    wordMap F e (s := [c]) (t := c :: s) (ofColour rel c ◁ u) = f c ◁ tensorOf F e u := by
  refine (wordMap_whiskerLeft F e (s := []) u [c]).trans ((Iso.inv_comp_eq _).2 ?_)
  rw [tensorWordAppend_singleton, tensorWordAppend_singleton]
  exact whisker_exchange (ρ_ (f c)).hom (tensorOf F e u)

/-- The tensor of a rotated web, whose first end is bent over to the last place, is the rotated
tensor: its first factor is contracted with the left half of the copairing, and the right half is
the last factor. -/
theorem tensorOf_rotate {c : S.Colour} {t : List S.Colour}
    (u : 𝟙_ (PlanarWebCategory S rel) ⟶ ⟨S.dual c :: t⟩) :
    tensorOf F e (s := t ++ [S.dual c]) (cup rel c ≫
        (ofColour rel c ◁ u ≫ cap rel c ▷ (⟨t⟩ : PlanarWebCategory S rel)) ▷
          ofColour rel (S.dual c)) =
      cupValue F e c ≫ ((ρ_ (f c)).inv ≫ f c ◁ tensorOf F e u ≫
        (α_ (f c) (f (S.dual c)) (tensorWord f t)).inv ≫ capValue F e c ▷ tensorWord f t ≫
          (λ_ _).hom) ▷ f (S.dual c) ≫ tensorWord f t ◁ (ρ_ _).inv ≫
            (tensorWordAppend f t [S.dual c]).hom := by
  let g : (⟨[c]⟩ : PlanarWebCategory S rel) ⟶ ⟨t⟩ :=
    ofColour rel c ◁ u ≫ cap rel c ▷ (⟨t⟩ : PlanarWebCategory S rel)
  have hg : wordMap F e g = f c ◁ tensorOf F e u ≫
      (α_ (f c) (f (S.dual c)) (tensorWord f t)).inv ≫ capValue F e c ▷ tensorWord f t ≫
        (λ_ _).hom :=
    (wordMap_comp F e (s := [c]) (t := c :: S.dual c :: t) (ofColour rel c ◁ u)
      (cap rel c ▷ (⟨t⟩ : PlanarWebCategory S rel))).trans
        (congrArg₂ (· ≫ ·) (wordMap_whiskerLeft_tensorOf F e c u)
          (wordMap_cap_whiskerRight F e c t))
  refine (tensorOf_comp F e (s := [c, S.dual c]) (t := t ++ [S.dual c]) (cup rel c)
    (g ▷ (⟨[S.dual c]⟩ : PlanarWebCategory S rel))).trans ?_
  rw [tensorOf_cup, ← hg]
  have hr : wordMap F e (s := [c, S.dual c]) (t := t ++ [S.dual c])
      (g ▷ (⟨[S.dual c]⟩ : PlanarWebCategory S rel)) =
        (ρ_ (f c)).inv ▷ (f (S.dual c) ⊗ 𝟙_ C) ≫ wordMap F e g ▷ (f (S.dual c) ⊗ 𝟙_ C) ≫
          (tensorWordAppend f t [S.dual c]).hom := by
    refine (wordMap_whiskerRight F e g [S.dual c]).trans ((Iso.inv_comp_eq _).2 ?_)
    rw [tensorWordAppend_singleton]
    exact (hom_inv_whiskerRight_assoc (ρ_ (f c)) _ _).symm
  rw [hr]
  have h {T Z : C} (G : f c ⊗ 𝟙_ C ⟶ T) (A : T ⊗ f (S.dual c) ⊗ 𝟙_ C ⟶ Z) :
      f c ◁ (ρ_ (f (S.dual c))).inv ≫ (ρ_ (f c)).inv ▷ (f (S.dual c) ⊗ 𝟙_ C) ≫
        G ▷ (f (S.dual c) ⊗ 𝟙_ C) ≫ A =
          ((ρ_ (f c)).inv ≫ G) ▷ f (S.dual c) ≫ T ◁ (ρ_ (f (S.dual c))).inv ≫ A := by
    rw [← comp_whiskerRight_assoc, whisker_exchange_assoc]
  exact (Category.assoc _ _ _).trans (congrArg (cupValue F e c ≫ ·) (h (wordMap F e g) _))

end Skein.PlanarWebCategory
