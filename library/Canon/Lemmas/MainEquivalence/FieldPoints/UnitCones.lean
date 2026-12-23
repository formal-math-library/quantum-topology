import Canon.CategoryTheory.Triangulated.Subcategory
import Canon.Lemmas.MainEquivalence.Families.GraphActions

/-!
# Cones of endomorphisms of the unit object

An endomorphism `a` of the unit object of a monoidal triangulated category acts on each object.
Tensoring with the cone of `a` gives the cone of its action.  On a direct image `a` acts by an
isomorphism if its pullback is invertible.

## Main results

* `SatakeTheory.MainEquivalence.prop_tensor_of_isIso_or`
* `SatakeTheory.MainEquivalence.isIso_unitScalar_image`
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {a : End (𝟙_ C)} {K : C} {i : 𝟙_ C ⟶ K} {d : K ⟶ (𝟙_ C)⟦(1 : ℤ)⟧}
  (h : Triangle.mk a i d ∈ distTriang C) (Z : C) [(tensorRight Z).CommShift ℤ]
  [(tensorRight Z).IsTriangulated]

include h

/-- The tensor product with the cone of an endomorphism of the unit object is the cone of its
action. -/
theorem exists_triangle_tensor : ∃ (i' : Z ⟶ K ⊗ Z) (d' : K ⊗ Z ⟶ Z⟦(1 : ℤ)⟧),
    Triangle.mk (unitScalar a Z) i' d' ∈ distTriang C := by
  obtain ⟨δ, hδ⟩ : ∃ δ : K ⊗ Z ⟶ (𝟙_ C ⊗ Z)⟦(1 : ℤ)⟧,
      Triangle.mk (a ▷ Z) (i ▷ Z) δ ∈ distTriang C := ⟨_, (tensorRight Z).map_distinguished _ h⟩
  have h₁ : unitScalar a Z ≫ (λ_ Z).inv = (λ_ Z).inv ≫ a ▷ Z := by simp [unitScalar]
  have h₂ : (δ ≫ (shiftFunctor C 1).map (λ_ Z).hom) ≫ (λ_ Z).inv⟦(1 : ℤ)⟧' = δ := by
    rw [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
  exact ⟨(λ_ Z).inv ≫ i ▷ Z, δ ≫ (shiftFunctor C 1).map (λ_ Z).hom, isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ (λ_ Z).symm (λ_ Z).symm (Iso.refl _) h₁ (Category.comp_id _)
      (h₂.trans (Category.id_comp _).symm))⟩

/-- If an endomorphism of the unit object acts on an object by an isomorphism, or the object has a
triangulated property, then the tensor product with its cone has the property. -/
theorem prop_tensor_of_isIso_or {P : ObjectProperty C} [P.IsStrictlyTriangulated]
    (hZ : IsIso (unitScalar a Z) ∨ P Z) : P (K ⊗ Z) := by
  obtain ⟨i', d', hT⟩ := exists_triangle_tensor h Z
  obtain hZ | hZ := hZ
  · exact P.prop_of_isZero ((Triangle.isZero₃_iff_isIso₁ _ hT).2 hZ)
  · exact P.ext_of_isTriangulatedClosed₃ _ hT hZ hZ

end

/-- Objects with an endomorphism, under the inverse of an equivalence. -/
theorem exists_iso_inv_obj {C D : Type*} [Category* C] [Category* D] (E : C ⥤ D) [E.IsEquivalence]
    {X : C} {Y : D} (i : E.obj X ≅ Y) {f : X ⟶ X} {g : Y ⟶ Y} (h : E.map f ≫ i.hom = i.hom ≫ g) :
    ∃ j : E.inv.obj Y ≅ X, E.inv.map g ≫ j.hom = j.hom ≫ f := by
  refine ⟨E.inv.mapIso i.symm ≪≫ (E.asEquivalence.unitIso.app X).symm, ?_⟩
  have h' : g ≫ i.inv = i.inv ≫ E.map f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, i.hom_inv_id, Category.comp_id]
  change E.inv.map g ≫ E.inv.map i.inv ≫ _ = (E.inv.map i.inv ≫ _) ≫ f
  rw [← E.inv.map_comp_assoc, h', E.inv.map_comp_assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (E.asEquivalence.unitIso.inv.naturality f)

section

variable {D : Type*} [Category* D] [MonoidalCategory D] {a : End (𝟙_ D)}

/-- Whether an endomorphism of the unit object acts by an isomorphism depends on the object up to
isomorphism. -/
theorem isIso_unitScalar_of_iso {X Y : D} (i : X ≅ Y) (h : IsIso (unitScalar a Y)) :
    IsIso (unitScalar a X) := by
  have e : unitScalar a X = i.hom ≫ unitScalar a Y ≫ i.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv, comp_unitScalar]
  rw [e]
  infer_instance

/-- Automorphisms of the unit object act by isomorphisms. -/
theorem isIso_unitScalar [IsIso a] (X : D) : IsIso (unitScalar a X) := by
  unfold unitScalar
  infer_instance

end

/-- An endomorphism of the unit object acts on a direct image by an isomorphism if its pullback is
invertible. -/
theorem isIso_unitScalar_image {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D]
    [Category* D'] [MonoidalCategory D] [MonoidalCategory D'] [Preadditive D] [Preadditive D']
    {E : C ⥤ D} [E.IsEquivalence] {E' : C' ⥤ D'} [E'.IsEquivalence] {p : C ⥤ C'} {q : C' ⥤ C}
    (adj : p ⊣ q) {P : D ⥤ D'} [P.Monoidal] [P.Additive] (s : p ⋙ E' ≅ E ⋙ P) {a : End (𝟙_ D)}
    (ha : IsIso (mapUnit P a)) (N : C') : IsIso (unitScalar a (E.obj (q.obj N))) := by
  let Γ : D' ⥤ D := (E'.inv ⋙ q) ⋙ E
  let t : E.inv ⋙ p ⋙ E' ≅ P := Functor.isoWhiskerLeft E.inv s ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight E.asEquivalence.counitIso P ≪≫ P.leftUnitor
  let b : P ⊣ Γ := (E.asEquivalence.symm.toAdjunction.comp
    (adj.comp E'.asEquivalence.toAdjunction)).ofNatIsoLeft t
  refine isIso_unitScalar_of_iso (E.mapIso (q.mapIso (E'.asEquivalence.unitIso.app N))) ?_
  have h := unitScalar_rightAdjoint b a (E'.obj N)
  have := isIso_unitScalar (a := mapUnit P a) (E'.obj N)
  change IsIso (unitScalar a (Γ.obj (E'.obj N)))
  rw [h]
  infer_instance

end SatakeTheory.MainEquivalence
