import Mathlib.CategoryTheory.Retract
import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Exact functors of triangulated categories, as a property

A functor is exact when it carries the first two morphisms of every distinguished triangle to those
of a distinguished triangle.  Nothing is asked of the connecting morphisms, so no compatibility with
shifts has to be given.

## Main definitions and results

* `SatakeTheory.IsExactFunctor`: exactness, with `comp`, `isZero`, `additive`, `nonempty_shiftIso`.
* `SatakeTheory.eq_zero_of_negShift`: no maps from a shift without maps to the inverse shift.
* `SatakeTheory.nonempty_retract_of_isSplitEpi`: the fibre of a split epimorphism is a retract.
-/

universe v v' v'' u u' u'' w

open CategoryTheory Limits Pretriangulated ZeroObject

namespace SatakeTheory

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {E : Type u''} [Category.{v''} E] [HasZeroObject E] [HasShift E ℤ] [Preadditive E]
  [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- A functor is exact when the first two morphisms of a distinguished triangle go to the first two
of one. -/
def IsExactFunctor (G : C ⥤ D) : Prop :=
  ∀ T ∈ distTriang C, ∃ δ, Triangle.mk (G.map T.mor₁) (G.map T.mor₂) δ ∈ distTriang D

namespace IsExactFunctor

variable {G : C ⥤ D} (hG : IsExactFunctor G)

include hG

/-- A composite of exact functors is exact. -/
theorem comp {H : D ⥤ E} (hH : IsExactFunctor H) : IsExactFunctor (G ⋙ H) := fun T hT =>
  (hG T hT).elim fun _ h => hH _ h

/-- An exact functor keeps zero objects. -/
theorem isZero {A : C} (hA : IsZero A) : IsZero (G.obj A) := by
  obtain ⟨δ, h⟩ := hG _ (contractible_distinguished A)
  exact (Triangle.isZero₃_of_isIso₁ _ h (inferInstanceAs (IsIso (G.map (𝟙 A))))).of_iso
    (G.mapIso (hA.iso (isZero_zero C)))

/-- An exact functor keeps zero morphisms. -/
theorem map_zero (A B : C) : G.map (0 : A ⟶ B) = 0 := by
  rw [← zero_comp (f := (0 : 0 ⟶ B)) (X := A), G.map_comp,
    (hG.isZero (isZero_zero C)).eq_zero_of_tgt (G.map 0), zero_comp]

/-- An exact functor is additive. -/
theorem additive : G.Additive := by
  have : G.PreservesZeroMorphisms := ⟨hG.map_zero⟩
  have (A B : C) : PreservesBinaryBiproduct A B G := by
    have : Mono (G.biprodComparison A B) := by
      rw [Preadditive.mono_iff_cancel_zero]
      intro Z f hf
      obtain ⟨δ, h⟩ := hG _ (binaryBiproductTriangle_distinguished A B)
      have h₂ : f ≫ G.map biprod.snd = 0 := by simpa using hf =≫ biprod.snd
      obtain ⟨g, rfl⟩ : ∃ g, f = g ≫ G.map biprod.inl := Triangle.coyoneda_exact₂ _ h f h₂
      have h₁ := hf =≫ biprod.fst
      rw [Category.assoc, Category.assoc, Functor.biprodComparison_fst, ← G.map_comp,
        biprod.inl_fst, G.map_id, Category.comp_id, zero_comp] at h₁
      rw [h₁, zero_comp]
    exact preservesBinaryBiproduct_of_mono_biprodComparison _
  have : PreservesBinaryBiproducts G := ⟨fun {A B} => this A B⟩
  exact Functor.additive_of_preservesBinaryBiproducts G

/-- An exact functor commutes with the shift on objects. -/
theorem nonempty_shiftIso (A : C) : Nonempty (G.obj (A⟦(1 : ℤ)⟧) ≅ (G.obj A)⟦(1 : ℤ)⟧) := by
  obtain ⟨δ, h⟩ := hG _ (contractible_distinguished₂ A)
  have := (Triangle.isZero₂_iff_isIso₃ _ h).1 (hG.isZero (isZero_zero C))
  exact ⟨@asIso _ _ _ _ δ this⟩

/-- An exact functor commutes with the inverse shift on objects. -/
theorem nonempty_negShiftIso (A : C) :
    Nonempty (G.obj (A⟦(-1 : ℤ)⟧) ≅ (G.obj A)⟦(-1 : ℤ)⟧) := by
  obtain ⟨i⟩ := hG.nonempty_shiftIso (A⟦(-1 : ℤ)⟧)
  exact ⟨(shiftShiftNeg (G.obj (A⟦(-1 : ℤ)⟧)) (1 : ℤ)).symm ≪≫
    (shiftFunctor D (-1 : ℤ)).mapIso (i.symm ≪≫ G.mapIso (shiftNegShift A (1 : ℤ)))⟩

end IsExactFunctor

/-- A functor isomorphic to an exact one is exact. -/
theorem IsExactFunctor.of_iso {G G' : C ⥤ D} (e : G ≅ G') (hG : IsExactFunctor G) :
    IsExactFunctor G' := fun T hT => by
  obtain ⟨δ, h⟩ := hG T hT
  have h' : (e.inv.app T.obj₃ ≫ δ ≫ (shiftFunctor D (1 : ℤ)).map (e.hom.app T.obj₁)) ≫
      (shiftFunctor D (1 : ℤ)).map (e.inv.app T.obj₁) = e.inv.app T.obj₃ ≫ δ := by
    simp [← Functor.map_comp]
  exact ⟨_, isomorphic_distinguished _ h _ (Triangle.isoMk _ _ (e.symm.app _) (e.symm.app _)
    (e.symm.app _) (e.inv.naturality _) (e.inv.naturality _) h')⟩

/-- **Exactness is tested by exact functors that are jointly fully faithful.** -/
theorem IsExactFunctor.of_comp {I : Type w} {E : I → Type u''} [∀ i, Category.{v''} (E i)]
    [∀ i, HasZeroObject (E i)] [∀ i, HasShift (E i) ℤ] [∀ i, Preadditive (E i)]
    [∀ i (n : ℤ), (shiftFunctor (E i) n).Additive] [∀ i, Pretriangulated (E i)]
    {G : C ⥤ D} {H : ∀ i, D ⥤ E i} (hH : ∀ i, IsExactFunctor (H i))
    (hff : ∀ A B : D, Function.Bijective fun (φ : A ⟶ B) i => (H i).map φ)
    (h : ∀ i, IsExactFunctor (G ⋙ H i)) : IsExactFunctor G := fun T hT => by
  obtain ⟨Q, q, δ, hQ⟩ := distinguished_cocone_triangle (G.map T.mor₁)
  have key : ∀ i, ∃ θ : (H i).obj Q ≅ (H i).obj (G.obj T.obj₃),
      (H i).map q ≫ θ.hom = (H i).map (G.map T.mor₂) := fun i => by
    obtain ⟨δ₁, h₁⟩ := hH i _ hQ
    obtain ⟨δ₂, h₂⟩ := h i T hT
    obtain ⟨e, -, he⟩ := exists_iso_of_arrow_iso _ _ h₁ h₂ (Iso.refl _)
    exact ⟨Triangle.π₃.mapIso e, (e.hom.comm₂.trans (he ▸ Category.id_comp _))⟩
  choose θ hθ using key
  obtain ⟨t, ht⟩ := (hff _ _).2 fun i => (θ i).hom
  obtain ⟨t', ht'⟩ := (hff _ _).2 fun i => (θ i).inv
  have ht := congrFun ht
  have ht' := congrFun ht'
  have h₁ : t ≫ t' = 𝟙 Q := (hff _ _).1 (funext fun i => by simp [ht, ht'])
  have h₂ : t' ≫ t = 𝟙 _ := (hff _ _).1 (funext fun i => by simp [ht, ht'])
  have hq : q ≫ t = G.map T.mor₂ := (hff _ _).1 (funext fun i => by simp [ht, hθ])
  refine ⟨t' ≫ δ, isomorphic_distinguished _ hQ _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _)
    ⟨t', t, h₂, h₁⟩ ((Category.comp_id _).trans (Category.id_comp _).symm) ?_ ?_)⟩
  · exact (hq ▸ (Category.assoc _ _ _).trans (h₁ ▸ rfl) : G.map T.mor₂ ≫ t' = q ≫ 𝟙 Q).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (congrArg ((t' ≫ δ) ≫ ·) ((shiftFunctor D (1 : ℤ)).map_id _)).trans (Category.comp_id _)

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- There are no maps from a shift if there are none to the inverse shift. -/
theorem eq_zero_of_negShift {A N : C} (h : ∀ φ : A ⟶ N⟦(-1 : ℤ)⟧, φ = 0)
    (φ : A⟦(1 : ℤ)⟧ ⟶ N) : φ = 0 :=
  (shiftFunctor C (-1 : ℤ)).map_injective ((cancel_epi (shiftShiftNeg A (1 : ℤ)).inv).1
    ((h _).trans (h _).symm))

/-- The fibre of a split epimorphism is a retract of its source. -/
theorem nonempty_retract_of_isSplitEpi {F A B : C} {f : F ⟶ A} {a : A ⟶ B} {δ : B ⟶ F⟦(1 : ℤ)⟧}
    (h : Triangle.mk f a δ ∈ distTriang C) [IsSplitEpi a] : Nonempty (Retract F A) := by
  have hfa : f ≫ a = 0 := comp_distTriang_mor_zero₁₂ _ h
  obtain ⟨ρ, hρ⟩ : ∃ ρ : A ⟶ F, 𝟙 A - a ≫ section_ a = ρ ≫ f :=
    Triangle.coyoneda_exact₂ _ h _ (by
      change (𝟙 A - a ≫ section_ a) ≫ a = 0
      simp)
  have hm : Mono f :=
    Triangle.mono₁ _ h (Triangle.mor₃_eq_zero_of_epi₂ _ h (inferInstanceAs (Epi a)))
  exact ⟨⟨f, ρ, (cancel_mono f).1 (by
    rw [Category.assoc, ← hρ, Preadditive.comp_sub, reassoc_of% hfa, zero_comp, sub_zero,
      Category.comp_id, Category.id_comp])⟩⟩

end SatakeTheory
