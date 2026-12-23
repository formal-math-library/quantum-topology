import Mathlib.CategoryTheory.Monoidal.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Maps from a system that vanish on lower terms

Let `P` be a functor from the integers to a triangulated category, for example the crystals of
operators on a curve with zeros of growing order at finitely many points.  An object `K` is
*eventually orthogonal* to `P` if every map from a term of `P` to `K` vanishes on a lower term.
Extensions of such objects are such objects.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.eventuallyOrthogonal`: the objects `K`.
* `SatakeTheory.CoarseFunctor.eventuallyOrthogonal_obj₂`: extensions.
* `SatakeTheory.CoarseFunctor.eventuallyOrthogonal_tensor`: tensor products of systems.
* `SatakeTheory.CoarseFunctor.eventuallyOrthogonal_of_square`: objects that a functor carries to zero.
* `SatakeTheory.CoarseFunctor.exists_map_eq_of_square`: maps that come from lower terms.
-/

open CategoryTheory Limits MonoidalCategory Pretriangulated

namespace SatakeTheory.CoarseFunctor

variable {C D : Type*} [Category* C] [Category* D]

/-- The objects to which every map from a term of a system vanishes on a lower term. -/
def eventuallyOrthogonal [HasZeroMorphisms C] (P : ℤ ⥤ C) : ObjectProperty C := fun K =>
  ∀ (n : ℤ) (g : P.obj n ⟶ K), ∃ (m : ℤ) (h : m ≤ n), P.map (homOfLE h) ≫ g = 0

/-- Isomorphic systems have the same eventually orthogonal objects. -/
theorem eventuallyOrthogonal_of_iso [HasZeroMorphisms C] {P P' : ℤ ⥤ C} (e : P ≅ P') {K : C}
    (hK : eventuallyOrthogonal P K) : eventuallyOrthogonal P' K := by
  intro n g
  obtain ⟨m, h, h0⟩ := hK n (e.hom.app n ≫ g)
  refine ⟨m, h, (cancel_epi (e.hom.app m)).1 ?_⟩
  rw [← e.hom.naturality_assoc, h0, comp_zero]

/-- A composite system is eventually orthogonal to an object as soon as the maps from its terms
vanish on lower terms. -/
theorem eventuallyOrthogonal_comp {B : Type*} [Category* B] [HasZeroMorphisms D] {P : ℤ ⥤ C}
    {S : C ⥤ B} {E : B ⥤ D} {K : D}
    (h : ∀ (n : ℤ) (f : E.obj (S.obj (P.obj n)) ⟶ K),
      ∃ (m : ℤ) (h : m ≤ n), E.map (S.map (P.map (homOfLE h))) ≫ f = 0) :
    eventuallyOrthogonal (P ⋙ S ⋙ E) K :=
  h

section Square

variable {C' D' : Type*} [Category* C'] [Category* D'] {L : C ⥤ D} {L' : C' ⥤ D'} {E : C' ⥤ C}
  {E' : D' ⥤ D} (s : L' ⋙ E' ≅ E ⋙ L) {P : ℤ ⥤ C'}

include s

/-- If the objects that a functor carries to zero are eventually orthogonal to a system, so are
those that an isomorphic functor carries to zero. -/
theorem eventuallyOrthogonal_of_square [HasZeroMorphisms C] [HasZeroMorphisms C']
    [HasZeroMorphisms D'] [E.Full] [E.EssSurj] [E.PreservesZeroMorphisms] [E'.Faithful]
    (h : ∀ K, IsZero (L'.obj K) → eventuallyOrthogonal P K) {K : C} (hK : IsZero (L.obj K)) :
    eventuallyOrthogonal (P ⋙ E) K := by
  intro n g
  let i := E.objObjPreimageIso K
  obtain ⟨f, hf⟩ := E.map_surjective (g ≫ i.inv)
  obtain ⟨m, h, h0⟩ := h _ ((IsZero.iff_id_eq_zero _).2 (E'.map_injective
    ((hK.of_iso (s.app _ ≪≫ L.mapIso i)).eq_of_src _ _))) n f
  refine ⟨m, h, (cancel_mono i.inv).1 ?_⟩
  rw [Category.assoc, ← hf, Functor.comp_map, ← E.map_comp, h0, E.map_zero, zero_comp]

/-- Maps between values of a functor that come from lower terms of a system do so for every functor
that is isomorphic to it through fully faithful functors. -/
theorem exists_map_eq_of_square [E.Full] [E'.Faithful] {n : ℤ} {K : C'}
    {v : L'.obj (P.obj n) ⟶ L'.obj K}
    (h : ∃ (m : ℤ) (h : m ≤ n) (φ : E.obj (P.obj m) ⟶ E.obj K), L.map φ =
      L.map (E.map (P.map (homOfLE h))) ≫ s.inv.app (P.obj n) ≫ E'.map v ≫ s.hom.app K) :
    ∃ (m : ℤ) (h : m ≤ n) (φ : P.obj m ⟶ K), L'.map φ = L'.map (P.map (homOfLE h)) ≫ v := by
  obtain ⟨m, h, φ, hφ⟩ := h
  refine ⟨m, h, E.preimage φ, E'.map_injective ((cancel_mono (s.hom.app K)).1 ?_)⟩
  refine (s.hom.naturality _).trans ?_
  have h₁ := s.hom.naturality (P.map (homOfLE h))
  dsimp at h₁ ⊢
  rw [E.map_preimage, hφ, E'.map_comp, Category.assoc, ← reassoc_of% h₁]
  simp

end Square

section Tensor

variable [Preadditive C] [Preadditive D] [MonoidalCategory D] [MonoidalPreadditive D]

/-- **Tensor products of systems**: it suffices to represent the maps out of the products with each
term of the second system by an object that is eventually orthogonal to the first. -/
theorem eventuallyOrthogonal_tensor {F : C ⥤ D} [F.PreservesZeroMorphisms] {P : ℤ ⥤ C} {L : ℤ ⥤ D}
    {K : D} (h : ∀ n, ∃ (V : C) (θ : F.obj V ⊗ L.obj n ⟶ K), eventuallyOrthogonal P V ∧
      ∀ U, Function.Surjective fun φ : U ⟶ V => F.map φ ▷ L.obj n ≫ θ) :
    eventuallyOrthogonal (P ⋙ F ⊗ L) K := by
  intro n g
  obtain ⟨V, θ, hV, hθ⟩ := h n
  obtain ⟨φ, rfl⟩ := hθ _ g
  obtain ⟨m, hm, h0⟩ := hV n φ
  refine ⟨m, hm, ?_⟩
  change (F.map (P.map (homOfLE hm)) ⊗ₘ L.map (homOfLE hm)) ≫ F.map φ ▷ L.obj n ≫ θ = 0
  rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, ← F.map_comp, h0, F.map_zero,
    MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]

end Tensor

section Triangulated

variable [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] {P : ℤ ⥤ C}

/-- **Extensions** of eventually orthogonal objects are eventually orthogonal. -/
theorem eventuallyOrthogonal_obj₂ {T : Triangle C} (hT : T ∈ distTriang C)
    (h₁ : eventuallyOrthogonal P T.obj₁) (h₃ : eventuallyOrthogonal P T.obj₃) :
    eventuallyOrthogonal P T.obj₂ := by
  intro n g
  obtain ⟨m, hm, h0⟩ := h₃ n (g ≫ T.mor₂)
  obtain ⟨f, hf⟩ := Triangle.coyoneda_exact₂ T hT (P.map (homOfLE hm) ≫ g) (by simpa using h0)
  obtain ⟨l, hl, h1⟩ := h₁ m f
  refine ⟨l, hl.trans hm, ?_⟩
  rw [← homOfLE_comp hl hm, P.map_comp, Category.assoc, hf, reassoc_of% h1, zero_comp]

end Triangulated

end SatakeTheory.CoarseFunctor
