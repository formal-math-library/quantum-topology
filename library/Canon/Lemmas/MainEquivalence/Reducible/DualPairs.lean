import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Dual pairs

Let `𝒪` be a class of objects of a triangulated category and `P` a functor.  A *dual pair* is an
object `F` with an object `Y` of the target of `P` such that the maps from `F` to an object `T` of
`𝒪` are the maps from `Y` to `P T`.  If the restriction of `P` to `𝒪` has a right adjoint section,
then `Y` is the image of the reflection of `F` to `𝒪`.

## Main definitions

* `SatakeTheory.MainEquivalence.IsDualPair`: dual pairs.

## Main results

* `SatakeTheory.MainEquivalence.IsDualPair.isIso`: the image of the reflection.
-/

open CategoryTheory Function Limits Pretriangulated

namespace SatakeTheory.MainEquivalence

/-- `F` and `Y` are a **dual pair**: the maps from `F` to objects of `𝒪` are the maps from `Y` to
their images under `P`. -/
structure IsDualPair {𝒞 ℰ : Type*} [Category* 𝒞] [Category* ℰ] (𝒪 : ObjectProperty 𝒞)
    (P : 𝒞 ⥤ ℰ) {F : 𝒞} {Y : ℰ} (c : ∀ {T : 𝒞}, (F ⟶ T) → (Y ⟶ P.obj T)) : Prop where
  bijective {T : 𝒞} (h : 𝒪 T) : Bijective (c (T := T))
  map_comp {T T' : 𝒞} (h : 𝒪 T) (h' : 𝒪 T') (r : F ⟶ T) (f : T ⟶ T') : c (r ≫ f) = c r ≫ P.map f

variable {𝒞 : Type*} [Category* 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞]

namespace IsDualPair

variable {ℰ : Type*} [Category* ℰ] {𝒪 : ObjectProperty 𝒞} {P : 𝒞 ⥤ ℰ} {F : 𝒞} {Y : ℰ}
  {c : ∀ {T : 𝒞}, (F ⟶ T) → (Y ⟶ P.obj T)} (hc : IsDualPair 𝒪 P c) {A T : 𝒞} {a : A ⟶ F}
  {r : F ⟶ T} {δ : T ⟶ A⟦(1 : ℤ)⟧} (h : Triangle.mk a r δ ∈ distTriang 𝒞) (hT : 𝒪 T)
  (hA : 𝒪.leftOrthogonal A)

include hc h hT hA

theorem map_add [Preadditive ℰ] [P.Additive] {S : 𝒞} (hS : 𝒪 S) (f g : F ⟶ S) :
    c (f + g) = c f + c g := by
  obtain ⟨f, rfl⟩ : ∃ f' : T ⟶ S, f = r ≫ f' := Triangle.yoneda_exact₂ _ h f (hA _ hS)
  obtain ⟨g, rfl⟩ : ∃ g' : T ⟶ S, g = r ≫ g' := Triangle.yoneda_exact₂ _ h g (hA _ hS)
  rw [← Preadditive.comp_add, hc.map_comp hT hS, hc.map_comp hT hS, hc.map_comp hT hS,
    P.map_add, Preadditive.comp_add]

/-- The reflection of `F` has the image `Y`. -/
theorem isIso [𝒪.IsStableUnderShift ℤ]
    (hP : ∀ Y, ∃ T, 𝒪 T ∧ Nonempty (P.obj T ≅ Y) ∧
      ∀ S, 𝒪 S → ∀ f : P.obj S ⟶ P.obj T, ∃ g, P.map g = f) : IsIso (c r) := by
  obtain ⟨T', hT', ⟨i⟩, h'⟩ := hP Y
  obtain ⟨r', hr'⟩ := (hc.bijective hT').2 i.inv
  obtain ⟨f, rfl⟩ : ∃ f : T ⟶ T', r' = r ≫ f := Triangle.yoneda_exact₂ _ h r' (hA _ hT')
  rw [hc.map_comp hT hT'] at hr'
  obtain ⟨S, hS, ⟨j⟩, h''⟩ := hP (P.obj T)
  obtain ⟨u, hu⟩ := h'' T hT j.inv
  obtain ⟨g, hg⟩ := h'' T hT (P.map f ≫ i.hom ≫ c r ≫ j.inv)
  have h₁ : r ≫ g = r ≫ u := (hc.bijective hS).1 <| by
    rw [hc.map_comp hT hS, hc.map_comp hT hS, hg, hu, reassoc_of% hr', i.inv_hom_id_assoc]
  obtain ⟨v, hv⟩ : ∃ v : A⟦(1 : ℤ)⟧ ⟶ S, g - u = δ ≫ v :=
    Triangle.yoneda_exact₃ _ h _ (show r ≫ (g - u) = 0 by simp [h₁])
  rw [𝒪.leftOrthogonal.le_shift 1 _ hA v hS, comp_zero, sub_eq_zero] at hv
  refine ⟨P.map f ≫ i.hom, by rw [reassoc_of% hr', i.inv_hom_id], ?_⟩
  rw [← cancel_mono j.inv, Category.assoc, Category.assoc, ← hg, hv, hu, Category.id_comp]

end IsDualPair

end SatakeTheory.MainEquivalence
