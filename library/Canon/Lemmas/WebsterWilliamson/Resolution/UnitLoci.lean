import Canon.Lemmas.WebsterWilliamson.Resolution.Acyclic
import Canon.Lemmas.WebsterWilliamson.Resolution.FreeSheaf

/-!
# Covers by the loci of invertible functions

Let two functions with the sum one generate a cover: locally one of them is invertible. Then the
free sheaves take the cover of a presheaf by the loci of two such functions to a square that is a
pullback and a pushout.
-/

universe v u

open CategoryTheory Opposite

noncomputable section

namespace WebsterWilliamson.Resolution

/-- The square of two subfunctors and their intersection is a pullback. -/
theorem isPullback_interSquare {C : Type u} [Category.{v} C] {W : C ⥤ Type v}
    (G₁ G₂ : Subfunctor W) : (interSquare G₁ G₂).IsPullback :=
  .of_forall_isPullback_app fun q ↦ (Limits.Types.isPullback_iff _ _ _ _).2
    ⟨((interSquare G₁ G₂).map ((evaluation _ _).obj q)).fac,
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : G₁.obj q ↦ z.1) h.1), fun x y h ↦ ⟨⟨x.1, x.2, by
        have h : x.1 = y.1 := h
        exact h ▸ y.2⟩, rfl, Subtype.ext h⟩⟩

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Type v} [CommRing R]
  [HasSheafify J (ModuleCat.{v} R)] {O : Cᵒᵖ ⥤ CommRingCat.{v}}

/-- The free sheaves take covers by the loci of invertible functions to pushouts, if one of two
functions with the sum one is locally invertible. -/
theorem isUnitLocal_freeSheaf (h : ∀ (q : C) (a b : O.obj (op q)), a + b = 1 → ∃ T ∈ J q,
    ∀ ⦃p : C⦄ (f : p ⟶ q), T f → IsUnit ((O.map f.op).hom a) ∨ IsUnit ((O.map f.op).hom b)) :
    IsUnitLocal (freeSheaf J R) O := by
  refine fun W a b hab ↦ ⟨(isPullback_interSquare _ _).map_freeSheaf (fun _ ↦ Subtype.val_injective)
    fun _ ↦ Subtype.val_injective, Square.isCovered_map_freeSheaf fun q x ↦ ?_⟩
  obtain ⟨c, hc⟩ := hab (op q) x
  obtain ⟨T, hT, h⟩ := h q _ _ hc
  refine ⟨T, hT, fun p f hf ↦ (h f hf).imp (fun h ↦ ?_) fun h ↦ ?_⟩
  · rw [map_mul, IsUnit.mul_iff] at h
    exact ⟨⟨_, (congrArg IsUnit (value_map a f.op x)).mpr h.2⟩, rfl⟩
  · exact ⟨⟨_, (congrArg IsUnit (value_map b f.op x)).mpr h⟩, rfl⟩

end WebsterWilliamson.Resolution
