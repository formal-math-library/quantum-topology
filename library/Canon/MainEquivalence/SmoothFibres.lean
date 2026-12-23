import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.MainEquivalence.SmoothElements

/-!
# Morphisms whose fibres are smooth affine schemes

A morphism of prestacks in groupoids has smooth fibres if, over each point of the target, the points
of the source are those of a smooth affine scheme.  For a prestack of elements this says that the
functor has smooth elements.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.HasSmoothFibres`, with `hasSmoothFibres_elementsProj_iff`.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {W V : ClassicalPrestack k}

/-- A morphism `θ` of prestacks in groupoids *has smooth fibres* if each point `a` of the target has
a universal map to an image `θ b`, over a smooth algebra over that of `a`. -/
def HasSmoothFibres (θ : W.toBasedCategory ⥤ᵇ V.toBasedCategory) : Prop :=
  ∀ a : V.obj, ∃ (b : W.obj) (m : a ⟶ θ.obj b), (V.p.map m).hom.toRingHom.Smooth ∧
    ∀ {c : W.obj} (f : a ⟶ θ.obj c), ∃! g : b ⟶ c, m ≫ θ.map g = f

/-- A prestack of elements has smooth fibres if and only if the functor has smooth elements. -/
theorem hasSmoothFibres_elementsProj_iff (F : V.obj ⥤ Type u) :
    HasSmoothFibres (elementsProj V F) ↔ HasSmoothElements F := by
  refine forall_congr' fun a => ⟨?_, ?_⟩
  · rintro ⟨⟨b, e⟩, m, hm, h⟩
    refine ⟨b, m, e, hm, fun {c} f x => ?_⟩
    obtain ⟨g, hg, hu⟩ := h (c := ⟨c, x⟩) f
    exact ⟨g.1, ⟨hg, g.2⟩, fun g' hg' =>
      congrArg Subtype.val (hu (CategoryOfElements.homMk _ _ g' hg'.2) hg'.1)⟩
  · rintro ⟨b, m, e, hm, h⟩
    refine ⟨⟨b, e⟩, m, hm, fun {c} f => ?_⟩
    obtain ⟨g, hg, hu⟩ := h f c.2
    exact ⟨CategoryOfElements.homMk _ _ g hg.2, hg.1, fun g' hg' =>
      CategoryOfElements.ext _ _ _ (hu g'.1 ⟨hg', g'.2⟩)⟩

end DerivedGeometry.ClassicalPrestack
