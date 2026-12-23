import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport

/-!
# Transports along the values of a functor

## Main results

* `SatakeTheory.IsTransportOf.whiskerLeft`: a transport along a transformation, at parameters that
  come from another category, is one along the transformation of the values.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace SatakeTheory

/-- Transports along the values of a functor. -/
theorem IsTransportOf.whiskerLeft {O D D' : Type w} [Category.{0} O] [Category.{0} D]
    [Category.{0} D'] {K Y : SSet.{w}} {q : Y ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G} {u : D' ⥤ D}
    {t : K ⟶ nerve D'} {s e : K ⟶ Y} (h : IsTransportOf q α (t ≫ nerveMap u) s e) :
    IsTransportOf q (Functor.whiskerLeft u α) t s e := by
  obtain ⟨H, hH, hH'⟩ := h
  refine ⟨H, ?_, hH'⟩
  rw [hH, comp_whiskerRight_assoc, nerveMap_whiskerRight_nerveHomotopy]

end SatakeTheory
