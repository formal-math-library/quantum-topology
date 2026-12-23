import Canon.AlgebraicTopology.Quasicategory.Operad.Cartesian
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# Colimits of a shape, by strongly initial cocones and by initial cocones

The library has two notions of a colimit cocone under a diagram of simplicial sets.  For
`InfinityCat.IsColimitCocone` the cocone is a strongly initial vertex of the alternative slice, for
`SSet.IsColimitCocone` the mapping spaces out of it are contractible.  A cocone of the first kind is
one of the second kind, and in an ∞-category the two agree; so do then the conditions that all
colimits of a shape exist and that a functor preserves them.

## Main results

* `SharedLemmasB.admitsColimitsOfShape_iff_hasColimitsOfShape`
* `SharedLemmasB.preservesColimitCoconesOfShape_iff_preservesColimitsOfShape`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace SharedLemmasB

variable {X Y K : SSet.{u}}

/-- If every diagram of shape `K` in a simplicial set has a colimit cocone by strongly initial
vertices, then it has one by contractible mapping spaces. -/
theorem admitsColimitsOfShape_of_hasColimitsOfShape (h : InfinityCat.HasColimitsOfShape K X) :
    AdmitsColimitsOfShape X K := fun p => by
  obtain ⟨g, x, hg, hx⟩ := h p
  obtain ⟨c, rfl, rfl⟩ := exists_coconeCylinder_eq g x hg hx.1
  exact ⟨c, InfinityCat.IsColimitCocone.sset hx⟩

/-- In an ∞-category the cocones that are colimits by contractible mapping spaces are those that
are colimits by strongly initial vertices. -/
theorem ssetIsColimitCocone_iff [Quasicategory X] {p : K ⟶ X} (c : (coconeSpace p) _⦋0⦌) :
    SSet.IsColimitCocone c ↔ InfinityCat.IsColimitCocone (coconeCylinder c) (coconeApex c) :=
  ⟨InfinityCat.isColimitCocone_of_sset, InfinityCat.IsColimitCocone.sset⟩

/-- **The two conditions that an ∞-category has all colimits of a shape agree.** -/
theorem admitsColimitsOfShape_iff_hasColimitsOfShape [Quasicategory X] :
    AdmitsColimitsOfShape X K ↔ InfinityCat.HasColimitsOfShape K X :=
  ⟨fun h p => (h p).elim fun c hc => ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c,
    InfinityCat.isColimitCocone_of_sset hc⟩, admitsColimitsOfShape_of_hasColimitsOfShape⟩

/-- **The two conditions that a functor of ∞-categories preserves colimits of a shape agree.** -/
theorem preservesColimitCoconesOfShape_iff_preservesColimitsOfShape [Quasicategory X]
    [Quasicategory Y] (F : X ⟶ Y) :
    PreservesColimitCoconesOfShape F K ↔ InfinityCat.PreservesColimitsOfShape K F := by
  constructor
  · intro h g x hx
    obtain ⟨c, hg, hc⟩ := exists_coconeCylinder_eq g x rfl hx.1
    rw [← hg, ← hc] at hx
    have := (ssetIsColimitCocone_iff _).1 ((mapsToColimit_iff F c).1 (h _ c hx.sset))
    rwa [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap, hg, hc] at this
  · intro h p c hc
    have := h _ _ ((ssetIsColimitCocone_iff c).1 hc)
    rw [mapsToColimit_iff, ssetIsColimitCocone_iff, coconeCylinder_coconeSpaceMap,
      coconeApex_coconeSpaceMap]
    exact this

end SharedLemmasB
