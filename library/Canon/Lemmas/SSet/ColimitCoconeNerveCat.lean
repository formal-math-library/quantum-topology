import Canon.InfinityCat.RightExact
import Canon.Lemmas.InfinityCat.NerveSlice
import Canon.Lemmas.SSet.CoconeSpaceAltSlice
import Canon.Lemmas.SSet.HomInitialDiscreteFibration

/-!
# Colimit cocones in the nerve of a category

In the nerve of a category `D`, the cocones under a diagram `p : K ⟶ nerve D` form a simplicial
set over `nerve D` whose projection is a discrete left fibration.  For such a simplicial set a
vertex has contractible mapping spaces to every vertex exactly when it is strongly initial, so
the colimit cocones of `SSet.IsColimitCocone`, which are initial for mapping spaces in the cocone
space, are those of `InfinityCat.IsColimitCocone`, which are strongly initial in the alternative
slice.

## Main results

* `SSet.isColimitCocone_nerve_iff_infinityCat`: a cocone in the nerve of a category is a colimit
  cocone exactly when its legs are a colimit cocone with vertex its apex.
* `SSet.exists_isColimitCocone_nerve_iff_exists_infinityCat`: a diagram in the nerve of a category
  has a colimit cocone exactly when it is the restriction of a colimit cocone.
* `SSet.forall_mapsToColimit_nerve_iff_infinityCat`: a map of nerves of categories carries the
  colimit cocones of finite diagrams to colimit cocones exactly when it is right exact.
-/

universe v u

namespace SSet

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory Simplicial

variable {D D' : Type (max u v)} [Category.{v} D] [Category.{v} D'] {K : SSet.{max u v}}

/-- A cocone in the nerve of a category is a colimit cocone exactly when its legs are a colimit
cocone with vertex its apex. -/
theorem isColimitCocone_nerve_iff_infinityCat {p : K ⟶ nerve D} (c : (coconeSpace p) _⦋0⦌) :
    IsColimitCocone c ↔ InfinityCat.IsColimitCocone (coconeCylinder c) (coconeApex c) := by
  rw [InfinityCat.isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (ι₀_coconeCylinder c)
      (ι₁_coconeCylinder c), ← coconeSpaceToAltSlice_app_zero,
    ← isHomInitial_iff_isStronglyInitial_of_isDiscreteLeftFibration
      (InfinityCat.altSlice.isDiscreteLeftFibration_proj_nerve p)]
  exact (isHomInitial_iff_of_iso (asIso (coconeSpaceToAltSlice p)) c).symm

/-- A diagram in the nerve of a category has a colimit cocone exactly when it is the restriction
of a colimit cocone. -/
theorem exists_isColimitCocone_nerve_iff_exists_infinityCat (p : K ⟶ nerve D) :
    (∃ c : (coconeSpace p) _⦋0⦌, IsColimitCocone c) ↔
      ∃ (h : K ⊗ Δ[1] ⟶ nerve D) (x : (nerve D) _⦋0⦌),
        ι₀ ≫ h = p ∧ InfinityCat.IsColimitCocone h x := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨coconeCylinder c, coconeApex c, ι₀_coconeCylinder c,
      (isColimitCocone_nerve_iff_infinityCat c).1 hc⟩
  · rintro ⟨h, x, hp, hh⟩
    obtain ⟨c, rfl, rfl⟩ := exists_coconeCylinder_eq h x hp hh.1
    exact ⟨c, (isColimitCocone_nerve_iff_infinityCat c).2 hh⟩

/-- A map of nerves of categories carries the colimit cocones of the diagrams indexed by finite
simplicial sets to colimit cocones exactly when it is right exact. -/
theorem forall_mapsToColimit_nerve_iff_infinityCat (F : nerve D ⟶ nerve D') :
    (∀ (K : SSet.{max u v}) [K.Finite] (p : K ⟶ nerve D) (c : (coconeSpace p) _⦋0⦌),
        IsColimitCocone c → MapsToColimit F c) ↔ InfinityCat.IsRightExact F := by
  constructor
  · intro H K _ h x hh
    obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
    have h1 := (mapsToColimit_iff F c).1
      (H K _ c ((isColimitCocone_nerve_iff_infinityCat c).2 (by rwa [hc, hx])))
    rw [isColimitCocone_nerve_iff_infinityCat, coconeCylinder_coconeSpaceMap,
      coconeApex_coconeSpaceMap, hc, hx] at h1
    exact h1
  · intro H K _ p c hc
    rw [mapsToColimit_iff, isColimitCocone_nerve_iff_infinityCat, coconeCylinder_coconeSpaceMap,
      coconeApex_coconeSpaceMap]
    exact H K _ _ ((isColimitCocone_nerve_iff_infinityCat c).1 hc)

end SSet
