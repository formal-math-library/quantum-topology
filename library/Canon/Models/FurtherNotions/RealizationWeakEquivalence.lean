import Canon.Lemmas.CobordismProgram.Realization.UnitEquivalence
import Canon.Lemmas.Export.Higher.WeakHomotopyEquiv
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Models.WeakEquivalence.BallHomotopy
import Canon.Models.WeakEquivalence.Lifting
import Canon.Models.WeakEquivalence.SimplexHelp
import Canon.Models.WeakEquivalence.TrivialFibration

/-!
# Weak equivalences of simplicial sets, tested on realizations

`SSet.IsWeakEquivalence` tests a map of simplicial sets on homotopy classes of maps into Kan
complexes. Hovey, Shipley and Smith test it on spaces instead: a map `f` is a weak equivalence when
its geometric realization is a weak homotopy equivalence, that is, a bijection on path components
and on all homotopy groups at all base points. The two tests pass the same maps.

If `f` passes the test on Kan complexes, it passes it on the singular complex of every space, so
its realization has a homotopy inverse. Conversely, let the realization of `f` be a weak homotopy
equivalence. A weak homotopy equivalence of spaces factors as a homotopy equivalence into its
mapping path space followed by a fibration, and the singular complex of the latter lifts against
the boundaries of all simplices. So the singular complex of the realization of `f` is a weak
equivalence, and `f` is one because the unit of the adjunction is one at every simplicial set.

## Main results

* `FurtherNotions.isWeakEquivalence_toSSet_map`: the singular complex of a weak homotopy equivalence of
  spaces is a weak equivalence of simplicial sets.
* `FurtherNotions.isWeakEquivalence_iff_isWeakHomotopyEquiv_toTop`: a map of simplicial sets is a weak
  equivalence exactly when its realization is a weak homotopy equivalence of spaces.
-/

universe u

open CategoryTheory Simplicial

section

open HigherCat WeakEquivalence

/-- Lifts of simplices that extend a homotopy on the boundary give a weak equivalence of singular
complexes. -/
theorem CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_helpHomotopy
    {S T : TopCat.{u}} {f : S ⟶ T}
    (hf : ∀ n, HelpHomotopy f.hom (Simplex n) (simplexBoundary n)) :
    IsWeakEquivalence (TopCat.toSSet.map f) := by
  obtain ⟨s, hs, ⟨H⟩⟩ := exists_section_homotopy (TopCat.toSSet.map (pathProj f))
    (hasLiftingProperty_boundary f hf)
  have hproj : IsWeakEquivalence (TopCat.toSSet.map (pathProj f)) :=
    isWeakEquivalence_of_homotopyInverse _ s (HomotopyClass.mk_eq_of_homotopy H) (by rw [hs])
  let i : S ⟶ pathSpace f := TopCat.ofHom (PathSpace.incl f.hom)
  have hincl : IsWeakEquivalence (TopCat.toSSet.map i) :=
    isWeakEquivalence_toSSet_map_of_isHomotopyEquiv i
      ⟨PathSpace.retr f.hom, ContinuousMap.Homotopic.refl _, ⟨PathSpace.shrink f.hom⟩⟩
  have h := hincl.comp hproj
  rwa [← Functor.map_comp] at h

end

namespace FurtherNotions

/-- The realization of a weak equivalence of simplicial sets is a weak homotopy equivalence. -/
theorem isWeakHomotopyEquiv_toTop_map {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.IsWeakEquivalence f) : (SSet.toTop.map f).hom.IsWeakHomotopyEquiv := by
  obtain ⟨g, h₁, h₂⟩ := CobordismProgram.Realization.isHomotopyEquiv_toTop_map
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat f).1 hf)
  exact Export.isWeakHomotopyEquiv_of_homotopic _ g h₁ h₂

/-- The singular complex of a weak homotopy equivalence is a weak equivalence of simplicial
sets. -/
theorem isWeakEquivalence_toSSet_map {S T : TopCat.{u}} {f : S ⟶ T}
    (hf : f.hom.IsWeakHomotopyEquiv) : SSet.IsWeakEquivalence (TopCat.toSSet.map f) :=
  (SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    (CobordismProgram.Realization.isWeakEquivalence_toSSet_map_of_helpHomotopy
      (WeakEquivalence.helpHomotopy_simplex hf))

/-- A map of simplicial sets is a weak equivalence exactly when its geometric realization is a weak
homotopy equivalence of spaces. -/
theorem isWeakEquivalence_iff_isWeakHomotopyEquiv_toTop {X Y : SSet.{u}} (f : X ⟶ Y) :
    SSet.IsWeakEquivalence f ↔ (SSet.toTop.map f).hom.IsWeakHomotopyEquiv := by
  refine ⟨isWeakHomotopyEquiv_toTop_map, fun hf => ?_⟩
  have hS := (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 (isWeakEquivalence_toSSet_map hf)
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat f).2 (HigherCat.IsWeakEquivalence.of_comp_right
    (CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit Y) ?_)
  rw [show f ≫ sSetTopAdj.unit.app Y =
    sSetTopAdj.unit.app X ≫ TopCat.toSSet.map (SSet.toTop.map f) from sSetTopAdj.unit.naturality f]
  exact (CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit X).comp hS

end FurtherNotions
