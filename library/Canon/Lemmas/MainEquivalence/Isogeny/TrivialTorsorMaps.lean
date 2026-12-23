import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.AffineTransport
import Canon.Lemmas.MainEquivalence.Uniformisation.TorsorPoints
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.TorsorSections

/-!
# Maps to a trivial torsor

The maps of a torsor to a trivial one over a map of bases are its sections: the inverse image of the
unit determines the map.

## Main definitions and results

* `AlgebraicGeometry.SchemeTorsor.unitSection`: the unit of a trivial torsor.
* `AlgebraicGeometry.SchemeTorsor.toTrivialEquiv`: maps to a trivial torsor are the sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SatakeTheory
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} (G : Over B) [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- The unit of a trivial torsor. -/
def unitSection (Y : Over B) : TorsorSection (trivial G Y) :=
  ⟨lift (𝟙 Y) 1, lift_fst _ _⟩

variable {G} {Y Y' Y'' : Over B}

/-- **The inverse image of the unit determines a map to a trivial torsor**, and every section is
one. -/
theorem bijective_pullSection_unitSection (f : Y' ⟶ Y) (P : SchemeTorsor G Y') :
    Function.Bijective fun m : MapOver f P (trivial G Y) => pullSection m (unitSection G Y) := by
  have key (s : TorsorSection P) :
      (unitSection G Y').1 ≫ (P.ofPoint s.1 s.2).hom = s.1 := P.unit_ofPoint s.1 s.2
  refine ⟨fun m m' h => MapOver.ext ?_, fun s => ?_⟩
  · let s := pullSection m (unitSection G Y)
    let e := P.ofPoint s.1 s.2
    have := e.isIso_hom
    refine (cancel_epi e.hom).1 (eq_of_unit_comp_eq (trivial G Y)
      (m := e.compOver m (Category.id_comp f)) (m' := e.compOver m' (Category.id_comp f)) ?_)
    refine (Category.assoc (unitSection G Y').1 e.hom m.hom).symm.trans (Eq.trans ?_
      (Category.assoc (unitSection G Y').1 e.hom m'.hom))
    rw [key s]
    exact (pullSection_hom m _).trans (pullSection_eq_iff.1 h.symm).symm
  · let e := P.ofPoint s.1 s.2
    let t := (trivial G Y).ofPoint (f ≫ (unitSection G Y).1)
      (by rw [Category.assoc, (unitSection G Y).2, Category.comp_id])
    have := e.isIso_hom
    have h : s.1 ≫ e.inverse.hom = (unitSection G Y').1 := by
      rw [← cancel_mono e.hom, Category.assoc, e.inverse_hom_comp, Category.comp_id, key s]
    refine ⟨e.inverse.compOver t (by simp), pullSection_eq_iff.2 ?_⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t.hom) h).trans
      ((trivial G Y).unit_ofPoint _ _))

/-- **Maps to a trivial torsor are the sections.** -/
def toTrivialEquiv (f : Y' ⟶ Y) (P : SchemeTorsor G Y') :
    MapOver f P (trivial G Y) ≃ TorsorSection P :=
  Equiv.ofBijective _ (bijective_pullSection_unitSection f P)

/-- The section of a composite is the inverse image of that of the map. -/
theorem toTrivialEquiv_compOver {f : Y' ⟶ Y} {g : Y'' ⟶ Y'} {f' : Y'' ⟶ Y} (h : g ≫ f = f')
    {P : SchemeTorsor G Y'} {Q : SchemeTorsor G Y''} (e : MapOver g Q P)
    (m : MapOver f P (trivial G Y)) :
    toTrivialEquiv f' Q (e.compOver m h) = pullSection e (toTrivialEquiv f P m) :=
  (pullSection_pullSection h rfl _).symm

end AlgebraicGeometry.SchemeTorsor

end
