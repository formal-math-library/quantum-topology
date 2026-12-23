import Canon.DerivedGeometry.ClassicalDeRham
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.Varieties
import Mathlib.RingTheory.RingHom.Smooth

/-!
# Smooth maps from rational points

Over an algebraically closed field a smooth map from a rational point of a prestack in groupoids to
a point over an algebra that is not zero has a retraction.

## Main results

* `SatakeTheory.exists_comp_eq_id_of_smooth`
-/

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {Q : ClassicalPrestack k}

/-- **Smooth maps from a rational point have a retraction.** -/
theorem exists_comp_eq_id_of_smooth {y z : Q.obj} (e : Q.p.obj y ≅ CommAlgCat.of k k) {m : y ⟶ z}
    (hm : (Q.p.map m).hom.toRingHom.Smooth) [Nontrivial (Q.p.obj z)] :
    ∃ r : z ⟶ y, m ≫ r = 𝟙 y := by
  have : Algebra.FiniteType k (Q.p.obj z) := by
    have h := (RingHom.FiniteType.of_finitePresentation hm.finitePresentation).comp
      (RingHom.FiniteType.of_surjective e.inv.hom.toRingHom
        (ConcreteCategory.bijective_of_isIso e.inv).2)
    refine RingHom.finiteType_algebraMap.1 ?_
    rwa [← (e.inv ≫ Q.p.map m).hom.comp_algebraMap]
  obtain ⟨ψ⟩ := DerivedGeometry.exists_algHom_of_isAlgClosed (k := k) (R := Q.p.obj z)
  have h : Q.p.map m ≫ CommAlgCat.ofHom ψ ≫ e.inv = 𝟙 _ :=
    (cancel_epi e.inv).1 (CommAlgCat.hom_ext (Subsingleton.elim _ _))
  obtain ⟨r, ⟨-, hr⟩, -⟩ := Q.existsUnique_factor m (𝟙 y) (CommAlgCat.ofHom ψ ≫ e.inv)
    (h.trans (Q.p.map_id y).symm)
  exact ⟨r, hr⟩

end SatakeTheory
