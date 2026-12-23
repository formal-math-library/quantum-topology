import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.DerivedGeometry.QCohPointValues
import Canon.Lemmas.InfinityCat.Monadicity.RestrictionComonadic

/-!
# Limits of quasi-coherent sheaves are computed point by point

Quasi-coherent sheaves are the coCartesian sections of the modules over the algebras of the
points, and in a coCartesian fibration a cone of sections is a limit cone when its values are.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.1.

## Main results

* `SatakeTheory.isFinalCone_qcoh`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {Z : Prestack k} {L : SSet.{u + 1}}

/-- **A cone of quasi-coherent sheaves is a limit cone when its values are.** -/
theorem isFinalCone_qcoh {h : L ⊗ Δ[1] ⟶ (QCoh Z : SSet.{u + 1})}
    {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hk : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) (y : (dgPoints Z : SSet.{u + 1}) _⦋0⦌)
      (hy : (dgPoints.algebra Z).app _ y = algebraVertex R),
      IsFinalCone (h ≫ pointValue hy) ((pointValue hy).app _ x)) : IsFinalCone h x := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨Ψ, hΨ⟩ := exists_qcohIso hM Z
  refine IsFinalCone.of_isFullInclusion (isFullInclusion_of_isIso Ψ.symm)
    (isFinalCone_coCartesianSections (hM.of_isPullback isPullback_moduleOneProj) rfl fun y => ?_)
  have he : evalToFibre (moduleOneProj k) (rfl : fst _ Δ[0] ≫ dgPoints.algebra Z = _) y =
      Ψ.hom ≫ underlyingEvaluation Z y ≫ (moduleFibreIso _).inv :=
    (cancel_mono (InfinityCat.fibre (moduleOneProj k) _).ι).1
      ((evalToFibre_ι _ y).trans (hΨ y).symm)
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((dgPoints.algebra Z).app _ y)
  have key : ∀ (v : (DGAlgebra k) _⦋0⦌) (_ : v = algebraVertex R)
      (e : (QCoh Z : SSet.{u + 1}) ⟶ underlying (modProj v)),
      e ≫ (underlying (modProj v)).ι ≫ (Mod v).ι = pointValue hR.symm ≫ moduleCategoryIncl R →
        IsFinalCone (h ≫ e) (e.app _ x) := by
    rintro v rfl e he
    exact (cancel_mono (moduleCategoryIncl R)).1 he ▸ hk R y hR.symm
  have hy := key _ hR.symm (underlyingEvaluation Z y) (by
    rw [pointValue_incl, underlyingEvaluation, SSet.Subcomplex.lift_ι_assoc, Category.assoc]
    refine (congrArg ((QCoh Z).ι ≫ ·) (SSet.Subcomplex.lift_ι _ _)).trans ?_
    ext d z
    rfl)
  refine IsFinalCone.of_isFullInclusion (isFullInclusion_of_isIso (moduleFibreIso _)) ?_
  have e : Ψ.inv ≫ evalToFibre (moduleOneProj k) (rfl : fst _ Δ[0] ≫ dgPoints.algebra Z = _) y ≫
      (moduleFibreIso _).hom = underlyingEvaluation Z y := by
    rw [he, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  rw [← e] at hy
  rw [Category.assoc, Category.assoc]
  exact hy

end SatakeTheory
