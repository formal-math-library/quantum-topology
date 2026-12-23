import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.BoundedBelowFinite
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.StackInvariance
import Canon.Lemmas.MainEquivalence.CompactValues.Proofs.FlatBaseChange
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.AffineTruncations
import Canon.Lemmas.FurtherNotions.LocallyFiniteType.Proofs.FiniteTypeColimit

/-!
# Functions on affine schemes locally almost of finite type

The homology of the functions on an affine derived scheme locally almost of finite type is finitely
generated over the functions in degree zero.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry I*, Chapter 2, 1.6-1.7.

## Main results

* `SatakeTheory.MainEquivalence.finite_hom_of_isStronglyInitial`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.animatedAlgebras CommDGAlgCat

attribute [local instance] DivisionRing.toRatAlgebra linearModules

variable {k : Type u} [Field k] [CharZero k] {Q : {R : CommDGAlgCat.{u} k // IsSemifree R}}
  {R : Prestack k}

/-- The algebra of an affine prestack locally almost of finite type is almost of finite type. -/
theorem isAlmostFiniteType_of_isStronglyInitial (hR : IsLocallyAlmostOfFiniteType R)
    {y : R.points _⦋0⦌} (hy : IsStronglyInitial y) : IsAlmostFiniteType (R.proj.app _ y) := by
  obtain ⟨u, hu, huy⟩ := leftFibrations.exists_map_of_isStronglyInitial
    (Prestack.Spec (R.proj.app _ y)).property R.proj hy (Spec.identityPoint _)
    (Spec.proj_identityPoint _)
  let f : R ⟶ Prestack.Spec (R.proj.app _ y) := ObjectProperty.homMk (Over.homMk u hu)
  refine FurtherNotions.LocallyFiniteType.isAlmostFiniteType_of_isLocallyAlmostOfFiniteType
    (LanglandsSpectral.isLocallyAlmostOfFiniteType_of_isEquivalence f ?_ hR)
    fun n => FurtherNotions.LocallyFiniteType.isFilteredColimitOfFinite
  exact leftFibrations.isEquivalence_of_isStronglyInitial R.property
    (Prestack.Spec (R.proj.app _ y)).property u hu hy
    (huy.symm ▸ HomInitial.isStronglyInitial_identity _)

/-- The maps from the shifts of an algebra almost of finite type to the algebra are finitely
generated. -/
theorem finite_hom_of_isAlmostFiniteType
    (hQ : IsAlmostFiniteType ((toAnimated k).app _ (algebraVertex Q))) (n : ℤ) :
    Module.Finite (zeroHomology Q.1) ((freeModule Q)⟦n⟧ ⟶ freeModule Q) := by
  have hn : (DGModule.self Q.1.obj).HasFiniteHomology n :=
    ((isAlmostFiniteType_toAnimated_iff _).1 hQ).2 n
  have := (DGModule.hasFiniteHomology_iff_finite n).1 (SemifreeModule.hasFiniteHomology_unit hn)
  obtain ⟨i⟩ := nonempty_shift_freeModule_iso Q n
  obtain ⟨e, -⟩ := exists_homologyEquiv (𝟙 Q.1) n (SemifreeModule.unit Q.1.obj)
  exact Module.Finite.equiv (e.symm.trans (Linear.homCongr (zeroHomology Q.1) i.symm (Iso.refl _)))

/-- **Functions on affine schemes locally almost of finite type** have finitely generated
homology. -/
theorem finite_hom_of_isStronglyInitial (hR : IsLocallyAlmostOfFiniteType R)
    {y : (dgPoints R : SSet.{u + 1}) _⦋0⦌} (hy : IsStronglyInitial y)
    (hQ : (dgPoints.algebra R).app _ y = algebraVertex Q) (n : ℤ) :
    Module.Finite (zeroHomology Q.1) ((freeModule Q)⟦n⟧ ⟶ freeModule Q) := by
  refine finite_hom_of_isAlmostFiniteType ?_ n
  have h := isAlmostFiniteType_of_isStronglyInitial hR
    ((Prestack.isEquivalence_dgPoints_fst (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k)
      R).isStronglyInitial_app hy)
  have e : R.proj.app _ ((dgPoints.point R).app _ y) = (toAnimated k).app _ (algebraVertex Q) :=
    hQ ▸ y.2
  exact e ▸ h

end SatakeTheory.MainEquivalence

end
