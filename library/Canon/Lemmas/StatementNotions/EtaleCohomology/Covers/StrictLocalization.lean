import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Germs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Etale.Field

/-!
# Strict localisations

Every prime ideal `p` of a ring `R` has a strict localisation: a local ring with étale sections that
is a filtered colimit of étale `R`-algebras and whose closed point lies over `p`.
-/

universe u

open CategoryTheory Limits

namespace StatementNotions

/-- A separably closed field has étale sections. -/
instance IsSepClosed.hasEtaleSections (K : Type u) [Field K] [IsSepClosed K] :
    HasEtaleSections K where
  nonempty_algHom E _ _ _ _ := by
    have : Nontrivial E := (TensorProduct.lid K E).symm.toEquiv.nontrivial
    let p : PrimeSpectrum E := Classical.arbitrary _
    exact ⟨(Pi.evalAlgHom K (fun _ : PrimeSpectrum E ↦ K) p).comp
      (Algebra.FormallyEtale.equivPiOfIsSepClosed K E).toAlgHom⟩

namespace EtaleCohomology

/-- `C` is a strict localisation of `R`: a local ring with étale sections that is a filtered colimit
of étale `R`-algebras. -/
structure IsStrictLocalization (R C : Type u) [CommRing R] [CommRing C] [Algebra R C] : Prop where
  isLocalRing : IsLocalRing C
  hasEtaleSections : HasEtaleSections C
  ind_etaleAlgebras : ObjectProperty.ind.{u} (etaleAlgebras R) (.of R C)

variable {R : Type u} [CommRing R]

namespace germs

variable (X : CommAlgCat.{u} R)

lemma isUnit_algebraMap_iff (r : R) :
    IsUnit (algebraMap R (germs X) r) ↔ IsUnit (algebraMap R X r) := by
  rw [← isUnit_map_iff (eval X), (eval X).commutes]

lemma isStrictLocalization [IsLocalRing X] [HasEtaleSections X] :
    IsStrictLocalization R (germs X) where
  isLocalRing :=
    have : IsLocalHom (eval X).toRingHom := ⟨IsLocalHom.map_nonunit (f := eval X)⟩
    RingHom.domain_isLocalRing (eval X).toRingHom
  hasEtaleSections := inferInstance
  ind_etaleAlgebras := ObjectProperty.of_essentiallySmall_index
    ⟨_, _, colimit.isColimit (Neighbourhood.diagram X)⟩ fun N ↦ N.left.2

end germs

/-- Every prime ideal has a strict localisation. -/
theorem exists_isStrictLocalization (p : Ideal R) [p.IsPrime] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra R C), IsStrictLocalization R C ∧
      ∀ r, IsUnit (algebraMap R C r) ↔ r ∉ p := by
  let X := CommAlgCat.of R (AlgebraicClosure p.ResidueField)
  have : IsLocalRing X := inferInstanceAs (IsLocalRing (AlgebraicClosure p.ResidueField))
  have : HasEtaleSections X := inferInstanceAs (HasEtaleSections (AlgebraicClosure p.ResidueField))
  refine ⟨germs X, inferInstance, inferInstance, germs.isStrictLocalization X, fun r ↦ ?_⟩
  rw [germs.isUnit_algebraMap_iff]
  change IsUnit (algebraMap R (AlgebraicClosure p.ResidueField) r) ↔ _
  rw [IsScalarTower.algebraMap_apply R p.ResidueField, isUnit_iff_ne_zero, map_ne_zero,
    ne_eq, Ideal.algebraMap_residueField_eq_zero]

end EtaleCohomology

end StatementNotions
