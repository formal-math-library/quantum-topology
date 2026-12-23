/-
Quasi-coherent modules on diagrams of graded rings.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.CoherenceCriterion
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.PullbackCoherent
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TotalisationNatural
import Canon.Lemmas.StatementNotions.EquivariantSheaf.IsoLocus
import Canon.Lemmas.StatementNotions.EquivariantSheaf.LocalizedModule
import Mathlib.Algebra.Category.ModuleCat.Descent

/-!
# Quasi-coherent modules

A module on a diagram of graded rings of affine charts is quasi-coherent if on every smaller chart
its sections are those on the larger one, extended to the functions on the smaller one.  When the
restrictions of functions are flat, as for localisations, these modules are an abelian subcategory
closed under kernels, cokernels and finite products.  Coherent modules are the quasi-coherent ones
with finitely generated sections.

## Main definitions and results

* `StatementNotions.EquivariantSheaf.extendedRestriction`: the extended restriction, natural in the
  module.
* `StatementNotions.EquivariantSheaf.isQuasicoherent`: the quasi-coherent modules.
* `StatementNotions.EquivariantSheaf.isCoherent_iff`
-/

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram
open scoped TensorProduct

noncomputable section

namespace StatementNotions.EquivariantSheaf

variable {P : Type} [Preorder P] (X : GradedRingDiagram P)

/-- The inclusions of smaller charts into larger ones. -/
abbrev Inclusion (P : Type) [Preorder P] : Type := {p : P × P // p.1 ≤ p.2}

/-- **The extended restriction**: the sections on a chart, extended to the functions on a smaller
one, map to the sections there. -/
def extendedRestriction (p : Inclusion P) :
    totFunctor (X := X) p.1.1 ⋙ ModuleCat.extendScalars.{0, 0, 0} (X.res p.2).toRingHom ⟶
      totFunctor p.1.2 :=
  Functor.whiskerRight (totResNat p.2) _ ≫
    Functor.whiskerLeft (totFunctor p.1.2)
      (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0} (X.res p.2).toRingHom).counit

variable {X} in
theorem extendedRestriction_tmul (p : Inclusion P) (M : X.Modules) (a : X.ring p.1.2)
    (z : Tot M p.1.1) :
    (extendedRestriction X p).app M (a ⊗ₜ[X.ring p.1.1] z) = a • totRes M p.2 z :=
  rfl

/-- **The quasi-coherent modules**: all extended restrictions are invertible. -/
def isQuasicoherent : ObjectProperty X.Modules :=
  isoLocus (extendedRestriction X)

instance : (isQuasicoherent X).IsClosedUnderIsomorphisms :=
  inferInstanceAs (isoLocus (extendedRestriction X)).IsClosedUnderIsomorphisms

instance (p : Inclusion P) : PreservesFiniteColimits (totFunctor (X := X) p.1.1 ⋙
    ModuleCat.extendScalars.{0, 0, 0} (X.res p.2).toRingHom) :=
  have := (ModuleCat.extendRestrictScalarsAdj.{0, 0, 0}
    (X.res p.2).toRingHom).leftAdjoint_preservesColimits
  comp_preservesFiniteColimits _ _

instance : (isQuasicoherent X).IsClosedUnderCokernels :=
  inferInstanceAs (isoLocus (extendedRestriction X)).IsClosedUnderCokernels

instance : (isQuasicoherent X).ContainsZero :=
  inferInstanceAs (isoLocus (extendedRestriction X)).ContainsZero

instance : (isQuasicoherent X).IsClosedUnderFiniteProducts :=
  inferInstanceAs (isoLocus (extendedRestriction X)).IsClosedUnderFiniteProducts

section Flat

variable [hX : IsNoetherianFlat X]

instance (p : Inclusion P) : PreservesFiniteLimits (totFunctor (X := X) p.1.1 ⋙
    ModuleCat.extendScalars.{0, 0, 0} (X.res p.2).toRingHom) :=
  have := ModuleCat.preservesFiniteLimits_extendScalars_of_flat (hX.flat p.2)
  comp_preservesFiniteLimits _ _

instance : (isQuasicoherent X).IsClosedUnderKernels :=
  inferInstanceAs (isoLocus (extendedRestriction X)).IsClosedUnderKernels

end Flat

section Localized

variable {X} {M : X.Modules} {U V : P} (h : U ≤ V) (g : X.ring U)
  (hg : letI := (X.res h).toRingHom.toAlgebra; IsLocalization.Away g (X.ring V))

include hg in
/-- On a chart where one function is inverted the extended restriction is invertible if and only if
the sections are localised. -/
theorem isIso_extendedRestriction_iff :
    IsIso ((extendedRestriction X ⟨(U, V), h⟩).app M) ↔
      IsLocalizedModule (Submonoid.powers g) (totResHom M h).hom :=
  ⟨ModuleCat.isLocalizedModule_of_isIso_homEquiv_symm _ g hg (totResHom M h),
    ModuleCat.isIso_homEquiv_symm_of_isLocalizedModule _ g hg (totResHom M h)⟩

include hg in
/-- **The sections of a quasi-coherent module localise.** -/
theorem isLocalizedModule_of_isQuasicoherent (hM : isQuasicoherent X M) :
    IsLocalizedModule (Submonoid.powers g) (totResHom M h).hom :=
  (isIso_extendedRestriction_iff h g hg).1 (hM ⟨(U, V), h⟩)

/-- **A module is quasi-coherent if its sections localise** at one function for every inclusion. -/
theorem isQuasicoherent_of_isLocalizedModule
    (hM : ∀ {U V : P} (h : U ≤ V), ∃ g : X.ring U,
      (letI := (X.res h).toRingHom.toAlgebra; IsLocalization.Away g (X.ring V)) ∧
        IsLocalizedModule (Submonoid.powers g) (totResHom M h).hom) : isQuasicoherent X M :=
  fun p => by
    obtain ⟨g, hg, hg'⟩ := hM p.2
    exact (isIso_extendedRestriction_iff p.2 g hg).2 hg'

/-- **The coherent modules are the quasi-coherent ones with finitely generated sections.** -/
theorem isCoherent_iff [hX : IsLocalizing X] :
    IsCoherent M ↔ isQuasicoherent X M ∧ ∀ U, Module.Finite (X.ring U) (Tot M U) := by
  refine ⟨fun hM => ⟨isQuasicoherent_of_isLocalizedModule fun h => ?_, hM.finite_tot⟩,
    fun ⟨hM, hfin⟩ => isCoherent_of_finite_of_isLocalized hfin fun h => ?_⟩
  · obtain ⟨g, hg⟩ := hX.exists_away h
    exact ⟨g, hg, hM.isLocalizedModule_totRes h g hg⟩
  · obtain ⟨g, hg⟩ := hX.exists_away h
    exact ⟨g, hg, isLocalizedModule_of_isQuasicoherent h g hg hM⟩

end Localized

end StatementNotions.EquivariantSheaf

end
