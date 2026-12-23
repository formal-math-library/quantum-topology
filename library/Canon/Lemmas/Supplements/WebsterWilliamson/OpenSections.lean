import Canon.Lemmas.Supplements.WebsterWilliamson.DimensionShifting
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.AcyclicObjects
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.OpenClasses

/-!
# Sections on the open parts of the charts

Let `c` be a semi-invariant. The functor that restricts a sheaf to the open part of each chart where
`c` does not vanish has no higher derived functors at the sheaves of torsion elements.

## Main results

* `Supplements.WebsterWilliamson.isAcyclicClass_openSections`: an adapted class.
* `Supplements.WebsterWilliamson.isIso_openSections_torsionSheaf`: the sheaves of torsion
  elements.
-/

open CategoryTheory DerivedCategory Limits WebsterWilliamson FurtherNotions.WebsterWilliamson
open Charts QuotientStack StatementNotions.WebsterWilliamson StatementNotions.EtaleCohomology

universe w

noncomputable section

namespace Supplements.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] (c : SemiInvariant S)

instance : PreservesFiniteLimits (openSections (ℓ := ℓ) S F c) :=
  have := (extensionByZeroAdjunction F ℤ_[ℓ] c.openPart).rightAdjoint_preservesLimits
  have := (awaySectionsAdjunction F c ℤ_[ℓ]).rightAdjoint_preservesLimits
  comp_preservesFiniteLimits _ _

/-- The sheaves without higher cohomology on the charts are adapted to the sections on the open
parts. -/
theorem isAcyclicClass_openSections [HasExt.{w} (WeilSheaf S F ℤ_[ℓ])] :
    (openSections S F c).IsAcyclicClass (extAcyclic (.ofObj fun p : Chart S F ↦
      Sheaf.freeYoneda (etaleTopology S F) p (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) :=
  isAcyclicClass_extAcyclic fun X Y f hf ↦ epi_of_locally fun p y ↦
    ⟨⊤, GrothendieckTopology.top_mem _ _, fun q g _ ↦ by
      let y' : Y.obj.obj (.op (q.away c)) := ((openSections S F c).obj Y).obj.map g.op y
      obtain ⟨b, hb⟩ := hf _ (.mk (q.away c)) (sectionEquiv.symm y')
      let x : X.obj.obj (.op (q.away c)) := sectionEquiv b
      have h := sectionEquiv_comp b f
      rw [hb, AddEquiv.apply_symm_apply] at h
      exact ⟨x, h.symm⟩⟩

/-- The sections on the open parts have no higher derived functors at the sheaves of torsion
elements. -/
theorem isIso_openSections_torsionSheaf (Z : Set (SemiInvariant S)) (J : FlasqueComplex.{0, 0} k)
    (n : ℕ) (u : ℤ_[ℓ]ˣ) :
    IsIso ((openSections S F c).toRightDerivedPlusSingle.app (torsionSheaf S F Z J n u)) := by
  have := HasExt.standard (WeilSheaf S F ℤ_[ℓ])
  refine isIso_toRightDerivedPlusSingle (isAcyclicClass_openSections c) ?_
  rintro _ ⟨p⟩ m x
  exact ext_freeYoneda_torsionSheaf_eq_zero x

end Supplements.WebsterWilliamson
