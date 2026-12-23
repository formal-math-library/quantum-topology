import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenLocalisation
import Canon.Lemmas.StatementNotions.WebsterWilliamson.OpenSubsite
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AwayChart
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.TorsionAcyclic

/-!
# Torsion sheaves on an open substack

The torsion sheaves of a flasque complex have no higher cohomology on the open part of a chart where
a semi-invariant function is invertible. So they have no higher direct images from the open
substack.

## Main results

* `WebsterWilliamson.QuotientStack.ext_restriction_freeYoneda_torsionSheaf_eq_zero`
-/

universe w

open CategoryTheory Limits StatementNotions.EtaleCohomology

open Abelian (Ext)

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime]

/-- The torsion sheaves have no higher cohomology on the open part of a chart where `c` is
invertible. -/
theorem ext_restriction_freeYoneda_torsionSheaf_eq_zero (c : SemiInvariant S)
    [HasExt.{w} (Sheaf (openTopology F c.openPart) (ModuleCat.{0} ℤ_[ℓ]))]
    {Z : Set (SemiInvariant S)}
    {u : ℤ_[ℓ]ˣ} {J : FlasqueComplex.{0, 0} k} {n i : ℕ} (q : Chart S F)
    (x : Ext ((restriction F ℤ_[ℓ] c.openPart).obj (Sheaf.freeYoneda (etaleTopology S F) q
      (ModuleCat.of ℤ_[ℓ] ℤ_[ℓ]))) ((restriction F ℤ_[ℓ] c.openPart).obj (torsionSheaf S F Z J n u))
        (i + 1)) : x = 0 := by
  let adj := extensionByZeroAdjunction F ℤ_[ℓ] c.openPart
  let adj' := restrictionAdjunction F ℤ_[ℓ] c.openPart
  have := adj.rightAdjoint_preservesLimits
  have := adj'.leftAdjoint_preservesColimits
  have : IsIso adj'.counit := isIso_counit
  have (Y : WeilSheaf S F ℤ_[ℓ]) : Mono (adj.counit.app Y) :=
    mono_counit_app (openSubstack_of_hom F c.openPart) Y
  have := preservesFiniteLimits_extension adj adj'
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms adj
  refine ext_eq_zero (enoughCovers_etaleCovers ℤ_[ℓ]) (restriction F ℤ_[ℓ] c.openPart)
    (fun {G H} g hg f ↦ ?_) (hasRetractions_torsionSheaf S F Z u J n) x
  let a := awaySectionsAdjunction F c ℤ_[ℓ]
  let s : ((awaySections F c ℤ_[ℓ]).obj ((restriction F ℤ_[ℓ] c.openPart).obj H)).obj.obj (.op q) :=
    sectionEquiv (a.homEquiv _ _ f)
  obtain ⟨t, ht⟩ : ∃ t, ((awaySections F c ℤ_[ℓ]).map
      ((restriction F ℤ_[ℓ] c.openPart).map g)).hom.app (.op q) t = s := hg (.op (q.away c)) s
  refine ⟨(a.homEquiv _ _).symm (sectionEquiv.symm t), (a.homEquiv _ _).injective
    (sectionEquiv.injective ?_)⟩
  rw [a.homEquiv_naturality_right, Equiv.apply_symm_apply, sectionEquiv_comp,
    AddEquiv.apply_symm_apply, ht]

end WebsterWilliamson.QuotientStack
