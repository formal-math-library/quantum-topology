import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.CoefficientField
import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImageCoherence

/-!
# Composites of extensions of scalars

The extension of scalars of lattices from `E` to `E''` is the composite of those from `E` to `E'`
and from `E'` to `E''`.

## Main definition

* `WebsterWilliamson.extendConstructibleComp`: the comparison for constructible complexes.
-/

open CategoryTheory Limits ModuleCat FurtherNotions.WebsterWilliamson WebsterWilliamson QuotientStack
open StatementNotions.WebsterWilliamson (derivedPlusCompIso)

noncomputable section

namespace WebsterWilliamson

section

variable {𝓐 𝓑 𝓒 : Type*} [Category* 𝓐] [Category* 𝓑] [Category* 𝓒] [Abelian 𝓐] [Abelian 𝓑]
  [Abelian 𝓒] [HasDerivedCategory 𝓐] [HasDerivedCategory 𝓑] [HasDerivedCategory 𝓒]
  {T : 𝓐 ⥤ 𝓑} {U : 𝓑 ⥤ 𝓒} {V : 𝓐 ⥤ 𝓒} [T.Additive] [U.Additive] [V.Additive]
  [PreservesFiniteLimits T] [PreservesFiniteLimits U] [PreservesFiniteLimits V]
  [PreservesFiniteColimits T] [PreservesFiniteColimits U] [PreservesFiniteColimits V]
  {P : ObjectProperty 𝓐} {Q : ObjectProperty 𝓑} {R : ObjectProperty 𝓒} [Q.Nonempty] [R.Nonempty]

/-- Exact functors on generated complexes compose as the functors do. -/
def generatedFunctorComp (hT : ∀ M, P M → Q (T.obj M)) (hU : ∀ M, Q M → R (U.obj M))
    (hV : ∀ M, P M → R (V.obj M)) (c : T ⋙ U ≅ V) :
    generatedFunctor hT ⋙ generatedFunctor hU ≅ generatedFunctor hV :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _ ((derivedPlusCompIso c).app X.obj)) fun f ↦
    ObjectProperty.hom_ext _ ((derivedPlusCompIso c).hom.naturality f.hom)

end

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]

section

variable [Algebra.IsAlgebraic k F] (ℓ : ℕ) {A O O' : Type} [CommRing A] [CommRing O] [CommRing O']
  {G : ModuleCat.{0} A ⥤ ModuleCat.{0} O} {H : ModuleCat.{0} O ⥤ ModuleCat.{0} O'}
  {K : ModuleCat.{0} A ⥤ ModuleCat.{0} O'} [(lisseEtaleTopology S F).HasSheafCompose G]
  [(lisseEtaleTopology S F).HasSheafCompose H] [(lisseEtaleTopology S F).HasSheafCompose K]
  [G.Additive] [H.Additive] [K.Additive]

/-- Functors of modules on projective systems compose as the functors do. -/
def composeModulesComp (e : G ⋙ H ≅ K) :
    composeModules S F ℓ G ⋙ composeModules S F ℓ H ≅ composeModules S F ℓ K where
  hom :=
    { app V := adicModulesHom (fun m p ↦ e.hom.app ((V.obj.obj.a.obj m).obj.obj p))
        (fun _ _ _ _ ↦ e.hom.naturality _) (fun _ _ ↦ e.hom.naturality _)
        fun _ _ ↦ (e.hom.naturality _).symm
      naturality _ _ _ := adicModules_hom_ext fun _ _ ↦ e.hom.naturality _ }
  inv :=
    { app V := adicModulesHom (fun m p ↦ e.inv.app ((V.obj.obj.a.obj m).obj.obj p))
        (fun _ _ _ _ ↦ e.inv.naturality _) (fun _ _ ↦ e.inv.naturality _)
        fun _ _ ↦ (e.inv.naturality _).symm
      naturality _ _ _ := adicModules_hom_ext fun _ _ ↦ e.inv.naturality _ }
  hom_inv_id := NatTrans.ext (funext fun _ ↦ adicModules_hom_ext fun _ _ ↦ e.hom_inv_id_app _)
  inv_hom_id := NatTrans.ext (funext fun _ ↦ adicModules_hom_ext fun _ _ ↦ e.inv_hom_id_app _)

end

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E E' E'' : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [Fact (E ≤ E')] [Fact (E' ≤ E'')]
  [Fact (E ≤ E'')]

/-- The extensions of scalars compose. -/
def extendModulesComp :
    extendModules S F E E' ⋙ extendModules S F E' E'' ≅ extendModules S F E E'' :=
  composeModulesComp S F ℓ (((restrictCoextendScalarsAdj.{0, 0, 0} _).comp
    (restrictCoextendScalarsAdj.{0, 0, 0} _)).rightAdjointUniq
      ((restrictCoextendScalarsAdj.{0, 0, 0} _).ofNatIsoLeft (restrictScalarsComp'.{0}
        (algebraMap (IntegerRing E) (IntegerRing E')) (algebraMap (IntegerRing E') (IntegerRing E''))
        (algebraMap (IntegerRing E) (IntegerRing E'')) rfl)))

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E']
  [FiniteDimensional ℚ_[ℓ] E'']

/-- The extensions of scalars of constructible complexes compose. -/
def extendConstructibleComp : extendConstructible S F E E' ⋙ extendConstructible S F E' E'' ≅
    extendConstructible S F E E'' :=
  generatedFunctorComp _ _ _ (extendModulesComp S F E E' E'')

end WebsterWilliamson
