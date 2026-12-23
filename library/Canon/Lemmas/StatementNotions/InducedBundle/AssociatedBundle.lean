import Canon.Lemmas.ClassicalLanglands.AssociatedBundle.ComparisonFrame
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.InducedStack
import Canon.Lemmas.LanglandsSpectral.LS.GroupRestriction

/-!
# Vector bundles associated with induced torsors

Let `P` be a torsor of `Spec H'` and `V` a representation of `Spec H`. The vector bundle of `V`
associated with the torsor induced from `P` along `Spec H' ⟶ Spec H` is that of `P` and the
restriction of `V`.

## Main results

* `StatementNotions.nonempty_associatedBundle_inducedAlong`
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open LanglandsTheory.BunPicard LanglandsSpectral

namespace StatementNotions

variable {k : Type u} [Field k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H →ₐc[k] H') {Y : Over (Spec (CommRingCat.of k))}
  [IsMonHom (algHomEquivSpec (π : H →ₐ[k] H'))]
  [IsAffineHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

/-- The vector bundle associated with an induced torsor is that of the restricted
representation. -/
theorem nonempty_associatedBundle_inducedAlong
    (P : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k))) Y)
    (V : FDComod.{u, u} k H) :
    Nonempty ((inducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) P).associatedBundle V ≅
      P.associatedBundle (V.restrict π.toCoalgHom)) := by
  let w : TorsorMapAlong π P (inducedAlong (algHomEquivSpec (π : H →ₐ[k] H')) P) :=
    ⟨toInducedAlong _ P, toInducedAlong_proj _ P, act_toInducedAlong _ P⟩
  exact ⟨@asIso _ _ _ _ (w.bundleRestrict V) (isIso_inducedHom (V := V)
    (V' := restrictRep π V) Y.hom _ P.proj.left _ (SchemeTorsor.schemeAct_proj _) P.schemeAct
    P.schemeAct_proj w.hom.left w.left_proj (AlgHom.id k H') (π : H →ₐ[k] H') w.changeFactor_comp
    (LinearEquiv.refl k V) _ Function.injective_id (SchemeTorsor.isTorsorAction _)
    P.isTorsorAction)⟩

end StatementNotions
