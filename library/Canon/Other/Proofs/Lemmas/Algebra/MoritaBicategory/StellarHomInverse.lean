import Canon.Other.Proofs.Algebra.MoritaBicategory.StellarHom

/-!
# The inverse bimodules of identities and composites of morphisms of stellar algebras

The isomorphisms of an identity and of a composite with the context of the target, evaluated on
generators of the inverse bimodules.
-/

open CategoryTheory Bicategory

universe u

namespace Canon.Alg2

variable {k : Type u} [CommRing k] {A B C : Alg2 k}

/-- `transferId` on a pure tensor of the inverse. -/
lemma app_transferId_invIso (s : A ≌ opp A) (y : A) (n : space s.inv) (x : A) :
    app (transferId s).invIso.hom
        (transferMkInv (Equivalence.id A) s (idElt A y) n (idElt A x)) =
      ract s.inv (lact s.inv y n) (opLin A x) :=
  idTransferInvHom_mk s y n x

/-- `transferTrans` on a pure tensor of the inverse. -/
lemma app_transferTrans_invIso (f : A ≌ B) (g : B ≌ C) (s : A ≌ opp A) (yf : space f.hom)
    (yg : space g.hom) (n : space s.inv) (xf : space f.hom) (xg : space g.hom) :
    app (transferTrans f g s).invIso.hom
        (transferMkInv (AdjointEquivalence.trans f g) s (transMk f g yg yf) n
          (transMk f g xg xf)) =
      transferMkInv g (transferContext f s) yg (transferMkInv f s yf n xf) xg :=
  (congrArg (fun a => app (transferTransJoin f g s).invIso.hom
      (app (transAssoc (transferTransLeft f g s) (AdjointEquivalence.symm (opContext f))
        (AdjointEquivalence.symm (opContext g))).symm.invIso.hom a))
    (app_transferTransSplit_invIso f g s yf yg n xf xg)).trans
    ((congrArg (app (transferTransJoin f g s).invIso.hom)
      (app_transAssoc_symm_invIso _ _ _ _ _ _)).trans
        (app_transferTransJoin_invIso f g s yf yg n xf xg))

end Canon.Alg2

namespace Canon.StellarHom

open Alg2

variable {k : Type u} [CommRing k] {A B C : Alg2 k} {S : StellarStructure A}
  {T : StellarStructure B} {U : StellarStructure C}

/-- The isomorphism of a composite on a generator of the inverse: the inner isomorphism, then the
outer one. -/
lemma app_compIso_invIso (f : StellarHom S T) (g : StellarHom T U) (pf : space f.context.hom)
    (pg : space g.context.hom) (n : space S.context.inv) (qf : space f.context.hom)
    (qg : space g.context.hom) :
    app (f.comp g).iso.invIso.hom
        (transferMkInv (AdjointEquivalence.trans f.context g.context) S.context
          (transMk f.context g.context pg pf) n (transMk f.context g.context qg qf)) =
      app g.iso.invIso.hom (transferMkInv g.context T.context pg
        (app f.iso.invIso.hom (transferMkInv f.context S.context pf n qf)) qg) :=
  (app_trans_invIso ((transferTrans f.context g.context S.context).trans
    (transferIso g.context f.iso)) g.iso _).trans (congrArg (app g.iso.invIso.hom)
      ((app_trans_invIso (transferTrans f.context g.context S.context)
        (transferIso g.context f.iso) _).trans
          ((congrArg (app (transferIso g.context f.iso).invIso.hom)
            (app_transferTrans_invIso f.context g.context S.context pf pg n qf qg)).trans
              (app_transferIso_invIso g.context f.iso pg _ qg))))

end Canon.StellarHom
