import Canon.Lemmas.EtaleDuality.AffineComparison
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.EtaleRestriction

/-!
# The sections of a conjugate sheaf

Let `X` be a separated scheme of finite type over a field `k`, regarded as its quotient by the
trivial group. On the étale site of the base change of `X` to an extension field `F`, the conjugate
of a sheaf under an automorphism of `F` is a direct image. This file computes this isomorphism on
the sections over affine étale schemes.

## Main results

* `WebsterWilliamson.SmallSite.sheafEquivPushIso_affineSection`
* `WebsterWilliamson.SmallSite.map_conjIso_affineSection`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry EtaleDuality

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

variable {R : Type} [CommRing R]

/-- A map of sheaves, on sections over affine étale schemes. -/
theorem functor_map_affineSection {X : Scheme.{0}}
    {G G' : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R)} (f : G ⟶ G')
    (c : X.AffineEtale) (t : G.obj.obj (op c)) :
    ((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).functor.map f).hom.app _
      ((affineSection G c).hom t) = (affineSection G' c).hom (f.hom.app (op c) t) :=
  congr(($((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).unitIso.hom.naturality f)).hom.app
    (op c) t).symm

/-- The direct image along an isomorphism, on sections over affine étale schemes. -/
theorem sheafEquivPushIso_affineSection {X Y : Scheme.{0}} (e : X ≅ Y)
    (G : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R)) (c : Y.AffineEtale)
    (t : G.obj.obj (op ((affineEtaleCongr e.symm).functor.obj c))) :
    ((sheafEquivPushIso e R).hom.app G).hom.app (op ((Scheme.AffineEtale.Spec Y).obj c))
        ((affineSection (((affineEtaleCongr e.symm).functor.sheafPushforwardContinuous _ _ _).obj G)
          c).hom t) =
      ((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).functor.obj G).obj.map
        ((specBaseChangeIso e).hom.app c).op ((affineSection G _).hom t) := by
  let E := Scheme.AffineEtale.sheafEquiv Y (ModuleCat.{0} R)
  let a := ((affineEtaleCongr e.symm).functor.sheafPushforwardContinuous (ModuleCat.{0} R)
    (Scheme.AffineEtale.topology Y) (Scheme.AffineEtale.topology X)).map
      ((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).unitIso.hom.app G) ≫
        (affinePushIso e R).inv.app _
  have h₀ : (sheafEquivPushIso e R).hom.app G = E.functor.map a ≫ E.counitIso.hom.app _ := by
    simp [sheafEquivPushIso, a, E]
  have h₁ := (E.toAdjunction.homEquiv_unit ..).symm.trans (Equiv.apply_symm_apply
    (E.toAdjunction.homEquiv _ _) a)
  rw [h₀.trans (E.toAdjunction.homEquiv_counit ..).symm]
  exact congr(($h₁).hom.app (op c) t)

/-- The restriction of the direct image along an isomorphism to an affine étale scheme. -/
theorem map_sheafEquivPushIso_affineSection {X Y : Scheme.{0}} (e : X ≅ Y)
    (G : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R)) {c : Y.AffineEtale}
    {d : X.AffineEtale} (f : d ⟶ (affineEtaleCongr e.symm).functor.obj c)
    (y : (Scheme.AffineEtale.Spec X).obj d ⟶
      e.hom.etaleBaseChange.obj ((Scheme.AffineEtale.Spec Y).obj c))
    (h : (Scheme.AffineEtale.Spec X).map f = y ≫ (specBaseChangeIso e).hom.app c)
    (t : G.obj.obj (op ((affineEtaleCongr e.symm).functor.obj c))) :
    ((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).functor.obj G).obj.map y.op
        (((sheafEquivPushIso e R).hom.app G).hom.app (op ((Scheme.AffineEtale.Spec Y).obj c))
          ((affineSection (((affineEtaleCongr e.symm).functor.sheafPushforwardContinuous _ _ _).obj
            G) c).hom t)) =
      (affineSection G d).hom (G.obj.map f.op t) := by
  let M := ((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).functor.obj G).obj
  refine (congrArg (M.map y.op) (sheafEquivPushIso_affineSection e G c t)).trans ?_
  refine congr($(M.map_comp ((specBaseChangeIso e).hom.app c).op y.op)
    ((affineSection G _).hom t)).symm.trans ?_
  exact congr(M.map ($h).op ((affineSection G _).hom t)).symm.trans (map_affineSection f t)

open QuotientStack LisseEtale

variable {k : Type} [Field k] {X : Over (Spec (.of k))} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]

/-- The conjugate of a sheaf as a direct image, on sections over affine étale schemes. -/
theorem map_conjIso_affineSection (σ : F ≃ₐ[k] F)
    (V : Sheaf (lisseEtaleTopology (schemeStack X) F) (ModuleCat.{0} R))
    {c d : (baseChange X F).AffineEtale} (y : (Scheme.AffineEtale.Spec _).obj d ⟶
      (baseChangeAut X F σ.symm).etaleBaseChange.obj ((Scheme.AffineEtale.Spec _).obj c))
    (g : (etaleToLisse X F).obj d ⟶ (conj σ).obj ((etaleToLisse X F).obj c))
    (h : specHom g = y.left ≫ pullback.fst _ _)
    (t : V.obj.obj (op ((conj σ).obj ((etaleToLisse X F).obj c)))) :
    ((etaleModules X F R).obj V).obj.map y.op (((conjIso X F σ R).hom.app V).hom.app _
      ((affineSection ((toEtaleSite X F R).obj (((conj σ).sheafPushforwardContinuous _ _ _).obj V))
        c).hom t)) =
      (affineSection ((toEtaleSite X F R).obj V) d).hom (V.obj.map g.op t) := by
  let e := (baseChangeIso (X := X) σ).symm
  let G := (toEtaleSite X F R).obj V
  let M := ((Scheme.AffineEtale.sheafEquiv _ (ModuleCat.{0} R)).functor.obj G).obj
  obtain ⟨f, hf⟩ := (Scheme.AffineEtale.Spec _).map_surjective
    (y ≫ (specBaseChangeIso e).hom.app c)
  have h' : (etaleToLisse X F).map f ≫ (lisseConjIso σ c).inv = g :=
    specHom_injective (congr(($hf).left).trans h.symm)
  refine (congrArg (fun s ↦ M.map y.op (((sheafEquivPushIso e R).hom.app G).hom.app _ s))
    (functor_map_affineSection ((affineConjIso X F σ R).hom.app V) c t)).trans ?_
  refine (map_sheafEquivPushIso_affineSection e G f y hf _).trans
    (congrArg (affineSection G d).hom ?_)
  exact congr($(V.obj.map_comp (lisseConjIso σ c).inv.op ((etaleToLisse X F).map f).op)
    t).symm.trans congr(V.obj.map ($h').op t)

end WebsterWilliamson.SmallSite
