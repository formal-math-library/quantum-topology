import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.BaseChangeAut
import Canon.Lemmas.WebsterWilliamson.WeilSheafSource.Modules
import Canon.StatementNotions.WebsterWilliamson.WeilSystem

/-!
# The conjugate of a sheaf and the étale site

Let `X` be a separated scheme of finite type over a field `k`, regarded as its quotient by the
trivial group. An automorphism `σ` of an extension field `F` gives conjugates of the sheaves on the
lisse-étale site of `X` over `F`. On the étale site of the base change of `X`, the conjugate of a
sheaf is its direct image under the inverse automorphism of the base change.

## Main definitions

* `WebsterWilliamson.SmallSite.etaleToLisseConj`
* `WebsterWilliamson.SmallSite.conjIso`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry ComplementaryLemmas EtaleDuality
open EtaleDuality.AffineEtale (ring ringMap)

set_option backward.isDefEq.respectTransparency.types false

noncomputable section

namespace WebsterWilliamson.SmallSite

section Isomorphism

variable {X Y : Scheme.{0}} (e : X ≅ Y) (R : Type) [CommRing R]

instance : (affineEtaleCongr e).functor.IsContinuous (Scheme.AffineEtale.topology X)
    (Scheme.AffineEtale.topology Y) :=
  inferInstanceAs ((affineEtaleCongr e.symm).inverse.IsContinuous _ _)

/-- The base change of an affine étale scheme along an isomorphism is the same scheme. -/
def specBaseChangeIso : Scheme.AffineEtale.Spec Y ⋙ e.hom.etaleBaseChange ≅
    (affineEtaleCongr e.symm).functor ⋙ Scheme.AffineEtale.Spec X :=
  NatIso.ofComponents (fun c ↦ MorphismProperty.Over.isoMk
    (@asIso _ _ _ _ (pullback.fst c.hom e.hom) (pullback_fst_iso_of_right_iso _ _))
      ((Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq e).2 pullback.condition)))
    fun _ ↦ MorphismProperty.Over.Hom.ext (pullback.lift_fst _ _ _)

/-- The sections of the direct image along an isomorphism over an affine étale scheme. -/
def affinePushIso :
    EtaleSheaf.push R e.hom ⋙ (Scheme.AffineEtale.sheafEquiv Y (ModuleCat.{0} R)).inverse ≅
      (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).inverse ⋙
        (affineEtaleCongr e.symm).functor.sheafPushforwardContinuous _ _ _ :=
  have := Functor.isContinuous_comp (affineEtaleCongr e.symm).functor (Scheme.AffineEtale.Spec X)
    (Scheme.AffineEtale.topology Y) (Scheme.AffineEtale.topology X) X.smallEtaleTopology
  Functor.sheafPushforwardContinuousComp' (specBaseChangeIso e) (ModuleCat.{0} R) _ _ _ ≪≫
    (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _).symm

/-- The direct image along an isomorphism, for sheaves on affine étale schemes. -/
def sheafEquivPushIso : (affineEtaleCongr e.symm).functor.sheafPushforwardContinuous _ _ _ ⋙
    (Scheme.AffineEtale.sheafEquiv Y (ModuleCat.{0} R)).functor ≅
      (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).functor ⋙ EtaleSheaf.push R e.hom :=
  Iso.compInverseIso (H := (Scheme.AffineEtale.sheafEquiv Y (ModuleCat.{0} R)).symm)
    (Iso.isoInverseComp (G := (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).symm)
      (affinePushIso e R).symm ≪≫ (Functor.associator _ _ _).symm)

end Isomorphism

open QuotientStack LisseEtale

variable {k : Type} [Field k] {X : Over (Spec (.of k))} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

theorem toBase_conj (σ : F ≃ₐ[k] F) (p : LisseEtale (schemeStack X) F) :
    toBase ((conj σ).obj p) = toBase p ≫ baseChangeAut X F σ := by
  refine pullback.hom_ext ?_ ?_
  · refine (toBase_fst _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    exact (toBase_fst p).symm.trans (congrArg (toBase p ≫ ·) (baseChangeAut_fst σ).symm)
  · refine (toBase_snd _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (congrArg (toBase p ≫ ·) (baseChangeAut_snd σ).symm)
    exact (Spec.map_comp _ _).trans
      ((congrArg (· ≫ _) (toBase_snd p).symm).trans (Category.assoc _ _ _))

/-- Two objects of the lisse-étale site of `X` with the same functions and the same map to the base
change of `X` are isomorphic. -/
def isoOfToBase {p q : LisseEtale (schemeStack X) F} (e : q.ring ≃+* p.ring)
    {b : q.spectrum ⟶ baseChange X F} (hq : toBase q = b)
    (hp : toBase p = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ b) : p ≅ q :=
  have h₁ : Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.symm.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext e.apply_symm_apply)
  have h₂ : Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom e.toRingHom) = 𝟙 _ := by
    rw [← Spec.map_comp, ← Spec.map_id]
    exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) (RingHom.ext e.symm_apply_apply)
  { hom := homOfSpec (φ := e.toRingHom) ((congrArg (_ ≫ ·) hq).trans hp.symm)
    inv := homOfSpec (φ := e.symm.toRingHom)
      ((congrArg (_ ≫ ·) hp).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ b) h₂).trans ((Category.id_comp _).trans hq.symm))))
    hom_inv_id := specHom_injective ((specHom_comp _ _).trans (h₁.trans (Spec.map_id _).symm))
    inv_hom_id := specHom_injective ((specHom_comp _ _).trans (h₂.trans (Spec.map_id _).symm)) }

variable [LocallyOfFiniteType X.hom] (σ : F ≃ₐ[k] F)

section

variable (c : (baseChange X F).AffineEtale)

theorem toBase_conj_obj :
    toBase ((conj σ).obj ((etaleToLisse X F).obj c)) = c.hom ≫ baseChangeAut X F σ :=
  (toBase_conj σ _).trans (congrArg (· ≫ baseChangeAut X F σ) (toBase_obj c))

theorem toBase_affineEtaleCongr_obj :
    toBase ((etaleToLisse X F).obj ((affineEtaleCongr (baseChangeIso σ)).functor.obj c)) =
      c.hom ≫ baseChangeAut X F σ :=
  toBase_obj ((affineEtaleCongr (baseChangeIso σ)).functor.obj c)

/-- The conjugate of an étale scheme over the base change of `X` is the same scheme, with its map to
the base change followed by the automorphism. -/
def lisseConjIso : (conj σ).obj ((etaleToLisse X F).obj c) ≅
    (etaleToLisse X F).obj ((affineEtaleCongr (baseChangeIso σ)).functor.obj c) :=
  isoOfToBase (p := (conj σ).obj ((etaleToLisse X F).obj c))
    (q := (etaleToLisse X F).obj ((affineEtaleCongr (baseChangeIso σ)).functor.obj c))
    (RingEquiv.refl (ring c)) (toBase_affineEtaleCongr_obj σ c)
    ((toBase_conj_obj σ c).trans ((congrArg (· ≫ c.hom ≫ baseChangeAut X F σ)
      (Spec.map_id (ring c))).trans (Category.id_comp _)).symm)

end

/-- Conjugation is the composition with the automorphism of the base change. -/
def etaleToLisseConj : etaleToLisse X F ⋙ conj σ ≅
    (affineEtaleCongr (baseChangeIso σ)).functor ⋙ etaleToLisse X F :=
  NatIso.ofComponents (lisseConjIso σ) fun _ ↦ LisseEtale.Hom.ext (AlgHom.ext fun _ ↦ rfl) rfl

variable (X F) [IsSeparated X.hom] (R : Type) [CommRing R]

/-- Conjugation of lisse-étale sheaves, on the affine étale site of the base change. -/
def affineConjIso : (conj σ).sheafPushforwardContinuous (ModuleCat.{0} R)
      (lisseEtaleTopology (schemeStack X) F) (lisseEtaleTopology (schemeStack X) F) ⋙
        toEtaleSite X F R ≅
    toEtaleSite X F R ⋙
      (affineEtaleCongr (baseChangeIso σ)).functor.sheafPushforwardContinuous _ _ _ :=
  have := Functor.isContinuous_comp (affineEtaleCongr (baseChangeIso (X := X) σ)).functor
    (etaleToLisse X F) (Scheme.AffineEtale.topology (baseChange X F))
    (Scheme.AffineEtale.topology (baseChange X F)) (lisseEtaleTopology (schemeStack X) F)
  Functor.sheafPushforwardContinuousComp' (etaleToLisseConj σ) (ModuleCat.{0} R) _ _ _ ≪≫
    (Functor.sheafPushforwardContinuousComp _ _ _ _ _ _).symm

/-- The inverse image of lisse-étale sheaves under an automorphism of `F` is the direct image under
the inverse automorphism of the base change. -/
def conjIso : (conj σ).sheafPushforwardContinuous (ModuleCat.{0} R)
      (lisseEtaleTopology (schemeStack X) F) (lisseEtaleTopology (schemeStack X) F) ⋙
        etaleModules X F R ≅
    etaleModules X F R ⋙ EtaleSheaf.push R (baseChangeAut X F σ.symm) :=
  Functor.isoWhiskerRight (affineConjIso X F σ R) (Scheme.AffineEtale.sheafEquiv _ _).functor ≪≫
    Functor.isoWhiskerLeft (toEtaleSite X F R) (sheafEquivPushIso (baseChangeIso σ).symm R)

end WebsterWilliamson.SmallSite
