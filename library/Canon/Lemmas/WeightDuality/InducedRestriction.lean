import Canon.Lemmas.EtaleDuality.LinearSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiniteHom.EnoughPoints
import Canon.Lemmas.WeightDuality.InverseImage
import Canon.Lemmas.WeightDuality.SmallAdjunction

/-!
# Restrictions to objects of the small étale sites

Let a sheaf on a quotient stack be compatible with inverse images. Its restriction to an étale
scheme over a scheme `p` over the stack, extended by zero, comes from the small étale site of `p`.
There it is the tensor product of the restriction of the sheaf with the linear combinations of the
maps to the étale scheme.

## Main definitions

* `WeightDuality.smallToLisseSheaf p R`: the extension by zero of étale sheaves on `p`.
* `WeightDuality.inducedRestrictionIso`: the restrictions to objects of a smaller site.
* `WeightDuality.linearTensorExtensionIso`: the restrictions to étale schemes.
-/

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open WebsterWilliamson QuotientStack EtaleDuality

noncomputable section

namespace WeightDuality

section

variable {C D : Type 1} [Category.{0} C] [Category.{0} D] [EssentiallySmall.{0} C]
  [EssentiallySmall.{0} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D} {v : C ⥤ D}
  [v.IsContinuous J K] [v.IsCocontinuous J K] {R : Type} [CommRing R]
  {L : Sheaf J (ModuleCat.{0} R) ⥤ Sheaf K (ModuleCat.{0} R)}

/-- For a sheaf that comes from a smaller site, the restrictions to objects, extended by zero, are
the images of those on the smaller site. -/
def inducedRestrictionIso (adj : L ⊣ siteRestriction J K v R) {N : Sheaf K (ModuleCat.{0} R)}
    (hN : ∀ c, IsInducedOver v c N) :
    (extendedRestriction J R).flip.obj ((siteRestriction J K v R).obj N) ⋙ L ≅
      v ⋙ (extendedRestriction K R).flip.obj N :=
  NatIso.ofComponents (fun c ↦
      @asIso _ _ _ _ ((counitSquare adj (compareRestriction J v c)).app N) ((hN c).isIso adj))
    fun {c' c} g ↦ by
      have h := congrArg L.map (extendedRestriction_map_comp_compareRestriction (J := J) v g N)
      rw [L.map_comp, L.map_comp] at h
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (_ ≫ ·)
        (adj.counit.naturality (((extendedRestriction K R).map (v.map g)).app N))

end


section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] (p : LisseEtale S F) (R : Type) [CommRing R]

/-- The extension by zero of sheaves on the small étale site of a scheme over the stack. -/
def smallToLisseSheaf :
    EtaleSheaf R p.spectrum ⥤ Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R) :=
  (AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).inverse ⋙
    (smallToLisse p).sheafPullback _ _ _

/-- Extension by zero is left adjoint to the restriction. -/
def smallToLisseAdj : smallToLisseSheaf p R ⊣ lisseToSmall p R :=
  (AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).symm.toAdjunction.comp
    ((smallToLisse p).sheafAdjunctionContinuous _ _ _)

instance : (lisseToSmall p R).Additive :=
  inferInstanceAs (siteRestriction _ _ (smallToLisse p) R ⋙
    (AffineEtale.sheafEquiv p.spectrum _).functor).Additive

instance : (lisseToSmall p R).IsLeftAdjoint :=
  inferInstanceAs (siteRestriction _ _ (smallToLisse p) R ⋙
    (AffineEtale.sheafEquiv p.spectrum _).functor).IsLeftAdjoint

instance : PreservesFiniteColimits (lisseToSmall p R) :=
  have : PreservesColimitsOfSize.{0, 0} (lisseToSmall p R) :=
    (Adjunction.ofIsLeftAdjoint (lisseToSmall p R)).leftAdjoint_preservesColimits
  inferInstance

instance : PreservesFiniteLimits (lisseToSmall p R) :=
  have : PreservesLimitsOfSize.{0, 0} (lisseToSmall p R) :=
    (smallToLisseAdj p R).rightAdjoint_preservesLimits
  inferInstance

instance : PreservesFiniteColimits (smallToLisseSheaf p R) :=
  have := (smallToLisseAdj p R).leftAdjoint_preservesColimits
  inferInstance

instance : (smallToLisseSheaf p R).Additive :=
  (smallToLisseAdj p R).left_adjoint_additive

/-- Extension by zero is exact. -/
instance : PreservesFiniteLimits (smallToLisseSheaf p R) :=
  have : PreservesFiniteLimits ((smallToLisse p).sheafPullback (ModuleCat.{0} R)
      (AffineEtale.topology p.spectrum) (lisseEtaleTopology S F)) :=
    preservesFiniteLimits_sheafPullback (ofSmall p) coverPreserving_ofSmall
      (isConservativeFamilyOfPoints_toPoint S F)
  comp_preservesFiniteLimits _ _

end


section

attribute [local instance] EtaleDuality.hasDerivedCategory Sheaf.monoidalCategory
  Sheaf.symmetricCategory EtaleDuality.derivedMonoidal

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {p : LisseEtale S F} {R : Type} [CommRing R]

/-- For a sheaf compatible with inverse images. -/
def linearTensorExtensionIso {M : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)}
    (hM : IsCartesian S F R M) :
    linearSheaf R p.spectrum ⋙ tensorRight ((lisseToSmall p R).obj M) ⋙ smallToLisseSheaf p R ≅
      smallToLisse p ⋙ (extendedRestriction _ R).flip.obj M :=
  Functor.isoWhiskerRight (linearTensorIso ((lisseToSmall p R).obj M) ≪≫
    (extendedRestriction _ R).flip.mapIso ((AffineEtale.sheafEquiv p.spectrum _).unitIso.app
      ((siteRestriction _ _ (smallToLisse p) R).obj M)).symm)
        ((smallToLisse p).sheafPullback _ _ _) ≪≫
    inducedRestrictionIso ((smallToLisse p).sheafAdjunctionContinuous _ _ _) hM.isInducedOver



instance : (AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).functor.Linear R :=
  have : (AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).symm.functor.Additive := ⟨rfl⟩
  have : (AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).symm.functor.Linear R :=
    ⟨fun _ _ ↦ rfl⟩
  inferInstanceAs ((AffineEtale.sheafEquiv p.spectrum (ModuleCat.{0} R)).symm.inverse.Linear R)

instance : (lisseToSmall p R).Linear R :=
  inferInstanceAs ((siteRestriction _ _ (smallToLisse p) R ⋙
    (AffineEtale.sheafEquiv p.spectrum _).functor).Linear R)

end

end WeightDuality
