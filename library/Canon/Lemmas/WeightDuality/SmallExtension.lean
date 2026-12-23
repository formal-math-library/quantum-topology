import Canon.Lemmas.EtaleDuality.Engine.AffineSite
import Canon.Lemmas.EtaleDuality.EtaleShriek
import Canon.Lemmas.WeightDuality.TerminalRestriction

/-!
# Restriction of étale sheaves to an étale scheme, extended by zero

The restriction of sheaves to an object `c` of the small affine étale site of a scheme, extended by
zero, only depends on the inverse image on the étale scheme `c`: it is the inverse image followed by
the left adjoint `j_!`. So a map of complexes is zero after this restriction if its inverse image is
zero.

## Main definitions

* `WeightDuality.smallToOver c`: the affine étale schemes over `c`, as objects over `c`.
* `WeightDuality.smallShriek c R`: extension by zero from the scheme `c`.

## Main results

* `WeightDuality.nonempty_iso_smallShriek`
* `WeightDuality.extendedRestriction_map_eq_zero`
-/

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory WebsterWilliamson EtaleDuality
open EtaleDuality.AffineEtale (ring ringMap homMk hom_ext specMap_ringMap mem_topology_iff)

noncomputable section

attribute [local instance] EtaleDuality.hasDerivedCategory

namespace WeightDuality

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B]
  [Abelian C] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] {F : A ⥤ B}
  {G : B ⥤ C} {H : A ⥤ C} [F.Additive] [G.Additive] [H.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- A map of complexes that an exact functor sends to zero is sent to zero by its composites. -/
theorem mapDerivedPlus_map_eq_zero (e : H ≅ F ⋙ G) {K M : Plus A} {g : K ⟶ M}
    (h : F.mapDerivedPlus.map g = 0) : H.mapDerivedPlus.map g = 0 := by
  let i := NatIso.mapDerivedPlus e ≪≫ F.mapDerivedPlusComp G
  refine (cancel_mono (i.hom.app M)).1 ((i.hom.naturality g).trans ?_)
  rw [Functor.comp_map, h, Functor.map_zero, comp_zero, zero_comp]

end

/-- For a site that is equivalent to the objects over `d`, every sheaf comes from this site. -/
theorem isInducedOver_of_isEquivalence {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {K : GrothendieckTopology D} {d : D} (u : C ⥤ Over d) [u.IsEquivalence] (c : C)
    {R : Type} [CommRing R] (N : Sheaf K (ModuleCat.{0} R)) :
    IsInducedOver (u ⋙ Over.forget d) c N := fun I ↦ by
  have : (Over.post (X := u.obj c) (Over.forget d)).IsEquivalence :=
    inferInstanceAs (u.obj c).iteratedSliceEquiv.functor.IsEquivalence
  have : (Over.post (X := c) (u ⋙ Over.forget d)).IsEquivalence :=
    Functor.isEquivalence_of_iso (Over.postComp u (Over.forget d)).symm
  let e := (Over.post (X := c) (u ⋙ Over.forget d)).op.asEquivalence.congrLeft (E := ModuleCat R)
  exact (Functor.FullyFaithful.ofFullyFaithful e.inverse).map_bijective
    ((Over.forget ((u ⋙ Over.forget d).obj c)).op ⋙ N.obj) ((Over.forget _).op ⋙ I.obj)

variable {X : Scheme.{0}} (c : X.AffineEtale)

/-! ### The affine étale site of an affine étale scheme -/

/-- An affine étale scheme over `c`, as one over the base. -/
def smallToBase (V : (Spec (ring c)).AffineEtale) : X.AffineEtale :=
  .mk ((V.hom : Spec (ring V) ⟶ Spec (ring c)) ≫ c.hom)

/-- The affine étale schemes over `c`, as objects over `c`. -/
def smallToOver : (Spec (ring c)).AffineEtale ⥤ Over c where
  obj V := Over.mk (homMk (U := smallToBase c V) (Spec.preimage V.hom)
    (congrArg (· ≫ c.hom) (Spec.map_preimage V.hom)))
  map {V W} f := Over.homMk (homMk (U := smallToBase c V) (V := smallToBase c W) (ringMap f :)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ c.hom) (specMap_ringMap f)))) <|
    hom_ext <| Spec.map_injective <| (Spec.map_comp _ _).trans <|
      (congrArg (_ ≫ ·) (Spec.map_preimage W.hom)).trans <|
        (specMap_ringMap f).trans (Spec.map_preimage V.hom).symm
  map_id _ := Over.OverMorphism.ext (hom_ext rfl)
  map_comp _ _ := Over.OverMorphism.ext (hom_ext rfl)

instance : (smallToOver c).Faithful where
  map_injective h := hom_ext (congrArg (fun a ↦ ringMap a.left) h)

instance : (smallToOver c).Full where
  map_surjective {V W} f := by
    have h : Spec.map (ringMap f.left :) ≫ W.hom = V.hom :=
      (congrArg (_ ≫ ·) (Spec.map_preimage W.hom).symm).trans <| (Spec.map_comp _ _).symm.trans <|
        (congrArg (fun a ↦ Spec.map (ringMap a)) (Over.w f)).trans (Spec.map_preimage V.hom)
    exact ⟨homMk (ringMap f.left :) h, Over.OverMorphism.ext (hom_ext rfl)⟩

instance : (smallToOver c).EssSurj where
  mem_essImage Y := by
    have : Etale (Spec.map (ringMap Y.hom) ≫ c.hom) := by
      rw [specMap_ringMap]
      infer_instance
    have : Etale (Spec.map (ringMap Y.hom)) := .of_comp _ c.hom
    let V : (Spec (ring c)).AffineEtale := .mk (Spec.map (ringMap Y.hom))
    have h : (smallToBase c V).hom = Y.left.hom := specMap_ringMap Y.hom
    let e : smallToBase c V ≅ Y.left :=
      { hom := homMk (𝟙 (ring Y.left)) ((congrArg (· ≫ Y.left.hom) (Spec.map_id _)).trans
          ((Category.id_comp _).trans h.symm))
        inv := homMk (𝟙 (ring Y.left)) ((congrArg (· ≫ (smallToBase c V).hom) (Spec.map_id _)).trans
          ((Category.id_comp _).trans h))
        hom_inv_id := hom_ext (Category.comp_id _)
        inv_hom_id := hom_ext (Category.comp_id _) }
    exact ⟨V, ⟨Over.isoMk e (hom_ext ((Category.comp_id _).trans (Spec.preimage_map _).symm))⟩⟩

instance : (smallToOver c).IsEquivalence where

instance : (smallToOver c).IsContinuous (Scheme.AffineEtale.topology (Spec (ring c)))
    ((Scheme.AffineEtale.topology X).over c) :=
  Functor.isContinuous_iff_coverPreserving.2 ⟨fun {V S} hS ↦ by
    rw [GrothendieckTopology.mem_over_iff, mem_topology_iff]
    intro P
    obtain ⟨W, f, hf, hP⟩ := mem_topology_iff.1 hS P
    exact ⟨_, _, Sieve.image_mem_functorPushforward _ _ (Sieve.image_mem_functorPushforward _ _ hf),
      hP⟩⟩

instance : (smallToOver c ⋙ Over.forget c).IsContinuous
    (Scheme.AffineEtale.topology (Spec (ring c))) (Scheme.AffineEtale.topology X) :=
  Functor.isContinuous_comp _ _ _ ((Scheme.AffineEtale.topology X).over c) _

/-! ### Extension by zero -/

variable (R : Type) [CommRing R]

/-- The restriction of sheaves to the affine étale schemes over `c`. -/
abbrev smallRestrict : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R) ⥤
    Sheaf (Scheme.AffineEtale.topology (Spec (ring c))) (ModuleCat.{0} R) :=
  siteRestriction _ _ (smallToOver c ⋙ Over.forget c) R

/-- The restriction to the affine étale schemes over `c` is the restriction of étale sheaves. -/
def smallRestrictIso : smallRestrict c R ≅
    (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).functor ⋙
      EtaleSheaf.restrict R (c.hom : Spec (ring c) ⟶ X) ⋙
        (Scheme.AffineEtale.sheafEquiv (Spec (ring c)) (ModuleCat.{0} R)).inverse :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).unitIso _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Iso.refl _)

/-- Extension by zero from an affine étale scheme, on the affine étale sites. -/
def smallShriek : Sheaf (Scheme.AffineEtale.topology (Spec (ring c))) (ModuleCat.{0} R) ⥤
    Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R) :=
  (Scheme.AffineEtale.sheafEquiv (Spec (ring c)) (ModuleCat.{0} R)).functor ⋙
    EtaleSheaf.shriek R (c.hom : Spec (ring c) ⟶ X) ⋙
      (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).inverse

/-- Extension by zero is left adjoint to the restriction. -/
def smallShriekAdj : smallShriek c R ⊣ smallRestrict c R :=
  (((Scheme.AffineEtale.sheafEquiv (Spec (ring c)) (ModuleCat.{0} R)).toAdjunction.comp
    (EtaleSheaf.shriekRestrictAdj R (c.hom : Spec (ring c) ⟶ X))).comp
      (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).symm.toAdjunction).ofNatIsoRight
        (smallRestrictIso c R).symm

/-- **The restriction to an étale scheme, extended by zero**, is the inverse image on this scheme,
followed by the extension by zero. -/
theorem nonempty_iso_smallShriek :
    Nonempty ((extendedRestriction (Scheme.AffineEtale.topology X) R).obj c ≅
      smallRestrict c R ⋙ smallShriek c R) := by
  let t := (smallToOver c).objPreimage (Over.mk (𝟙 c))
  let e : (smallToOver c).obj t ≅ Over.mk (𝟙 c) := (smallToOver c).objObjPreimageIso _
  have h₁ := isIso_fromRestriction (J := Scheme.AffineEtale.topology (Spec (ring c))) (R := R)
    ((Over.mkIdTerminal.ofIso e.symm).isTerminalOfObj (smallToOver c) t)
  have h₂ (N : Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R)) :=
    (isInducedOver_of_isEquivalence (smallToOver c) t N).isIso (smallShriekAdj c R)
  have h₃ := NatIso.isIso_of_isIso_app (counitSquare (smallShriekAdj c R)
    (compareRestriction _ (smallToOver c ⋙ Over.forget c) t))
  exact ⟨(extendedRestriction _ R).mapIso ((Over.forget c).mapIso e.symm) ≪≫
    (asIso (counitSquare (smallShriekAdj c R) (compareRestriction _ _ t))).symm ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft _ (asIso (fromRestriction _ R t)) ≪≫
        Functor.rightUnitor _) _⟩

instance : (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).inverse.Additive := ⟨rfl⟩

instance : (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).functor.Additive :=
  have : (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).symm.functor.Additive := ⟨rfl⟩
  (Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).symm.inverse_additive

variable {R} [HasDerivedCategory (Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R))]

/-- A map of complexes is zero on an étale scheme, extended by zero, if its inverse image is. -/
theorem extendedRestriction_map_eq_zero
    {K M : Plus (Sheaf (Scheme.AffineEtale.topology X) (ModuleCat.{0} R))} {g : K ⟶ M}
    (h : (EtaleComplex.pull R c.hom).map
      ((Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)).functor.mapDerivedPlus.map g) = 0) :
    ((extendedRestriction (Scheme.AffineEtale.topology X) R).obj c).mapDerivedPlus.map g = 0 := by
  let E := Scheme.AffineEtale.sheafEquiv X (ModuleCat.{0} R)
  let E' := Scheme.AffineEtale.sheafEquiv (Spec (ring c)) (ModuleCat.{0} R)
  let j : Spec (ring c) ⟶ X := c.hom
  let i := E.functor.mapDerivedPlusComp (EtaleSheaf.pull R j)
  have hF : (E.functor ⋙ EtaleSheaf.pull R j).mapDerivedPlus.map g = 0 :=
    (cancel_mono (i.hom.app M)).1 <| (i.hom.naturality g).trans <|
      (congrArg (_ ≫ ·) h).trans (comp_zero.trans zero_comp.symm)
  obtain ⟨e⟩ := nonempty_iso_smallShriek c R
  have e' : (extendedRestriction (Scheme.AffineEtale.topology X) R).obj c ≅
      (E.functor ⋙ EtaleSheaf.pull R j) ⋙ E'.inverse ⋙ E'.functor ⋙ EtaleSheaf.shriek R j ⋙
        E.inverse :=
    e ≪≫ Functor.isoWhiskerRight (smallRestrictIso c R ≪≫ Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight (EtaleSheaf.restrictIso R j) _)) _
  exact mapDerivedPlus_map_eq_zero e' hF

end WeightDuality
