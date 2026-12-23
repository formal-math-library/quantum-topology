import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.PointPushforward
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericTransfer

/-!
# The inverse image is bijective on maps between direct images

By Kashiwara's equivalence the derived inverse image along a closed immersion of one codimension
is bijective on maps between direct images of holonomic complexes, so on the classes of modules
that are direct images of holonomic ones.

## Main results

* `LanglandsSatake.bijective_derivedInverseImage_map_of_iso_push`: on complexes.
* `LanglandsSatake.bijective_derivedInverseImage_map_pushforward`: on classes of modules.
-/

universe w u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {X Y : SmoothVariety k}

attribute [local instance] SheafOfModules.hasExt

variable [Smooth X.obj.hom] [Smooth Y.obj.hom] (g : X ⟶ Y) [IsClosedImmersion (toSchemeHom g)]
  (c : ℤ) (hc : ∀ p : ℕ × ℕ, dimensionPairLocus g.hom p ≠ ⊥ → (p.1 : ℤ) - p.2 = c)

include I hc in
/-- **The derived inverse image is bijective on maps between direct images** along a closed
immersion. -/
theorem bijective_derivedInverseImage_map_of_iso_push
    {K K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf Y.obj))}
    {L L' : Hol.{w} X} (a : K ≅ ((P.holPush g).obj L).obj)
    (a' : K' ≅ ((P.holPush g).obj L').obj) :
    Function.Bijective fun f : K ⟶ K' => (derivedInverseImage g.hom).map f := by
  have := X.property.2.2
  obtain ⟨adj, _⟩ := I.closedAdj g ‹_›
  obtain ⟨u⟩ := nonempty_pull_push_iso P I g
  obtain ⟨σ⟩ := nonempty_shriekPullback_iso_of_difference g.hom c hc
  let F := P.holPush g ⋙ (holonomicComplexes Y.obj).ι
  let hF : F.FullyFaithful :=
    adj.fullyFaithfulLOfIsIsoUnit.comp (holonomicComplexes Y.obj).fullyFaithfulι
  let G := derivedInverseImage g.hom ⋙ shiftFunctor _ c
  let ν : F ⋙ G ≅ (holonomicComplexes X.obj).ι :=
    Functor.isoWhiskerLeft F σ.symm ≪≫
      Functor.isoWhiskerRight u (holonomicComplexes X.obj).ι ≪≫ Functor.leftUnitor _
  have hG : Function.Bijective fun f : F.obj L ⟶ F.obj L' => G.map f := by
    refine (Function.Bijective.of_comp_iff _ (hF.homEquiv (X := L) (Y := L')).bijective).1 ?_
    refine (congrArg Function.Bijective (funext fun f => ?_)).mp
      (((holonomicComplexes X.obj).fullyFaithfulι.homEquiv.trans
        ((ν.app L).homCongr (ν.app L')).symm).bijective)
    have hn : ν.hom.app L ≫ f.hom ≫ ν.inv.app L' = G.map (F.map f) :=
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ ν.inv.app L')
        (ν.hom.naturality f).symm)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (ν.hom_inv_id_app L')).trans (Category.comp_id _)))
    simp [Iso.homCongr, F, G]
    exact hn
  have hd : Function.Bijective fun f : F.obj L ⟶ F.obj L' => (derivedInverseImage g.hom).map f :=
    (Function.Bijective.of_comp_iff' ⟨(shiftFunctor _ c).map_injective,
      (shiftFunctor _ c).map_surjective⟩ _).1 hG
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    ((((derivedInverseImage g.hom).mapIso a).homCongr
      ((derivedInverseImage g.hom).mapIso a')).symm.bijective.comp
        (hd.comp (a.homCongr a').bijective))
  simp [Iso.homCongr, ← Functor.map_comp]

variable [PreservesFiniteLimits (pushforwardDModule g.hom)]
  [PreservesFiniteColimits (pushforwardDModule g.hom)]

include I hc in
/-- **It is bijective on classes** of modules that are direct images of holonomic ones. -/
theorem bijective_derivedInverseImage_map_pushforward
    {A B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
    {M N : SheafOfModules.{u} (differentialOperatorSheaf X.obj)} (hM : IsHolonomicDModule M)
    (hN : IsHolonomicDModule N) (a : A ≅ (pushforwardDModule g.hom).obj M)
    (b : B ≅ (pushforwardDModule g.hom).obj N) (n : ℤ) :
    Function.Bijective fun f : (singleFunctor _ 0).obj A ⟶ ((singleFunctor _ 0).obj B)⟦n⟧ =>
      (derivedInverseImage g.hom).map f := by
  obtain ⟨e⟩ := nonempty_pushDerived_iso P g
  let Q := holonomicComplexes.{w} X.obj
  let M₀ : Hol.{w} X := ⟨_, holonomicComplexes_single _ hM⟩
  let N₀ : Hol.{w} X := ⟨((singleFunctor _ 0).obj N)⟦n⟧,
    ObjectProperty.IsStableUnderShiftBy.le_shift _ (holonomicComplexes_single _ hN)⟩
  let s := (pushforwardDModule g.hom).mapDerivedCategorySingleFunctor 0
  exact bijective_derivedInverseImage_map_of_iso_push I g c hc
    ((singleFunctor _ 0).mapIso a ≪≫ (s.app M).symm ≪≫ e.app M₀)
    ((shiftFunctor _ n).mapIso ((singleFunctor _ 0).mapIso b ≪≫ (s.app N).symm) ≪≫
      (((pushforwardDModule g.hom).mapDerivedCategory.commShiftIso n).app _).symm ≪≫ e.app N₀)

end SatakePackage.LanglandsSatake

end
