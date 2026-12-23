import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDerivedExchange
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenDirectImageHolonomic
import Canon.Lemmas.LanglandsSatake.ExteriorProduct.EffaceableHomologyNatural
import Canon.Lemmas.LanglandsSatake.SmoothProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.PairTor
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Pullback
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TensorSwap
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.InverseImageDegreeZero

/-!
# The derived inverse image of an external product along a section

Let `e : T ⟶ Z` be a point, `T` being the base, and `s = (1, e) : X ⟶ X × Z` the section over it.
Then the cohomology of `Ls^* (N ⊠ B)` is `N ⊗ H^i Le^* B`, naturally in `N`: both derived functors
are computed on modules `B` with flat stalks, where they have no higher cohomology.

## Main results

* `LanglandsSatake.exists_epi_flat_stalks`: modules with flat stalks cover all.
* `LanglandsSatake.nonempty_homology_sectionPullback_iso`: the formula.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory SatakePackage.CategoryTheory Limits TopologicalSpace Opposite
  DerivedGeometry DerivedCategory ClassicalLanglands

open ClassicalLanglands.DerivedTensor (moduleStalk)

namespace SatakePackage.CategoryTheory.Functor

open _root_.CategoryTheory.Functor

variable {A B B' C C' : Type*} [Category* A] [Category* B] [Category* B'] [Category* C]
  [Category* C']

/-- An isomorphism of functors of pairs with a functor on the second argument, curried. -/
def curryExchangeSndIso (F : A × B ⥤ C) (G : C ⥤ C') (G' : B ⥤ B') (F' : A × B' ⥤ C')
    (κ : F ⋙ G ≅ (𝟭 A).prod G' ⋙ F') :
    curry.obj F ⋙ (whiskeringRight B C C').obj G ≅
      curry.obj F' ⋙ (whiskeringLeft B B' C').obj G' :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents (fun N => κ.app (M, N)) fun {N N'} g => by
      simpa using κ.hom.naturality ((𝟙 M, g) : (M, N) ⟶ (M, N')))
    fun {M M'} a => by
      ext N
      simpa using κ.hom.naturality ((a, 𝟙 N) : (M, N) ⟶ (M', N))

/-- A functor of pairs through a product of functors, with the factors replaced: the first by an
isomorphic functor, the second by a composite. -/
theorem nonempty_iso_prod_comp {A₁ B₁ : Type*} [Category* A₁] [Category* B₁] {H : A × B ⥤ C}
    {P P' : A ⥤ A₁} {Q : B ⥤ B₁} {G : B ⥤ B'} {Q' : B' ⥤ B₁} {F : A₁ × B₁ ⥤ C}
    (κ : H ≅ P.prod Q ⋙ F) (a : P ≅ P') (b : Q ≅ G ⋙ Q') :
    Nonempty (H ≅ (𝟭 A).prod G ⋙ P'.prod Q' ⋙ F) :=
  ⟨κ ≪≫ isoWhiskerRight (NatIso.prod a b) F⟩

end SatakePackage.CategoryTheory.Functor

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra stalkFunctionModule smooth_prod

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k] {X Z T : Over (Spec (CommRingCat.of k))}

/-- Every D-module on a smooth scheme is a quotient of one whose stalks are projective over the
operators, hence flat over the functions. -/
theorem exists_epi_flat_stalks [Smooth Z.hom]
    (M : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    ∃ (Q : SheafOfModules.{u} (differentialOperatorSheaf Z)) (π : Q ⟶ M), Epi π ∧ ∀ z : Z.left,
      Projective ((moduleStalk (differentialOperatorSheaf Z).obj z).obj Q.val) ∧
        Module.Flat (Z.left.presheaf.stalk z) ↑(TopCat.Presheaf.stalk Q.val.presheaf z) :=
            zeta% clean% by
  let R := differentialOperatorSheaf Z
  let α := constantsHom Z
  let M₀ := (SheafOfModules.forget R).obj M
  let adj := PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)
  have : IsIso (adj.counit.app M) := inferInstance
  have : Epi ((inducedAction α).app M₀) := inferInstanceAs (Epi ((inducedResolution α).π.app M₀))
  have := adj.isLeftAdjoint
  refine ⟨_, (PresheafOfModules.sheafification (𝟙 R.obj)).map ((inducedAction α).app M₀) ≫
    adj.counit.app M, epi_comp _ _, fun z => ?_⟩
  have hp := projective_moduleStalk_sheafification α
    (isSplitEpi_inducedAction_app_induced α M₀) z
  refine ⟨hp, ?_⟩
  obtain ⟨U, hzU, hU, n, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem (X := Z) z
  have := (IsProjective.iff_projective _).2 hp
  exact (stalkFrame Z hU c hzU).isFlatLeft_of_projective

variable [Smooth X.hom] [Smooth Z.hom] [Smooth T.hom] [IsIso T.hom] (e : T ⟶ Z)

/-- The map to a base isomorphic to that of the scheme. -/
def toBaseHom : X ⟶ T :=
  Over.homMk (X.hom ≫ inv T.hom) (by simp)

/-- The section over `e`. -/
abbrev baseSection : X ⟶ X ⨯ Z :=
  prod.lift (𝟙 X) (toBaseHom ≫ e)

omit [CharZero k] [Smooth X.hom] [Smooth Z.hom] [Smooth T.hom] in
/-- The scheme is its product with the base. -/
theorem isPullback_toBaseHom :
    IsPullback (𝟙 X : X ⟶ X).left (toBaseHom : X ⟶ T).left X.hom T.hom :=
  IsPullback.of_horiz_isIso ⟨by simp [toBaseHom]⟩

omit [Smooth Z.hom] in
-- the factors are variables, as in `ExternalProduct.Exact`: at the tensor product itself the
-- kernel would unfold it
/-- With the first argument fixed, pullback to the scheme and from the base, then tensoring, is
left exact. -/
theorem preservesFiniteLimits_pullback_tensor_obj
    (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {P : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X)}
    {Q : SheafOfModules.{u} (differentialOperatorSheaf T) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X)}
    {F : SheafOfModules.{u} (differentialOperatorSheaf X) ×
      SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X)}
    {G : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hP : (transferBimodule (𝟙 X)).sheafTensorOnSheaves = P)
    (hQ : (transferBimodule (toBaseHom : X ⟶ T)).sheafTensorOnSheaves = Q)
    (hG' : tensorFunctor X = G) (hG : Functor.curry.obj F = G) :
    PreservesFiniteLimits ((Functor.curry.obj (P.prod Q ⋙ F)).obj M) := by
  have h := (exact_pullbackTensor_right (isPullback_toBaseHom (X := X) (T := T)) M).1
  rw [hP, hQ, hG'] at h
  subst hG
  exact preservesFiniteLimits_of_natIso (curryProdObjIso P Q F M).symm

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Z)))]

omit [Smooth T.hom]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))] in
/-- Modules with flat stalks are acyclic: their external products have no lower cohomology of the
inverse image along the section. -/
theorem isZero_homology_sectionPullback
    (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (Q : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (hQ : ∀ z : Z.left,
      Module.Flat (Z.left.presheaf.stalk z) ↑(TopCat.Presheaf.stalk Q.val.presheaf z))
    {i : ℤ} (hi : i ≠ 0) :
    IsZero ((homologyFunctor _ i).obj ((derivedInverseImage (baseSection e)).obj
      ((singleFunctor _ 0).obj (((externalProduct X Z).obj N).obj Q)))) := by
  let p : X ⨯ Z ⟶ X := prod.fst
  let q : X ⨯ Z ⟶ Z := prod.snd
  let s : X ⟶ X ⨯ Z := baseSection e
  have : Smooth p.left :=
    MorphismProperty.of_isPullback (isPullback_prod_left X Z).flip ‹Smooth Z.hom›
  have : Flat (s ≫ p).left := by
    rw [show s ≫ p = 𝟙 X from prod.lift_fst _ _]
    exact inferInstanceAs (Flat (𝟙 X.left))
  have hP : ∀ x : (X ⨯ Z).left, Module.Flat ((X ⨯ Z).left.presheaf.stalk x)
      ↑(TopCat.Presheaf.stalk (transferPullback q Q).val.presheaf x) := fun x => by
    let := (q.left.stalkMap x).hom.toAlgebra
    obtain ⟨E, -⟩ := exists_transferStalkEquiv q x
    have := hQ (q.left x)
    exact Module.Flat.of_linearEquiv (E Q).symm
  have : IsIso ((inverseImageToDegreeZero s).app (((externalProduct X Z).obj N).obj Q)) := by
    rw [externalProduct_obj_obj]
    refine isIso_inverseImageToDegreeZero_app s _ fun x => fun n => ?_
    refine (isTorAcyclicAt_tensor_transferPullback s p (transferPullback q Q) N x
      (hP _) n).of_iso ?_
    exact (((transferBimodule s).stalkTensor x).leftDerived (n + 1)).mapIso
      ((moduleStalk _ _).mapIso ((SheafOfModules.forget _).mapIso
        (asIso (tensorSwap (transferPullback p N) (transferPullback q Q)))))
  refine IsZero.of_iso ?_ ((homologyFunctor _ i).mapIso (asIso
    ((inverseImageToDegreeZero s).app (((externalProduct X Z).obj N).obj Q))))
  exact isZero_homology_singleFunctor_obj _ hi

omit [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Z)))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
  [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))] in
/-- The inverse image along the section of an external product, from the inverse images to the
scheme and to the base. -/
theorem nonempty_pairsSectionPullback_iso :
    Nonempty (((modulePullback (prod.fst : X ⨯ Z ⟶ X)).prod
        (modulePullback (prod.snd : X ⨯ Z ⟶ Z)) ⋙ tensorModules (X ⨯ Z)) ⋙
          modulePullback (baseSection e) ≅
      (𝟭 _).prod (modulePullback e) ⋙
        (modulePullback (𝟙 X)).prod (modulePullback (toBaseHom : X ⟶ T)) ⋙ tensorModules X) :=
  Functor.nonempty_iso_prod_comp (externalProductPullbackIso (baseSection e))
    (transferPullbackCongr (prod.lift_fst _ _))
    (transferPullbackCongr (prod.lift_snd _ _) ≪≫ (transferPullbackCompIso toBaseHom e).symm)

/-- The exchange in degree zero. -/
theorem nonempty_sectionPullback_zero_iso :
    Nonempty (externalProduct X Z ⋙ (Functor.whiskeringRight _ _ _).obj
        (singleFunctor _ 0 ⋙ derivedInverseImage (baseSection e) ⋙ homologyFunctor _ 0) ≅
      Functor.curry.obj ((modulePullback (𝟙 X)).prod (modulePullback (toBaseHom : X ⟶ T)) ⋙
          tensorModules X) ⋙ (Functor.whiskeringLeft _ _ _).obj
            (singleFunctor _ 0 ⋙ derivedInverseImage e ⋙ homologyFunctor _ 0)) := by
  obtain ⟨κ⟩ := nonempty_pairsSectionPullback_iso (X := X) e
  let D : singleFunctor _ 0 ⋙ derivedInverseImage (baseSection (X := X) e) ⋙ homologyFunctor _ 0 ≅
      modulePullback (baseSection e) :=
    RelativeBimodule.derivedTensorSingleHomologyIso _ _
  let D' : singleFunctor _ 0 ⋙ derivedInverseImage e ⋙ homologyFunctor _ 0 ≅ modulePullback e :=
    RelativeBimodule.derivedTensorSingleHomologyIso _ _
  exact ⟨Functor.curryExchangeSndIso _ _ _ _ (Functor.isoWhiskerLeft _ D ≪≫ κ ≪≫
    Functor.isoWhiskerRight (NatIso.prod (Iso.refl (𝟭 _)) D'.symm) _)⟩

/-- **The cohomology of `Ls^* (N ⊠ B)`**, naturally in `N`. -/
theorem nonempty_homology_sectionPullback_iso
    (B : SheafOfModules.{u} (differentialOperatorSheaf Z)) (n : ℕ) :
    Nonempty ((externalProduct X Z).flip.obj B ⋙ singleFunctor _ 0 ⋙
        derivedInverseImage (baseSection e) ⋙ homologyFunctor _ (-(n : ℤ)) ≅
      (Functor.curry.obj ((modulePullback (𝟙 X)).prod (modulePullback (toBaseHom : X ⟶ T)) ⋙
          tensorModules X)).flip.obj
        ((homologyFunctor _ (-(n : ℤ))).obj
          ((derivedInverseImage e).obj ((singleFunctor _ 0).obj B)))) := by
  have hlim : ∀ M, PreservesFiniteLimits ((Functor.curry.obj
      ((modulePullback (𝟙 X)).prod (modulePullback (toBaseHom : X ⟶ T)) ⋙
        tensorModules X)).obj M) := fun M =>
    preservesFiniteLimits_pullback_tensor_obj M (P := modulePullback (𝟙 X))
      (Q := modulePullback (toBaseHom : X ⟶ T)) (F := tensorModules X) rfl rfl rfl rfl
  have hadd : ∀ M, ((Functor.curry.obj
      ((modulePullback (𝟙 X)).prod (modulePullback (toBaseHom : X ⟶ T)) ⋙
        tensorModules X)).obj M).Additive := fun M =>
    have := hlim M
    have := Functor.preservesZeroMorphisms_of_preserves_terminal_object (F := (Functor.curry.obj
      ((modulePullback (𝟙 X)).prod (modulePullback (toBaseHom : X ⟶ T)) ⋙ tensorModules X)).obj M)
    Functor.additive_of_preserves_binary_products _
  obtain ⟨κ⟩ := nonempty_sectionPullback_zero_iso (X := X) e
  refine nonempty_homology_exchange_natural (derivedInverseImage (baseSection e))
    (derivedInverseImage e) (externalProduct X Z) (Functor.curry.obj
      ((modulePullback (𝟙 X)).prod (modulePullback (toBaseHom : X ⟶ T)) ⋙ tensorModules X)) κ
    (fun M => ?_) B n
  obtain ⟨Q, π, hπ, hQ⟩ := exists_epi_flat_stalks M
  refine ⟨Q, π, hπ, fun i hi => ⟨fun N =>
    isZero_homology_sectionPullback e N Q (fun z => (hQ z).2) hi.ne, ?_⟩⟩
  have := isIso_inverseImageToDegreeZero_app e Q fun x =>
    @RelativeBimodule.IsTorAcyclicAt.of_projective _ _ _ _ _ _ _ _ (hQ (e.left x)).1
  exact (isZero_homology_singleFunctor_obj _ hi.ne).of_iso
    ((homologyFunctor _ i).mapIso (asIso ((inverseImageToDegreeZero e).app Q)))

end SatakePackage.LanglandsSatake

end
