import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.GenericPairModule
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.KunnethPushforward

/-!
# The generic fibre of the family of a product and its classes

Let the module `L` of a family be, over changed parameters, the direct image of the inverse image
of `A ⊠ B` along a closed immersion over the parameters. Then its cut at the point `c` is the
slice of the direct image of `A ⊠ B` by the fibre of the immersion, following by this cut is
bijective on classes, and the classes of the fibre are the tensor product of those of `A` and `B`.

## Main results

* `LanglandsSatake.nonempty_structureModule_iso_externalProduct`: `O ≅ O ⊠ O`.
* `LanglandsSatake.isClosedImmersion_pairFibre`: the fibre of the immersion.
* `LanglandsSatake.exists_pairFactor_kunneth`: the fibre and its Künneth equivalence.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  LanglandsStatement DerivedCategory

open scoped Polynomial TensorProduct

open Polynomial (X C)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt standardDModuleDerived smooth_line

/-- The functions on a product are the product of the functions. -/
theorem nonempty_structureModule_iso_externalProduct {k : Type u} [Field k] [CharZero k]
    (Y Z : Over (Spec (CommRingCat.of k))) [Smooth Y.hom] [Smooth Z.hom] [Smooth (Y ⨯ Z).hom] :
    Nonempty (structureModule (Y ⨯ Z) ≅
      ((externalProduct Y Z).obj (structureModule Y)).obj (structureModule Z)) :=
  ⟨(externalProductStructureIso Y Z (structureModule Y) ≪≫
    transferPullbackEvalIso (prod.fst : Y ⨯ Z ⟶ Y)).symm⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P)
  {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra.Smooth k R']
  (ι : k[X] →ₐ[k] R') (ψ : R' →ₐ[k] k) {c : k} (hψ : ψ (ι X) = c) (Y Z W : SmoothVariety k)
  [Smooth W.obj.hom] [QuasiCompact W.obj.hom] [Smooth Y.obj.hom] [Smooth Z.obj.hom]
  [Smooth (Y.obj ⨯ Z.obj).hom] [QuasiCompact (Y.obj ⨯ Z.obj).hom]
  [Smooth (W.obj ⨯ baseOver k k[X]).hom]
  [SmoothOfRelativeDimension 1
    (toSchemeHom (prodVarietyFst (prodVariety Y Z) (parameterVariety k R')))]
  (σ : prodVariety (prodVariety Y Z) (parameterVariety k R') ⟶
    prodVariety W (parameterVariety k R'))
  [IsClosedImmersion (toSchemeHom σ)] (hσ : σ.hom ≫ prod.snd = prod.snd)
  [IsOpenImmersion (prod.map (𝟙 W.obj) (baseMap k ι)).left]
  [Smooth (prodVariety (prodVariety Y Z) (parameterVariety k R')).obj.hom]
  [Smooth (prodVariety W (parameterVariety k R')).obj.hom]
  {A : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Z.obj)}
  (hA : IsHolonomicDModule A) (hB : IsHolonomicDModule B)
  {L : SheafOfModules.{u} (differentialOperatorSheaf (W.obj ⨯ baseOver k k[X]))}
  (hL : IsHolonomicDModule L)
  (e : (restrictDModules (prod.map (𝟙 W.obj) (baseMap k ι))).obj L ≅
    (pushforwardDModule σ.hom).obj
      ((modulePullback (prodVarietyFst (prodVariety Y Z) (parameterVariety k R')).hom).obj
        (((externalProduct Y.obj Z.obj).obj A).obj B)))
  (hKc : haveI : Smooth (prodVariety W (parameterVariety k k[X])).obj.hom :=
      ‹Smooth (W.obj ⨯ baseOver k k[X]).hom›
    constantObjects I.operations (parameterVariety k k[X])
    ((I.operations.push (prodVarietySnd W (parameterVariety k k[X]))).obj
      ⟨(singleFunctor (SheafOfModules.{u}
          (differentialOperatorSheaf (prodVariety W (parameterVariety k k[X])).obj)) 0).obj L,
        holonomicComplexes_single _ hL⟩))
  {HA HB : Type u} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (fA : HA →ₗ[k] ∀ n, Ext.{u} (structureModule Y.obj) A n) (hfA : Function.Bijective fA)
  (fB : HB →ₗ[k] ∀ n, Ext.{u} (structureModule Z.obj) B n) (hfB : Function.Bijective fB)

include hσ in
omit [IsAlgClosed k] [CharZero k] [Smooth W.obj.hom]
  [QuasiCompact W.obj.hom] [Smooth Y.obj.hom] [Smooth Z.obj.hom] [Smooth (Y.obj ⨯ Z.obj).hom]
  [QuasiCompact (Y.obj ⨯ Z.obj).hom] [Smooth (W.obj ⨯ baseOver k k[X]).hom]
  [SmoothOfRelativeDimension 1
    (toSchemeHom (prodVarietyFst (prodVariety Y Z) (parameterVariety k R')))]
  [Smooth (prodVariety (prodVariety Y Z) (parameterVariety k R')).obj.hom]
  [Smooth (prodVariety W (parameterVariety k R')).obj.hom] in
/-- The fibre of the immersion is a closed immersion. -/
theorem isClosedImmersion_pairFibre :
    IsClosedImmersion (rationalSlice ψ (prodVariety Y Z).obj ≫ σ.hom ≫ prod.fst).left := by
  let σ₀ : prodVariety Y Z ⟶ W :=
    ObjectProperty.homMk (rationalSlice ψ (prodVariety Y Z).obj ≫ σ.hom ≫ prod.fst)
  have h : rationalSlice ψ (prodVariety Y Z).obj ≫ σ.hom = σ₀.hom ≫ rationalSlice ψ W.obj :=
    rationalSlice_comp_eq ψ _ hσ
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (isPullback_rationalSlice ψ σ.hom hσ σ₀.hom h) ‹IsClosedImmersion (toSchemeHom σ)›

variable (σ₀ : Y.obj ⨯ Z.obj ⟶ W.obj)
  (hσ₀ : rationalSlice ψ (prodVariety Y Z).obj ≫ σ.hom ≫ prod.fst = σ₀)
  [IsClosedImmersion σ₀.left] [PreservesFiniteLimits (pushforwardDModule σ₀)]
  [PreservesFiniteColimits (pushforwardDModule σ₀)]

set_option maxHeartbeats 800000 in
-- the product of varieties is compared with that over the field by unfolding
include I hψ hσ hA hB hL e hKc hfA hfB hσ₀ in
/-- **The fibre at a generic point of the family of a product**, with bijective restriction, and
the Künneth equivalence of its classes. -/
theorem exists_pairFactor_kunneth :
    Nonempty ((cutTarget (parameterFunction W.obj (X - C c : k[X]))).obj L ≅
        (sliceImage (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _)
          (parameterFunction W.obj (X - C c : k[X]))).obj
            ((pushforwardDModule σ₀).obj (((externalProduct Y.obj Z.obj).obj A).obj B))) ∧
      Mono ((localisationUnit (parameterFunction W.obj (X - C c : k[X]))).app L) ∧
      (∀ n, Function.Bijective fun x : Ext.{u} (structureModule (W.obj ⨯ baseOver k k[X])) L n =>
        x.comp (cut (parameterFunction W.obj (X - C c : k[X])) L) rfl) ∧
      ∃ v : structureModule (Y.obj ⨯ Z.obj) ≅
          ((externalProduct Y.obj Z.obj).obj (structureModule Y.obj)).obj (structureModule Z.obj),
      ∃ G : ∀ m, Ext.{u} (structureModule W.obj)
          ((pushforwardDModule σ₀).obj
            (structureModule (Y.obj ⨯ Z.obj))) m,
        (∀ M, Function.Bijective fun x : ∀ l, Ext.{u} (structureModule (Y.obj ⨯ Z.obj)) M l =>
          gradedComp G (LanglandsSatake.gradedMap (pushforwardDModule σ₀) x)) ∧
        (∀ m : ℕ, gradedPost G
            ((pushforwardDModule σ₀).map
              (dimensionProjection (Y.obj ⨯ Z.obj) m)) ∈
          degreeClasses (-(m : ℤ)) (structureModule W.obj)
            ((pushforwardDModule σ₀).obj
              (structureModule (Y.obj ⨯ Z.obj)))) ∧
        ∃ κ : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{u} (structureModule W.obj)
            ((pushforwardDModule σ₀).obj
              (((externalProduct Y.obj Z.obj).obj A).obj B)) n,
          ∀ x y, κ (x ⊗ₜ y) = gradedComp G (LanglandsSatake.gradedMap
            (pushforwardDModule σ₀)
            (gradedPre v.hom (productClasses.{u, u} k (externalProduct Y.obj Z.obj)
              (structureModule Y.obj) A (structureModule Z.obj) B (fA x) (fB y)))) := by
  have hN := isHolonomicDModule_externalProduct (Y := Y.obj) (Z := Z.obj)
    (prodVariety Y Z).property.1 hA hB
  have hF := cut_of_restrictDModules_iso I ι ψ hψ (prodVariety Y Z) W σ hσ hN hL e hKc
  have hθ : Nonempty ((cutTarget (parameterFunction W.obj (X - C c : k[X]))).obj L ≅
      (sliceImage (prod.fst : W.obj ⨯ baseOver k k[X] ⟶ _)
        (parameterFunction W.obj (X - C c : k[X]))).obj
          ((pushforwardDModule σ₀).obj (((externalProduct Y.obj Z.obj).obj A).obj B))) := by
    subst hσ₀
    exact hF.1
  have hv := nonempty_structureModule_iso_externalProduct Y.obj Z.obj
  exact ⟨hθ, hF.2.1, hF.2.2, hv.some,
    exists_kunneth_closedImmersion (X := Y) (Y := Z) σ₀ hA.isQuasicoherent hB.isQuasicoherent
      fA hfA fB hfB hv.some⟩

end SatakePackage.LanglandsSatake

end
