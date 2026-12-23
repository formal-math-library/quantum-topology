import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.PulledSheaves

/-!
# Products of three crystals on graphs

The crystals of lifts of Satake modules to graphs are those of holonomic D-modules.  So their
products on triples of graphs are compact and vanish off the triples in the locus, and they have no
maps to the desuspensions of pullbacks of such crystals along the compositions of graphs.

## Main results

* `SatakeTheory.PullbackComp.tensorIso`: pullbacks of products of pullbacks.
* `SatakeTheory.OneLabel.isModuleCrystal_triple`: products are the crystals of holonomic D-modules.
* `SatakeTheory.OneLabel.subsingleton_hom_triple`: no low maps.
-/

noncomputable section

universe w u v₁ u₁ v₂ u₂

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory LanglandsStatement LanglandsSatake
  DerivedGeometry InfinityCat
open ClassicalLanglands (transferPullback)
open DerivedGeometry.Prestack (schemeDeRham underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsSpectral (toSheafColours colourPullback sheafTensor)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory

section

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {𝒞 : ℬ → Type u₂} [∀ X, Category.{v₂} (𝒞 X)]
  [∀ X, MonoidalCategory (𝒞 X)] {pull : ∀ {X Y : ℬ}, (X ⟶ Y) → 𝒞 Y ⥤ 𝒞 X}
  [∀ {X Y : ℬ} (f : X ⟶ Y), (pull f).Monoidal] (κ : PullbackComp pull)
  {X X' Y₁ Y₂ : ℬ} {φ : X' ⟶ X} {f : X ⟶ Y₁} {g : X ⟶ Y₂} {f' : X' ⟶ Y₁} {g' : X' ⟶ Y₂}

/-- The pullback of a product of pullbacks. -/
def PullbackComp.tensorIso (w : φ ≫ f = f') (w' : φ ≫ g = g') (A : 𝒞 Y₁) (B : 𝒞 Y₂) :
    (pull f').obj A ⊗ (pull g').obj B ≅ (pull φ).obj ((pull f).obj A ⊗ (pull g).obj B) :=
  ((κ.iso w A).symm ⊗ᵢ (κ.iso w' B).symm) ≪≫ Functor.Monoidal.μIso (pull φ) _ _

end

namespace OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}

omit [IsAlgClosed k] in
/-- Pullbacks of sheaves along maps that are equal. -/
theorem heq_colourPullback_map {A A' B B' : Over (Spec (.of k))} (hA : A = A') (hB : B = B')
    {f : A ⟶ B} {f' : A' ⟶ B'} (h : f ≍ f') :
    colourPullback (X := (schemePrestack A).deRham) (Y := (schemePrestack B).deRham)
      ((schemeDeRham k).map f) ≍ colourPullback (X := (schemePrestack A').deRham)
        (Y := (schemePrestack B').deRham) ((schemeDeRham k).map f') := by
  subst hA hB h
  rfl

/-- The product of the lifts of three Satake modules. -/
theorem externalDModule_triple_obj {a b c d : ℕ} (L : (ρ.IsSatakeModule P d).FullSubcategory)
    (M : (ρ.IsSatakeModule P c).FullSubcategory) (N : (ρ.IsSatakeModule P b).FullSubcategory) :
    (externalDModule (X := smoothProd (graphSmooth ρ c d) (graphSmooth ρ b c))
      (Y := graphSmooth ρ a b) (externalDModule ((satakeLift ρ P c d).obj L)
        ((satakeLift ρ P b c).obj M)) ((satakeLift ρ P a b).obj N)).obj =
          ((externalProduct (graphAmbient ρ c d ⨯ graphAmbient ρ b c) (graphAmbient ρ a b)).obj
            (liftProduct ρ b c d L.obj M.obj)).obj ((graphLift ρ a b).obj N.obj) :=
  (congrArg (fun F => (F.obj (externalDModule ((satakeLift ρ P c d).obj L)
      ((satakeLift ρ P b c).obj M)).obj).obj ((graphLift ρ a b).obj N.obj))
    (show externalProduct (smoothProd (graphSmooth ρ c d) (graphSmooth ρ b c)).obj
      (graphSmooth ρ a b).obj = externalProduct (graphAmbient ρ c d ⨯ graphAmbient ρ b c)
        (graphAmbient ρ a b) from rfl)).trans
    (congrArg (fun A => ((externalProduct (graphAmbient ρ c d ⨯ graphAmbient ρ b c)
      (graphAmbient ρ a b)).obj A).obj ((graphLift ρ a b).obj N.obj))
        (externalDModule_satakeLift_obj L M))

variable [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)}

variable (hext : KeepsExternalProducts E) {a b c d : ℕ}
  {L : (ρ.IsSatakeModule P d).FullSubcategory} {M : (ρ.IsSatakeModule P c).FullSubcategory}
  {N : (ρ.IsSatakeModule P b).FullSubcategory}
  {K : HoCrystals (schemePrestack ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b))}
  (i : (toSheafColours (schemePrestack
      ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).deRham).obj K ≅
    ((colourPullback (X := (schemePrestack
        ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).deRham)
      (Y := (schemePrestack (graphAmbient ρ c d)).deRham)
        ((schemeDeRham k).map (prod.fst ≫ prod.fst))).obj
        ((toSheafColours _).obj ((graphCrystal ρ P E c d).obj L)) ⊗
      (colourPullback (X := (schemePrestack
          ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).deRham)
        (Y := (schemePrestack (graphAmbient ρ b c)).deRham)
          ((schemeDeRham k).map (prod.fst ≫ prod.snd))).obj
        ((toSheafColours _).obj ((graphCrystal ρ P E b c).obj M))) ⊗
      (colourPullback (X := (schemePrestack
          ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).deRham)
        (Y := (schemePrestack (graphAmbient ρ a b)).deRham) ((schemeDeRham k).map prod.snd)).obj
          ((toSheafColours _).obj ((graphCrystal ρ P E a b).obj N)))

include hext i

/-- **The product of three crystals of lifts** is the crystal of the product of the lifts. -/
theorem isModuleCrystal_triple :
    IsModuleCrystal E (smoothProd (smoothProd (graphSmooth ρ c d) (graphSmooth ρ b c))
        (graphSmooth ρ a b)) (tripleLocus ρ a b c d)
      (graphDegree ρ c d + graphDegree ρ b c + graphDegree ρ a b)
      (externalDModule (externalDModule ((satakeLift ρ P c d).obj L) ((satakeLift ρ P b c).obj M))
        ((satakeLift ρ P a b).obj N)) K := by
  have := Prestack.quasicategory_qcoh
    (schemePrestack (graphAmbient ρ c d ⨯ graphAmbient ρ b c)).deRham
  have : (toSheafColours
      (schemePrestack (graphAmbient ρ c d ⨯ graphAmbient ρ b c)).deRham).IsEquivalence :=
    Operators.isEquivalence_underlyingToColours (sheafTensor _)
  let ε := (toSheafColours
      (schemePrestack (graphAmbient ρ c d ⨯ graphAmbient ρ b c)).deRham).objObjPreimageIso
    ((colourPullback (X := (schemePrestack (graphAmbient ρ c d ⨯ graphAmbient ρ b c)).deRham)
      (Y := (schemePrestack (graphAmbient ρ c d)).deRham) ((schemeDeRham k).map prod.fst)).obj
        ((toSheafColours _).obj ((graphCrystal ρ P E c d).obj L)) ⊗
      (colourPullback (X := (schemePrestack (graphAmbient ρ c d ⨯ graphAmbient ρ b c)).deRham)
        (Y := (schemePrestack (graphAmbient ρ b c)).deRham) ((schemeDeRham k).map prod.snd)).obj
          ((toSheafColours _).obj ((graphCrystal ρ P E b c).obj M)))
  have j := i ≪≫ (((PullbackComp.sheaves k).tensorIso
    (X := (schemePrestack (graphAmbient ρ c d ⨯ graphAmbient ρ b c)).deRham)
    (X' := (schemePrestack ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).deRham)
    (Y₁ := (schemePrestack (graphAmbient ρ c d)).deRham)
    (Y₂ := (schemePrestack (graphAmbient ρ b c)).deRham)
    ((schemeDeRham k).map_comp prod.fst prod.fst).symm
    ((schemeDeRham k).map_comp prod.fst prod.snd).symm _ _ ≪≫ (colourPullback
      (X := (schemePrestack
        ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).deRham)
      (Y := (schemePrestack (graphAmbient ρ c d ⨯ graphAmbient ρ b c)).deRham) _).mapIso ε.symm) ⊗ᵢ
        Iso.refl _)
  exact (isModuleCrystal_pair hext ε).tensor hext (isModuleCrystal_graphCrystal N) j
    (eq_of_heq (heq_colourPullback_map
      (A := (graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)
      (A' := (smoothProd (smoothProd (graphSmooth ρ c d) (graphSmooth ρ b c))
        (graphSmooth ρ a b)).obj) (B := graphAmbient ρ c d ⨯ graphAmbient ρ b c)
      (B' := (smoothProd (graphSmooth ρ c d) (graphSmooth ρ b c)).obj) rfl rfl (f := prod.fst)
        (f' := prod.fst) HEq.rfl)) rfl

/-- **No low maps** from the product of three crystals of lifts to the pullback of a fourth along
the compositions of graphs. -/
theorem subsingleton_hom_triple [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (hρ : IsSelfDual ρ)
    (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P) (hE : ∀ X, IsCrystalComparison X (E X))
    (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
    (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
        ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
          (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hL : windowModules ρ P c d L.obj)
    (hM : windowModules ρ P b c M.obj) (hN : windowModules ρ P a b N.obj)
    {Q : (ρ.IsSatakeModule P d).FullSubcategory} {K' : HoCrystals (schemePrestack
      ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b))}
    (i' : (toSheafColours (schemePrestack
        ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).deRham).obj K' ≅
      (colourPullback (X := (schemePrestack
          ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b)).deRham)
        (Y := (schemePrestack (graphAmbient ρ a d)).deRham) ((schemeDeRham k).map
          (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d))).obj
            ((toSheafColours _).obj ((graphCrystal ρ P E a d).obj Q))) (p : ℕ) (G)
    (hK : IsIteratedSuspension _ (p + 1) G K'.as.as) : Subsingleton (K ⟶ SSet.hoObj G) := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  have := smooth_graphAmbient ρ a d
  let f : smoothProd (smoothProd (graphSmooth ρ c d) (graphSmooth ρ b c)) (graphSmooth ρ a b) ⟶
      graphSmooth ρ a d :=
    ⟨prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫ graphComp ρ a b d⟩
  have h₁ : Smooth (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b))).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_prod_map_id_right _ _).map (Over.forget _)).flip (smooth_graphComp ρ b c d)
  have : Smooth f.hom.left := MorphismProperty.comp_mem @Smooth _ _ h₁ (smooth_graphComp ρ a b d)
  exact (isModuleCrystal_triple hext i).subsingleton_hom hE
    ((isModuleCrystal_graphCrystal Q).pullback f (hloc _) (hpull f) i' rfl)
    (Z := (graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b) rfl
    (B := transferPullback (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫
      graphComp ρ a b d) ((graphLift ρ a d).obj Q.obj))
    (heq_of_eq (externalDModule_triple_obj L M N)) HEq.rfl
    (fun j hj g => hρ.eq_zero_of_windowModules_threefold hG hab hbc hcd hL hM hN hdec
      (isHolonomicDModule_graphLift ρ (a := a) (b := d) (M := Q.obj) Q.property.1) (by
        unfold graphDegree at hj
        linarith) g) p G hK

end OneLabel

end SatakeTheory

end
