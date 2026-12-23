import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LowClasses
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ModuleCrystals

/-!
# Products of crystals on graphs

The crystals of lifts of Satake modules to graphs are those of holonomic D-modules.  So their
products on pairs of graphs are compact and vanish off the pairs in the locus, and they have no maps
to the desuspensions of pullbacks of such crystals along the composition of graphs.

## Main results

* `SatakeTheory.OneLabel.isModuleCrystal_pair`: products are the crystals of holonomic D-modules.
* `SatakeTheory.OneLabel.subsingleton_hom_pair`: no low maps.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory LanglandsStatement LanglandsSatake
  DerivedGeometry InfinityCat
open ClassicalLanglands (transferPullback)
open DerivedGeometry.Prestack (schemeDeRham underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsSpectral (toSheafColours colourPullback)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.OneLabel

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}

/-- The product of the lifts of two Satake modules. -/
theorem externalDModule_satakeLift_obj {a b c : ℕ} (M : (ρ.IsSatakeModule P c).FullSubcategory)
    (N : (ρ.IsSatakeModule P b).FullSubcategory) :
    (externalDModule (X := graphSmooth ρ b c) (Y := graphSmooth ρ a b)
      ((satakeLift ρ P b c).obj M) ((satakeLift ρ P a b).obj N)).obj =
        liftProduct ρ a b c M.obj N.obj :=
  congrArg (fun F => (F.obj ((graphLift ρ b c).obj M.obj)).obj ((graphLift ρ a b).obj N.obj))
    (show externalProduct (graphSmooth ρ b c).obj (graphSmooth ρ a b).obj =
      externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b) from rfl)

variable [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    HoCrystals (schemePrestack Y.obj)}

/-- The crystals of lifts, as a composite. -/
theorem graphCrystal_eq (a b : ℕ) : graphCrystal ρ P E a b = satakeLift ρ P a b ⋙
    DerivedCategory.singleFunctor (DModule (graphSmooth ρ a b).obj) (graphDegree ρ a b) ⋙
      E (graphSmooth ρ a b) :=
  rfl

/-- The crystals of lifts of Satake modules are those of holonomic D-modules. -/
theorem isModuleCrystal_graphCrystal {a b : ℕ} (M : (ρ.IsSatakeModule P b).FullSubcategory) :
    IsModuleCrystal E (graphSmooth ρ a b) (graphLocus ρ a b) (graphDegree ρ a b)
      ((satakeLift ρ P a b).obj M) ((graphCrystal ρ P E a b).obj M) where
  nonempty_iso := ⟨eqToIso (Functor.congr_obj (graphCrystal_eq a b) M)⟩
  isHolonomic := isHolonomicDModule_graphLift ρ (a := a) (b := b) (M := M.obj) M.property.1
  off := dModulesOff_iff_isZeroOn.2
    (isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ a b M.obj))

variable (hext : KeepsExternalProducts E) {a b c : ℕ} {M : (ρ.IsSatakeModule P c).FullSubcategory}
  {N : (ρ.IsSatakeModule P b).FullSubcategory}
  {K : HoCrystals (schemePrestack (graphAmbient ρ b c ⨯ graphAmbient ρ a b))}
  (i : (toSheafColours (schemePrestack (graphAmbient ρ b c ⨯ graphAmbient ρ a b)).deRham).obj K ≅
    (colourPullback (X := (schemePrestack (graphAmbient ρ b c ⨯ graphAmbient ρ a b)).deRham)
      (Y := (schemePrestack (graphAmbient ρ b c)).deRham) ((schemeDeRham k).map prod.fst)).obj
        ((toSheafColours _).obj ((graphCrystal ρ P E b c).obj M)) ⊗
      (colourPullback (X := (schemePrestack (graphAmbient ρ b c ⨯ graphAmbient ρ a b)).deRham)
        (Y := (schemePrestack (graphAmbient ρ a b)).deRham) ((schemeDeRham k).map prod.snd)).obj
          ((toSheafColours _).obj ((graphCrystal ρ P E a b).obj N)))

include hext i

/-- **The product of two crystals of lifts** is the crystal of the product of the lifts. -/
theorem isModuleCrystal_pair :
    IsModuleCrystal E (smoothProd (graphSmooth ρ b c) (graphSmooth ρ a b)) (pairLocus ρ a b c)
      (graphDegree ρ b c + graphDegree ρ a b)
      (externalDModule ((satakeLift ρ P b c).obj M) ((satakeLift ρ P a b).obj N)) K :=
  (isModuleCrystal_graphCrystal M).tensor hext (isModuleCrystal_graphCrystal N) i rfl rfl

/-- **No low maps** from the product of two crystals of lifts to the pullback of a third along the
composition of graphs. -/
theorem subsingleton_hom_pair [ConnectedSpace (PrimeSpectrum H)]
    (hG : HopfAlgebra.IsReductive k H) (hρ : IsSelfDual ρ)
    (hdec : ρ.IsSumOfIntersectionCohomologyAtLevels P) (hE : ∀ X, IsCrystalComparison X (E X))
    (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
        ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
    (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
      Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
        ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
          (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
    (hab : a ≤ b) (hbc : b ≤ c) (hM : windowModules ρ P b c M.obj)
    (hN : windowModules ρ P a b N.obj) {L : (ρ.IsSatakeModule P c).FullSubcategory}
    {K' : HoCrystals (schemePrestack (graphAmbient ρ b c ⨯ graphAmbient ρ a b))}
    (i' : (toSheafColours
        (schemePrestack (graphAmbient ρ b c ⨯ graphAmbient ρ a b)).deRham).obj K' ≅
      (colourPullback (X := (schemePrestack (graphAmbient ρ b c ⨯ graphAmbient ρ a b)).deRham)
        (Y := (schemePrestack (graphAmbient ρ a c)).deRham)
          ((schemeDeRham k).map (graphComp ρ a b c))).obj
            ((toSheafColours _).obj ((graphCrystal ρ P E a c).obj L))) (p : ℕ) (G)
    (hK : IsIteratedSuspension _ (p + 1) G K'.as.as) : Subsingleton (K ⟶ SSet.hoObj G) := by
  let : ∀ Z : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z)) :=
    fun _ => HasDerivedCategory.standard _
  let f : smoothProd (graphSmooth ρ b c) (graphSmooth ρ a b) ⟶ graphSmooth ρ a c :=
    ⟨graphComp ρ a b c⟩
  have : Smooth f.hom.left := smooth_graphComp ρ a b c
  have := smooth_graphAmbient ρ a c
  exact (isModuleCrystal_pair hext i).subsingleton_hom hE
    ((isModuleCrystal_graphCrystal L).pullback f (hloc _) (hpull f) i' rfl)
    (Z := graphAmbient ρ b c ⨯ graphAmbient ρ a b) rfl
    (B := transferPullback (graphComp ρ a b c) ((graphLift ρ a c).obj L.obj))
    (heq_of_eq (externalDModule_satakeLift_obj M N)) HEq.rfl
    (fun j hj g => hρ.eq_zero_of_windowModules hG hdec hab hbc hM hN
      (isHolonomicDModule_graphLift ρ (a := a) (b := c) (M := L.obj) L.property.1) (by
        unfold graphDegree at hj
        linarith) g) p G hK

end SatakeTheory.OneLabel

end
