import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelCodimension
import Canon.Lemmas.SatakeTheory.Unique.Lines.Proofs.CurvePoints
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.RightAdjoint
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.CrystalsIn
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.JetPoints
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.ModuleTwists
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenChains

/-!
# Products of crystals on chains with D-modules over an open of the curve

Over an affine open of the curve with a coordinate, a crystal on the chains of one step has products
with the D-modules on the open.  At the windows of the levels these are the crystals of external
products with the intersection cohomology of a weight, when the crystal has the windows of this
weight.

## Main definitions and results

* `SatakeTheory.OpenWindow.openLabel`: the point of a chain over the open, with
  `SatakeTheory.OpenWindow.curveIn_eq`.
* `SatakeTheory.OpenWindow.IsPerverseIn`: half-twisted perverse crystals over the open.
* `SatakeTheory.OpenWindow.HasWeightWindows`: crystals with the windows of a weight.
* `SatakeTheory.OpenWindow.openTwists`: the products.
* `SatakeTheory.OpenWindow.HasWeightWindows.nonempty_openTwists_iso`: at the windows.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsSpectral
  DerivedGeometry LanglandsTheory SSet InfinityCat
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (ofFunctorMap deRhamMap restrictPointsι)
open DerivedGeometry.Prestack (pullbackClass sheafClass)
open LanglandsStatement.FactorisationOperation (identity)
open LanglandsTheory.CrystalPoint (schemePrestack openDeRham smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory.OneLabel SatakeTheory.LocalHecke

namespace SatakeTheory.OpenWindow

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

/-- Pullback of crystals along three maps. -/
theorem hoPullback_comp_comp_obj {k : Type u} [Field k] [CharZero k] {A B C D : ClassicalPrestack k}
    (a : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (b : B.toBasedCategory ⥤ᵇ C.toBasedCategory)
    (c : C.toBasedCategory ⥤ᵇ D.toBasedCategory) (J : HoCrystals D) :
    (hoPullback (a.comp (b.comp c))).obj J =
      (hoPullback a).obj ((hoPullback b).obj ((hoPullback c).obj J)) :=
  (CategoryTheory.Functor.congr_obj (LanglandsTheory.hoPullback_comp a (b.comp c)) J).symm.trans
    (congrArg (hoPullback a).obj
      (CategoryTheory.Functor.congr_obj (LanglandsTheory.hoPullback_comp b c) J).symm)

section Label

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X))) (V : X.left.Opens)

/-- The point of a chain over the open. -/
def openLabel : (chainsIn hL V).toBasedCategory ⥤ᵇ
    (schemePrestack (openCurve V)).toBasedCategory :=
  ClassicalPrestack.toFunctor (F := (Scheme.schemePoints (.of k)).obj (openCurve V))
    (fun a => liftOpen (u := LocalHecke.labelPoint hL (0 : Fin 1) a.obj) (a.property _))
    fun φ => (map_liftOpen_eq_iff _ _ _).2 (by exact labelPoint_map hL _ φ.hom)

/-- The map to the curve. -/
theorem openLabel_comp : deRhamMap (openLabel hL V) ≫ openDeRham V =
    deRhamMap (chainsInι hL V) ≫ deRhamMap (stepPoint hL) := by
  have e : (openLabel hL V).comp (ofFunctorMap ((Scheme.schemePoints (.of k)).map (openι V))) =
      (chainsInι hL V).comp (stepPoint hL) :=
    @DerivedFoundations.basedFunctor_ext _ _ _ _
      (inferInstanceAs (CategoryOfElements.π _).Faithful) _ _ fun a =>
        congrArg (Sigma.mk _) (liftOpen_comp (a.property _))
  have e₁ : deRhamMap (openLabel hL V) ≫ deRhamMap (ofFunctorMap
      ((Scheme.schemePoints (.of k)).map (openι V))) = deRhamMap ((openLabel hL V).comp
        (ofFunctorMap ((Scheme.schemePoints (.of k)).map (openι V)))) := rfl
  have e₂ : deRhamMap ((chainsInι hL V).comp (stepPoint hL)) =
    deRhamMap (chainsInι hL V) ≫ deRhamMap (stepPoint hL) := rfl
  exact e₁.trans ((congrArg deRhamMap e).trans e₂)

/-- The map to the open is that of the points of the chains. -/
theorem curveIn_eq [CharZero k] {V : X.left.Opens} (hV : IsAffineOpen V) :
    curveIn hL V = deRhamMap (openLabel hL V) := by
  have hm : Mono (openDeRham V) :=
    Functor.mono_of_mono_map (ObjectProperty.ι _ ⋙ Over.forget _)
      (isAffineMorphism_openDeRham (V := V) hV).2.2
  exact (cancel_mono (openDeRham V)).1 ((curveIn_comp hL V).trans (openLabel_comp hL V).symm)

end Label

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)

/-- The points of the charted points at a window. -/
theorem toPoints_comp_openLabel (N : ℕ) :
    (openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints.comp
        ((openChains hL hH 𝒜 F).comp (openLabel hL V)) =
      (openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme.comp
        (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.fst : openAmbient V σ N ⟶ openCurve V))) := by
  refine @DerivedFoundations.basedFunctor_ext _ _ _ _
    (inferInstanceAs (CategoryOfElements.π _).Faithful) _ _ fun a => ?_
  refine congrArg (Sigma.mk _) ?_
  have hA := a.1.obj.obj.property
  refine Eq.trans (eq_of_comp_openCurveι ?_) (prod.lift_fst (liftOpen
    hA.isDiscIn.le_preimage_point) _).symm
  exact (liftOpen_comp _).trans ((hA.eq_point _).trans (liftOpen_comp _).symm)

/-- Pullback to a window through the charted points. -/
theorem hoPullback_windowChains_obj (N : ℕ)
    (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))) :
    (hoPullback (windowChains hV hs hH 𝒜 F T hL hσ N)).obj J =
      (hoPullback (openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints).obj
        ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj J)) :=
  hoPullback_comp_comp_obj (openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints (openChains hL hH 𝒜 F)
    (chainsInι hL V) J

variable (V) in
/-- **Half-twisted perverse crystals over an open**: on the charted points over the open the changes
of signs negate the crystal, and its shift by `-1` is perverse. -/
structure IsPerverseIn (B : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))) : Prop where
  /-- The signs. -/
  negated : negatedCrystals ((chartedOpen V 𝒜 F hH).hoCentre
    (restrictCentre (isChartedIn.map hH) (openSign H V)))
      ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj B))
  /-- The bound at charts. -/
  hasChartBound : HasChartBound (chartedOpen V 𝒜 F hH) 1
    ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj B)).as.as
  /-- There are no maps to crystals with the next bound. -/
  subsingleton_hom (K) (hK : HasChartBound (chartedOpen V 𝒜 F hH) 0 K) : Subsingleton
    ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj B) ⟶ hoObj K)

/-- The open as a smooth scheme. -/
@[reducible] def openSmooth : (smoothSeparatedFiniteType k).FullSubcategory :=
  ⟨openCurve V, smoothSeparatedFiniteType_openCurve V hV⟩

variable [∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule X.obj)]
  (E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj))

/-- **Crystals with the windows of a weight**: at the windows over the open the crystal is that of
the intersection cohomology of the weight, and it vanishes off the levels of the weight. -/
structure HasWeightWindows (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0))))
    (l : Λ →+ ℤ) : Prop where
  /-- The windows. -/
  nonempty_iso {N : ℕ} {I : DModule (ambientSmooth σ N).obj}
    (hI : σ.IsIntersectionCohomology T N l I.obj) :
    Nonempty ((hoPullback (windowChains hV hs hH 𝒜 F T hL hσ N)).obj J ≅
      (hoPullback (openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme).obj
        ((hoPullback (ofFunctorMap ((Scheme.schemePoints (.of k)).map
          (prod.snd : openAmbient V σ N ⟶ _)))).obj ((E (ambientSmooth σ N)).obj
            ((DerivedCategory.singleFunctor _ (levelDegree σ N)).obj I))))
  /-- The support. -/
  mem_zeroCrystals {N : ℕ} (hl : σ.IsBounded N (T.loopPoint l)) :
    ((hoPullback (openChains hL hH 𝒜 F)).obj ((hoPullback (chainsInι hL V)).obj J)).as.as ∈
      LanglandsTheory.Kashiwara.zeroCrystals _ (openSchemeWindow hV hs hH 𝒜 F T hσ N).off

variable {hV hs hH 𝒜 F hL T hσ E}

variable (hV hH 𝒜 F E) in
/-- The products of a crystal with the D-modules on the open, on the charted points. -/
@[reducible] def openTwists (J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))) :
    DModule (openSmooth hV).obj ⥤ HoCrystals (chartedOpen V 𝒜 F hH) :=
  moduleTwists (X := openSmooth hV) E
    (deRhamMap ((openChains hL hH 𝒜 F).comp (openLabel hL V)))
    (sheafClass ((hoPullback (openChains hL hH 𝒜 F)).obj
      ((hoPullback (chainsInι hL V)).obj J)).as.as) 0

variable {J : HoCrystals (localFibre hL (identity (heckeColour.{u} 0)))} {l : Λ →+ ℤ}

/-- **The products at the windows** are external products with the intersection cohomology. -/
theorem HasWeightWindows.nonempty_openTwists_iso
    (h : HasWeightWindows hV hs hH 𝒜 F hL T hσ E J l) (hext : TakesExternalFunctors E)
    {N : ℕ} {I : DModule (ambientSmooth σ N).obj}
    (hI : σ.IsIntersectionCohomology T N l I.obj) :
    Nonempty (openTwists hV hH 𝒜 F E J ⋙
        hoPullback (openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints ≅
      externalRight I ⋙ DerivedCategory.singleFunctor _ ((openDim σ N : ℤ) - 1) ⋙
        E (openAmbientSmooth V σ N hV) ⋙
          hoPullback (openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme) := by
  have hd : (openDim σ N : ℤ) - 1 = 0 + levelDegree σ N := by
    rw [openDim, levelDegree, Finset.mul_sum]
    simp [mul_pow]
  rw [hd]
  refine nonempty_moduleTwists_hoPullback_iso (X := openSmooth hV) (Y := ambientSmooth σ N) hext
    (q := (openSchemeWindow hV hs hH 𝒜 F T hσ N).toPoints)
    (p := (openSchemeWindow hV hs hH 𝒜 F T hσ N).toScheme)
    (toPoints_comp_openLabel hV hs hH 𝒜 F hL T hσ N) ?_
  exact hoPullback_windowChains_obj hV hs hH 𝒜 F hL T hσ N J ▸ h.nonempty_iso hI

end SatakeTheory.OpenWindow
