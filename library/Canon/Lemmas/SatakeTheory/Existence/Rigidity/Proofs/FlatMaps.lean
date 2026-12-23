import Canon.Lemmas.LanglandsTheory.CurveLine.CrystalPointMap
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushCounit
import Canon.Lemmas.LanglandsSatake.Fibre.LowestFactor
import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.AffineSpaceCrystalsPoints
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.FlatSections
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.UnitComparison

/-!
# Crystals supported in the zeros of a coordinate have no flat sections

On the spectrum of a smooth algebra over a field of characteristic zero let `D` be a derivation and
`τ` a function with `D τ = 1`.  A crystal without homology in positive degrees that vanishes where
`τ` is invertible has no map from the structure sheaf but zero: such a map is one of D-modules from
the functions to the cohomology in degree zero.

## Main results

* `SatakeTheory.subsingleton_hom_structureSheaf_of_isZero`
-/

universe u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsTheory LanglandsTheory.CrystalPoint
open DerivedGeometry.ReductionPoint (schemeDeRhamPrestackMap)
open DerivedGeometry.DifferentialOperatorSheafTests (specOver)
open LanglandsStatement (schemeDeRham)

attribute [local instance 10000] instHasWeakSheafifyOfHasSheafify

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- The pullback of a sheaf is zero. -/
def IsZeroAlong {Y Z : Prestack k} (φ : Y ⟶ Z) (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌) : Prop :=
  IsZero (hoObj ((underlyingPullback φ).app _ F))

/-- Where the pullback of a sheaf is zero, so are its values at the images of dg points. -/
theorem IsZeroAlong.homologyVanishes {Y Z : Prestack k} {φ : Y ⟶ Z}
    {F : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (h : IsZeroAlong φ F)
    {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {z : (dgPoints Z : SSet.{u + 1}) _⦋0⦌}
    (hz : (dgPointsMap φ).app _ y = z) (n : ℤ) :
    ∀ a, ((valueTuple Z F z).obj a).toDGModule.HomologyVanishes n := by
  subst hz
  have := quasicategory_dgAlgebra k
  rw [← valueTuple_pullback]
  exact (isZero_hoObj_iff_forall_homologyVanishes (isStableCategory_qcoh _)
    (qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
      exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
      exists_adjunction_baseChange _).2.2 _).1 h y n

/-- The points of the reduction of a scheme are natural in the scheme. -/
theorem mapPoints_ofReductionPoint {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)
    (c : ReductionPoint Y) :
    (mapPoints (ClassicalPrestack.ofFunctorMap
      ((Scheme.schemePoints (CommRingCat.of k)).map f))).obj ((ofReductionPoint Y).obj c) =
        (ofReductionPoint X).obj ((ReductionPoint.map f).obj c) := by
  have key {W : ClassicalPrestack k} {A : CommAlgCat.{u} k} {x y : W.obj} (h : x = y) (hx hy) :
      (⟨A, x, hx⟩ : CrystalPoint W) = ⟨A, y, hy⟩ := by subst h; rfl
  exact key (Functor.congr_obj (ReductionPoint.map_toSchemePoint f) c).symm _ _

/-- A crystal that is zero on an open part has no homology at the charts there. -/
theorem vanishesOn_of_isZero {X Y : Over (Spec (CommRingCat.of k))} (f : Y ⟶ X)
    [IsOpenImmersion f.left] {F : (QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : IsZero (hoObj ((underlyingPullback (schemeDeRhamPrestackMap f)).app _ F)))
    {U : X.left.Opens} (hU : (U : Set X.left) ⊆ Set.range f.left) : VanishesOn U F := by
  rintro ⟨R, q⟩ _ _ hc n
  let C := (algSpec (CommRingCat.of k)).obj (op ((CommAlgCat.nilradicalReduction k).obj R.obj))
  let p : C ⟶ X := q
  let p' : C ⟶ Y := Over.homMk (IsOpenImmersion.lift f.left p.left (hc.trans hU)) (by
    rw [← Over.w f, IsOpenImmersion.lift_fac_assoc, Over.w])
  have hp : (ReductionPoint.map f).obj ⟨R, p'⟩ = ⟨R, q⟩ := congrArg (Sigma.mk R)
    (show p' ≫ f = p from Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _))
  let J := ClassicalPrestack.ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map f)
  have h' : IsZeroAlong (schemeDeRhamPrestackMap f) F := h
  exact IsZeroAlong.homologyVanishes (φ := ClassicalPrestack.deRhamMap J) h' ((dgPoint_mapPoints J
    _).trans (congrArg dgPoint ((mapPoints_ofReductionPoint f _).trans
      (congrArg (ofReductionPoint X).obj hp)))) n

/-- **Crystals supported in the zeros of a coordinate have no flat sections.** -/
theorem subsingleton_hom_structureSheaf_of_isZero (B : CommAlgCat.{u} k) [Algebra.Smooth k B]
    (D : Derivation k B B) (τ : B) (hD : D τ = 1)
    (G : (Prestack.QCoh (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op B))) :
      SSet.{u + 1}) _⦋0⦌)
    (hG : ∀ n : ℤ, 0 < n → ChartsVanish (X := (algSpec (CommRingCat.of k)).obj (op B)) G n)
    (hτ : IsZero (hoObj ((Prestack.underlyingPullback (schemeDeRhamPrestackMap
      ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
        (IsScalarTower.toAlgHom k B (Localization.Away τ))).op))).app _ G))) :
    Subsingleton (hoObj (Prestack.structureSheaf
      (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op B)))) ⟶ hoObj G) := by
  let φ : CommRingCat.of k ⟶ CommRingCat.of B := CommRingCat.ofHom (algebraMap k B)
  let X : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨(algSpec (CommRingCat.of k)).obj (op B),
      HasRingHomProperty.Spec_iff.2 (RingHom.smooth_algebraMap.2 ‹_›),
      inferInstanceAs (IsSeparated (Spec.map φ)), inferInstanceAs (QuasiCompact (Spec.map φ))⟩
  let := HasDerivedCategory.standard (DModule X.obj)
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_isCrystalComparison_unit X
  have := hE.isEquivalence
  let M := E.objPreimage (hoObj G)
  let j : E.obj M ≅ hoObj G := E.objObjPreimageIso (hoObj G)
  have hM : M.IsGE 0 := (DerivedCategory.isGE_iff _ _).2 fun i hi => by
    have h := (hE.chartsVanish_iff j (-i)).1 (hG _ (by omega))
    rwa [neg_neg] at h
  let i : Spec (CommRingCat.of (Localization.Away τ)) ⟶ Spec (CommRingCat.of B) :=
    Spec.map (CommRingCat.ofHom (algebraMap B (Localization.Away τ)))
  have : IsOpenImmersion ((algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k B (Localization.Away τ))).op).left :=
    inferInstanceAs (IsOpenImmersion i)
  have hU := (hE.vanishesOn_iff j (PrimeSpectrum.basicOpen τ)).1 (vanishesOn_of_isZero _ hτ
    (PrimeSpectrum.localization_away_comap_range (Localization.Away τ) τ).ge) 0
  let N := (DerivedCategory.homologyFunctor (DModule X.obj) 0).obj M
  have hN := ModuleCat.subsingleton_of_isZero
    (hU _ (IsAffineOpen.Spec_basicOpen (R := CommRingCat.of B) τ) le_rfl)
  have key : ∀ (S : Over (Spec (CommRingCat.of k))) (U : S.left.Opens),
      (⟨S, U⟩ : Σ S : Over (Spec (CommRingCat.of k)), S.left.Opens) =
        ⟨specOver k B, PrimeSpectrum.basicOpen τ⟩ → ∀ N : DModule S,
      Subsingleton (N.obj.val.obj (op U)) → ∀ g : DModule.structureSheaf S ⟶ N, g = 0 := by
    rintro _ _ ⟨⟩ N hN g
    exact eq_zero_of_subsingleton_basicOpen D hD hN g
  have h₀ (f : (DerivedCategory.singleFunctor (DModule X.obj) 0).obj
      (DModule.structureSheaf X.obj) ⟶ M) : f = 0 :=
    LanglandsSatake.eq_zero_of_forall_homology (A := DModule X.obj) (key X.obj _ rfl N hN) f
  have : Subsingleton ((DerivedCategory.singleFunctor (DModule X.obj) 0).obj
      (DModule.structureSheaf X.obj) ⟶ M) := ⟨fun f g => (h₀ f).trans (h₀ g).symm⟩
  exact ((e.homCongr j).symm.trans
    (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm).subsingleton

end SatakeTheory

end
