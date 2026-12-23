import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.SupportPush
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorHolonomic
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutLocalisation
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutRestriction
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutVanishing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.LocalisationStalk
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Level.Spreading

/-!
# The cut of a module is the direct image of its fibre

Let `0 ⟶ K ⟶ G ⟶ C ⟶ 0` be short exact with `C` vanishing off the image of a closed immersion `i`
and `G` receiving no classes from such modules. If `i^! K` is a module `N` in degree one, `C` is
`i_* N`. For `K ⟶ K[1/s]` at the zeros of a function `s` this identifies the target of the cut
class of `K` with the direct image of the fibre.

## Main results

* `LanglandsSatake.nonempty_iso_pushforward_of_shortExact`
* `LanglandsSatake.nonempty_cutTarget_iso_pushforward`
-/

universe w w' u

open CategoryTheory Limits Pretriangulated AlgebraicGeometry DerivedGeometry TopologicalSpace
  DerivedCategory Abelian ClassicalLanglands SatakePackage.ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison

noncomputable section

namespace SatakePackage.LanglandsSatake

open SatakePackage

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P) {T₀ T : SmoothVariety k} (i : T₀ ⟶ T)
  [IsClosedImmersion (toSchemeHom i)] {U : T.obj.left.Opens} (hi : toSchemeHom i ⁻¹ᵁ U = ⊥)
  (hcov : ∀ x : point ⟶ T, pointImage x ∉ U → ∃ x', x' ≫ i = x)
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))]

include I hi hcov in
/-- **The quotient of a localisation is the direct image of the fibre.** -/
theorem nonempty_iso_pushforward_of_shortExact
    {A : ShortComplex (SheafOfModules.{u} (differentialOperatorSheaf T.obj))} (hA : A.ShortExact)
    (h₁ : IsHolonomicDModule A.X₁) (h₂ : IsHolonomicDModule A.X₂) (h₃ : IsHolonomicDModule A.X₃)
    (hU : IsZeroOn A.X₃ U)
    (hE : ∀ C, IsHolonomicDModule C → IsZeroOn C U → ∀ n, Subsingleton (Ext C A.X₂ n))
    (e : (shriekPullback i.hom).obj ((singleFunctor _ 0).obj A.X₁) ≅
      (singleFunctor _ (1 : ℤ)).obj N) :
    Nonempty (A.X₃ ≅ (pushforwardDModule i.hom).obj N) := by
  have := T₀.property.1
  have := T.property.1
  have : IsClosedImmersion i.hom.left := ‹IsClosedImmersion (toSchemeHom i)›
  let O := I.operations
  obtain ⟨δ, hD, -⟩ := exists_singleTriangle (holonomicComplexes T.obj) hA
    (holonomicComplexes_single _ h₁) (holonomicComplexes_single _ h₂)
    (holonomicComplexes_single _ h₃)
  let K₀ : Hol.{w} T := ⟨_, holonomicComplexes_single _ h₁⟩
  let C₀ : Hol.{w} T := ⟨_, holonomicComplexes_single _ h₃⟩
  have hC : O.vanishesOn T U C₀ :=
    (vanishesOn_single_iff I U C₀ h₃.isQuasicoherent (Iso.refl _)).2 hU
  have hS := isSupportPart_of_distTriang O _ (inv_rot_of_distTriang _ hD)
    (vanishesOn_shift O hC (-1)) (comesFrom_single I h₂ hE)
  have hc := isSupportPart_counit O i hi hcov (fun M hM =>
    IsZero.of_full_of_faithful_of_isZero (holonomicComplexes T.obj).ι M
      (isZero_of_shriekPullback_at_points M.property fun x =>
        (holonomicComplexes (point (k := k)).obj).ι.map_isZero
          (X := (O.pull x).obj M) (hM x))) K₀
  let ι := (holonomicComplexes T.obj).ι
  let eC : ((singleFunctor _ 0).obj A.X₃)⟦(-1 : ℤ)⟧ ≅
      (directImage i.hom).obj ((shriekPullback i.hom).obj ((singleFunctor _ 0).obj A.X₁)) :=
    ((ι.commShiftIso (-1 : ℤ)).app C₀).symm ≪≫
      ι.mapIso (hS.iso hc ≪≫ (O.bangIsoPush_of_isClosedImmersion i).some.app _)
  let eN : (singleFunctor _ (1 : ℤ)).obj N ≅ ((singleFunctor _ 0).obj N)⟦(-1 : ℤ)⟧ :=
    (((singleFunctors _).shiftIso (-1) 1 0 (by omega)).app N).symm
  obtain ⟨eP⟩ := nonempty_directImage_singleObj_iso i.hom N
  let eD : ((singleFunctor _ 0).obj A.X₃)⟦(-1 : ℤ)⟧ ≅
      ((singleFunctor _ 0).obj ((pushforwardDModule i.hom).obj N))⟦(-1 : ℤ)⟧ :=
    eC ≪≫ (directImage i.hom).mapIso (e ≪≫ eN) ≪≫
      ((directImage i.hom).commShiftIso (-1 : ℤ)).app _ ≪≫ (shiftFunctor _ (-1 : ℤ)).mapIso eP
  exact ⟨(singleFunctor _ 0).preimageIso ((shiftFunctor _ (-1 : ℤ)).preimageIso eD)⟩

attribute [local instance] stalkFunctionModule

omit [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
/-- A module killed by localisation at `s` vanishes where `s` is invertible. -/
theorem isZeroOn_basicOpen_of_isZero_localisation {X : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] (s : Γ(X.left, ⊤)) {C : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (h : IsZero ((localisation s).obj C)) : IsZeroOn C (X.left.basicOpen s) := by
  refine isZeroOn_of_subsingleton_stalk C fun x hx => ?_
  refine (show Subsingleton (StalkModule X C x) from subsingleton_of_forall_eq 0 fun m => ?_)
  obtain ⟨n, hn⟩ := (isZero_localisation_obj_iff s).1 h x m
  exact ((((Scheme.mem_basicOpen X.left s x trivial).1 hx).pow n).smul_eq_zero).1 hn

omit [IsAlgClosed k] [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{w'} (SheafOfModules.{u} (differentialOperatorSheaf T.obj))] in
/-- The localisation and the cut of a holonomic module are holonomic. -/
theorem isHolonomicDModule_localisation_cutTarget (s : Γ(T.obj.left, ⊤))
    {K : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hK : IsHolonomicDModule K) :
    letI := T.property.1
    IsHolonomicDModule ((localisation s).obj K) ∧ IsHolonomicDModule ((cutTarget s).obj K) := by
  have := T.property.1
  have := T.property.2.1
  have := T.property.2.2
  have hF : IsHolonomicDModule (localFunctions s) :=
    isHolonomicDModule_extendFromOpen _ isHolonomicDModule_structureModule
  exact ⟨isHolonomicDModule_tensor K _ hK hF, isHolonomicDModule_tensor K _ hK
    (isHolonomicDModule_cokernel _ isHolonomicDModule_structureModule hF)⟩

include I in
/-- **The cut of `K` at the zeros of `s` is the direct image of the fibre.** -/
theorem nonempty_cutTarget_iso_pushforward (s : Γ(T.obj.left, ⊤))
    (hs : toSchemeHom i ⁻¹ᵁ T.obj.left.basicOpen s = ⊥)
    (hscov : ∀ x : point ⟶ T, pointImage x ∉ T.obj.left.basicOpen s → ∃ x', x' ≫ i = x)
    {K : SheafOfModules.{u} (differentialOperatorSheaf T.obj)} (hK : IsHolonomicDModule K)
    [letI := T.property.1; Mono ((localisationUnit s).app K)]
    (e : (shriekPullback i.hom).obj ((singleFunctor _ 0).obj K) ≅
      (singleFunctor _ (1 : ℤ)).obj N) :
    letI := T.property.1
    Nonempty ((cutTarget s).obj K ≅ (pushforwardDModule i.hom).obj N) := by
  have := T.property.1
  obtain ⟨hG, hC⟩ := isHolonomicDModule_localisation_cutTarget s hK
  have := isIso_localisationUnit_localisation (K := K) s
  have := enoughInjectives_differentialOperatorSheaf T.obj
  have hE : ∀ C, IsHolonomicDModule C → IsZeroOn C (T.obj.left.basicOpen s) → ∀ n,
      Subsingleton (Ext C ((localisation s).obj K) n) := fun C hC' hU _ =>
    subsingleton_of_forall_eq 0 fun x => ext_eq_zero_of_isZero_obj
      (localisationUnit s) (isZero_localisation_of_isZeroOn s hC'.isQuasicoherent hU) x
  exact nonempty_iso_pushforward_of_shortExact I i hs hscov (shortExact_cutSequence (K := K) s) hK
    hG hC (isZeroOn_basicOpen_of_isZero_localisation s (isZero_localisation_cutTarget (K := K) s))
    hE e

end SatakePackage.LanglandsSatake

end
