import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.DualSystems
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GradedAdjunction
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.InvertibleDegrees
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.LocalTheorem
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitMaps
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitSections
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.UnitOrbit
import Canon.Lemmas.SatakeTheory.Existence.Assembly.Proofs.SatakeEquivalence
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SatakeMultiplication
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeSatake
import Canon.Lemmas.SatakeTheory.Unique.BigModules.LevelSemisimple

/-!
# Whittaker crystals are ! images

The Whittaker crystal of a dominant cocharacter is the exponential of the character on one orbit of
the affine Grassmannian and vanishes off it.  It is also the `!` image of the exponential: its maps
to other crystals are those of the exponential on the orbit.  For the orbit of `1` this holds since
no other orbit in its closure carries a Whittaker crystal.  The other Whittaker crystals are
convolutions of this one with objects of the Satake category, and these have duals.

See more: the paper of Frenkel, Gaitsgory and Vilonen on Whittaker patterns.

## Main results

* `SatakeTheory.MainEquivalence.exists_isUniversalArrowTo_whittaker`
-/

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap toFinal)
open DerivedCategory (singleFunctor)
open DerivedGeometry.Prestack (QCoh schemeDeRham structureSheaf underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open ClassicalLanglands (pushforwardDModule)
open Multiplicative (ofAdd)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

attribute [local instance high] ClassicalLanglands.containsZero_isQuasicoherentDModule
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory additiveColours
  monoidalPreadditive_colours additive_colourPullback

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : Pinning k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      SSet.hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  (hρ : IsSelfDual ρ)
  {hP : ∀ N M, ρ.IsSatakeModule P.toBorelTorus N M →
      ρ.IsSatakeModule P.toBorelTorus (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P.toBorelTorus E)
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  (hbrd : P.HasBasedRootDatum D.P b)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  (hLM : ∀ U V, HasUniversalProduct L U V) {A : Type u} [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)] (hA : IsReductive k A) {Pd : Pinning k A (Module.Dual ℤ X)}
  (hd : P.IsDual Pd) (S : FDComod.{u, u} k A ⥤ ρ.SatakeCategory P.toBorelTorus) [S.Monoidal]
  [S.Additive]
  (hS : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V, Simple V →
    Pd.IsHighestWeight V l → ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom
      (S.obj V))

include hH hE hloc hpull hE₀ hρ hLE hroot hev htor hpos hlpos hLM hA hd hS hbrd in
/-- Whittaker crystals are `!` images, over the data of the Satake category. -/
theorem IsWhittakerCrystal.exists_isUniversalArrowTo
    [MonoidalPreadditive (ρ.SatakeCategory P.toBorelTorus)]
    [MonoidalLinear k (ρ.SatakeCategory P.toBorelTorus)]
    [∀ U V : ρ.SatakeCategory P.toBorelTorus, Module.Finite k (U ⟶ V)]
    (M : LoopMultiplication (PullbackComp.sheaves k) (satakeCrystal L ⋙ toSheafColours _))
    (hu : IsUnitCrystal ρ 0 1 ((satakeCrystal L).obj (𝟙_ (ρ.SatakeCategory P.toBorelTorus))))
    {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he₀ : IsExponentialCrystal e₀)
    {κ : X →+ ℤ} (hκ : P.IsDominant κ) {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e₀)) κ W) :
    ∃ η : orbitExponential D b ((toSheafColours _).obj (hoObj e₀)) κ ⟶
        (colourPullback (deRhamMap (orbitPoint D b b.height κ))).obj W,
      (colourPullback (deRhamMap (orbitPoint D b b.height κ))).IsUniversalArrowTo η := by
  have := hH.1
  have he := isCharacterSheaf he₀
  obtain ⟨e', he', hee'⟩ := he.exists_inverse
  obtain ⟨W₀, hW₀⟩ := exists_isWhittakerCrystal hH R hroot hev htor hlpos
    ((toSheafColours _).obj (hoObj e₀)) 0
  obtain ⟨W', hW'⟩ := exists_isWhittakerCrystal hH R hroot hev htor hlpos e' 0
  obtain ⟨η₀, hη₀⟩ := hW₀.exists_isUniversalArrowTo_zero hH R hroot hev htor hpos hlpos he₀
  obtain ⟨κ', V, V', _, hV', hκ', hV, hc⟩ :=
    exists_exactPairing_system hH hev htor hA hd S hS (ρ := ρ) (D := D) hκ
  obtain ⟨Φ, hΦ⟩ := exists_isConvolution hH L V 1
  obtain ⟨Φ', hΦ'⟩ := exists_isConvolution hH L V' 1
  obtain ⟨Ψ, hΨ⟩ := exists_isConvolution hH L V' 0
  obtain ⟨F, hF⟩ := exists_hasKernel (𝟙 (framedChains k H 1).deRham)
    (isUniversallyLeftAdjointable_toFinal hH) W'
  obtain ⟨F', hF'⟩ := exists_hasKernel (𝟙 (framedChains k H 1).deRham)
    (isUniversallyLeftAdjointable_toFinal hH) (Ψ.obj W')
  obtain ⟨i⟩ := nonempty_transpose_iso hH hΦ' hΨ hF hF'
  obtain ⟨N, hN, ⟨j⟩⟩ := nonempty_convolution_iso hH hE hloc hpull hE₀ hρ hLE R hroot hev htor hpos
    hlpos hbrd hLM hA hd S hS he₀ hW₀ hκ hW hκ' hV hc hΦ
  obtain ⟨N', ⟨l⟩⟩ := hN.exists_inverse
  have hz := zeroColours_convolution hH hE hloc hpull hE₀ hρ hLE R hroot hev htor hpos hlpos hbrd
    hLM hA hd S hS he₀ he' hee' hW' hκ hV' hΨ
  let q := colourPullback (deRhamMap (framedChains k H 1).toFinal)
  let p := colourPullback (deRhamMap (orbitPoint D b b.height κ))
  let l' : q.obj N ⊗ q.obj N' ≅ 𝟙_ _ :=
    Functor.Monoidal.μIso q N N' ≪≫ q.mapIso l ≪≫ (Functor.Monoidal.εIso q).symm
  have := Functor.RepresentableBy.isEquivalence_tensorRight_of_iso l' (β_ _ _ ≪≫ l')
  obtain ⟨ψ⟩ := hW.nonempty_iso
  have key (T) := bijective_colourPullback_orbitPoint hH R hroot hev htor hlpos hW.zeroColours
    (T := T) fun K hK => by
      let K' := K ⊗ q.obj N
      have h₁ : IsZero (F.obj (Φ'.obj K')) := by
        refine IsZero.of_iso (hF'.isZero_obj ?_) (i.app _)
        rw [colourPullback_id_obj]
        have hK' : OneLabel.zeroColours (Kashiwara.avoiding _
            {Q | ∃ z, Nonempty ((orbitPoint D b b.height κ).obj z ⟶ Q)}) (K' ⊗ Ψ.obj W') :=
          zeroColours_tensor_right mem_avoiding_of_hom hz _
        refine (IsZero.iff_id_eq_zero _).2 (((isEquivalenceOnto_orbitPoint_base hH R hroot hev htor
          hlpos κ).bijective hK' hK').1 (IsZero.eq_of_src ?_ _ _))
        exact ((tensorRight (p.obj (Ψ.obj W'))).map_isZero (((tensorRight (p.obj
          (q.obj N))).map_isZero hK).of_iso (Functor.Monoidal.μIso p K (q.obj N)).symm)).of_iso
            (Functor.Monoidal.μIso p K' (Ψ.obj W')).symm
      have h₂ : Subsingleton (W₀ ⟶ Φ'.obj K') :=
        have := subsingleton_hom_of_isZero_pairing hH R hroot hev htor hlpos hee' hW' hF h₁
        (hη₀ _).1.subsingleton
      have h₃ := subsingleton_hom_of_exactPairing hH hE hLE hLM M hu hΦ hΦ' h₂
      exact ⟨fun f g => (tensorRight (q.obj N)).map_injective
        ((cancel_epi j.hom).1 (h₃.elim _ _))⟩
  exact ⟨ψ.inv, fun T => (ψ.homFromEquiv.comp_bijective _).2 (key T)⟩

/-- **Whittaker crystals are ! images** of the exponentials on their orbits. -/
theorem exists_isUniversalArrowTo_whittaker {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : Pinning k H X} {ι : Type u}
    [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
    (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hbrd : P.HasBasedRootDatum D.P b) [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {A : Type u} [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
    (hA : IsReductive k A) {Pd : Pinning k A (Module.Dual ℤ X)} (hd : P.IsDual Pd)
    {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he₀ : IsExponentialCrystal e₀)
    {κ : X →+ ℤ} (hκ : P.IsDominant κ) {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e₀)) κ W) :
    ∃ η : orbitExponential D b ((toSheafColours _).obj (hoObj e₀)) κ ⟶
        (colourPullback (deRhamMap (orbitPoint D b b.height κ))).obj W,
      (colourPullback (deRhamMap (orbitPoint D b b.height κ))).IsUniversalArrowTo η := by
  have := hH.1
  have hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i} := by
    obtain ⟨b', hb', hR'⟩ := R.exists_hasBasedRootDatum (P := P.toBorelTorus)
    have hs : b'.support = b.support := Finset.coe_injective
      (D.P.root.injective.image_injective (hR'.image_support.trans hbrd.image_support.symm))
    obtain rfl : b' = b := by cases b; cases b'; cases hs; rfl
    exact R.positiveRoots_eq hb'
  have (Y : (smoothSeparatedFiniteType k).FullSubcategory) :
    HasDerivedCategory.{u + 1} (DModule Y.obj) := HasDerivedCategory.standard _
  obtain ⟨ρ, hρ, hss, _, C, _, _, _, _, ⟨_, _⟩, hM, ⟨ψ, psi, hψ, he, hn, ha, hpsi⟩,
    hI⟩ := exists_satakeEquivalence hH hA hd
  have hdec := isSumOfIntersectionCohomologyAtLevels hH P.toBorelTorus ρ hss
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{u + 1} k
  obtain ⟨L, hLE⟩ := exists_latticeCrystals hH hdec hE hloc hpull
  obtain ⟨m⟩ := nonempty_satakeMultiplication hH hρ hdec hE hloc hpull hEc hext hLE hA C hψ he hn ha
    hpsi
  have hC : IsDeltaAtBasePoint ρ P.toBorelTorus (C.obj (𝟙_ _)) :=
    isDeltaAtBasePoint_of_isIntersectionCohomologySystem hH
      (hI 0 _ (FDComod.simple_of_finrank_eq_one _ FDComod.finrank_tensorUnit)
        (isHighestWeight_zero FDComod.finrank_tensorUnit fun _ => rfl))
  have hN := isUnitCrystal_toCrystals hE₀ hH L hLE hC (I := Fin 2) 0 1
  let ε := (satakeCrystal L).mapIso (Functor.Monoidal.εIso C)
  have hu : IsUnitCrystal ρ 0 1 ((satakeCrystal L).obj (𝟙_ (ρ.SatakeCategory P.toBorelTorus))) :=
    ⟨mem_zeroCrystals_iff.2 ((mem_zeroCrystals_iff.1 hN.supportedAt).of_iso ε.symm), fun G hG =>
      (hN.nonempty_iso G hG).map ((crystalPullback G).mapIso ε ≪≫ ·)⟩
  have : C.asEquivalence.functor.Additive := ‹C.Additive›
  have : C.asEquivalence.functor.Linear k := ‹C.Linear k›
  have : TensorCat.IsLocallyFinite k (FDComod.{u, u} k A) :=
    { abelian := ⟨inferInstance, rfl⟩
      finite_hom := fun M N => inferInstanceAs (Module.Finite k (FDComod.homSubmodule M N))
      hasFiniteLength := FDComod.hasFiniteLength }
  have := TensorCat.IsLocallyFinite.of_equivalence k C.asEquivalence
  have (U V : ρ.SatakeCategory P.toBorelTorus) : Module.Finite k (U ⟶ V) :=
    TensorCat.IsLocallyFinite.finite_hom U V
  exact hW.exists_isUniversalArrowTo hH hE hloc hpull hE₀ hρ hLE R hroot hev htor hpos hlpos hbrd
    (hasUniversalProduct hH hE hloc hpull hext.takesExternalProducts hρ hLE hM
      (MatrixRealisation.isSumOfIntersectionCohomology_of_level hH P.toBorelTorus ρ hdec)) hA hd C
    (fun l _ V _ h => hI l V ‹_› h) m hu he₀ hκ

end SatakeTheory.MainEquivalence

end
