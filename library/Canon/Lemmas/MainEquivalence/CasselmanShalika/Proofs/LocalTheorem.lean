import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ConvolutionSupport
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.EquivariantSupport

/-!
# The geometric Casselman-Shalika formula

Let `W` be the Whittaker crystal of `1` on the affine Grassmannian.  Its convolution with the object
of the Satake category of a dominant coweight is the Whittaker crystal of one translation, up to a
complex that is one-dimensional.

See more: the paper of Frenkel, Gaitsgory and Vilonen on Whittaker patterns.

## Main results

* `SatakeTheory.MainEquivalence.zeroColours_convolution`: the support.
* `SatakeTheory.MainEquivalence.nonempty_convolution_iso`: the formula.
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
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [IsAlgClosed k] [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : Pinning k H X}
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
/-- **Left convolutions live on one orbit**: the convolution of the Whittaker crystal of `1` for the
inverse character with the object of weight `κ` vanishes off the orbit of `t^κ`. -/
theorem zeroColours_convolution {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he₀ : IsExponentialCrystal e₀) {e' : sheafColours (affineLine k).deRham}
    (he' : IsCharacterSheaf e') (hee' : Nonempty ((toSheafColours _).obj (hoObj e₀) ⊗ e' ≅ 𝟙_ _))
    {W' : sheafColours (framedChains k H 1).deRham} (hW' : IsWhittakerCrystal D b b.height e' 0 W')
    {κ : X →+ ℤ} (hκ : P.IsDominant κ) {V : ρ.SatakeCategory P.toBorelTorus}
    (hV : ρ.IsIntersectionCohomologySystem P.toBorelTorus κ V)
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : IsConvolution L V 0 Φ) :
    zeroColours (Kashiwara.avoiding _
      {Q | ∃ z, Nonempty ((orbitPoint D b b.height κ).obj z ⟶ Q)}) (Φ.obj W') := by
  have := hH.1
  obtain ⟨W, hW⟩ := exists_isWhittakerCrystal hH R hroot hev htor hlpos
    ((toSheafColours _).obj (hoObj e₀)) 0
  exact ((hW'.isEquivariantCrystal R hroot hev htor hlpos he' hH).isConvolution hH hΦ).zeroColours
    hH R hroot hev htor hlpos he' (κ := κ) fun ν hν hne =>
      (isZero_loopValue_of_ne hH hE hloc hpull hE₀ hρ hLE R hroot hev htor hpos hlpos hbrd hLM hA hd
        S hS he₀ he' hee' hW hW' hκ ((BorelTorus.isDominant_iff hev hpos).2 hν) hne).1 V hV Φ hΦ

include hH hE hloc hpull hE₀ hρ hLE hroot hev htor hpos hlpos hLM hA hd hS hbrd in
/-- **The local theorem**: the convolution of the Whittaker crystal of `1` with the object of the
Satake category whose orbit is that of `t^(-κ)` is the Whittaker crystal of `t^κ`, up to a complex
that is one-dimensional and in degree `⟨2ρ, κ⟩`. -/
theorem nonempty_convolution_iso {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌}
    (he₀ : IsExponentialCrystal e₀)
    {W Wκ : sheafColours (framedChains k H 1).deRham} {κ κ' : X →+ ℤ}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e₀)) 0 W)
    (hκ : P.IsDominant κ)
    (hWκ : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e₀)) κ Wκ)
    {V : ρ.SatakeCategory P.toBorelTorus} (hκd : P.IsDominant κ')
    (hV : ρ.IsIntersectionCohomologySystem P.toBorelTorus κ' V)
    (hκ' : ∃ a c : ArcGroup k H k, D.tpow (ofAdd (-κ)) =
      ArcGroup.toLoopGroup k H k a * D.tpow (ofAdd κ') * ArcGroup.toLoopGroup k H k c)
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : IsConvolution L V 1 Φ) :
    ∃ N, IsUnitIn (κ P.twoRho) N ∧
      Nonempty (Φ.obj W ≅ Wκ ⊗ (colourPullback (deRhamMap (toFinal _))).obj N) := by
  have := hH.1
  have he := isCharacterSheaf he₀
  obtain ⟨e', he', hee'⟩ := he.exists_inverse
  obtain ⟨W', hW'⟩ := exists_isWhittakerCrystal hH R hroot hev htor hlpos e' 0
  have hB := (hW.isEquivariantCrystal R hroot hev htor hlpos he hH).isConvolution hH hΦ
  have hB₀ := hB.zeroColours hH R hroot hev htor hlpos he (κ := κ) fun ν hν hne =>
    (isZero_loopValue_of_ne hH hE hloc hpull hE₀ hρ hLE R hroot hev htor hpos hlpos hbrd hLM hA hd
      S hS he₀ he' hee' hW hW' hκ ((BorelTorus.isDominant_iff hev hpos).2 hν) hne).2 κ' V hκd hV
        hκ' Φ hΦ
  obtain ⟨j⟩ := hB.nonempty_orbitPoint_iso he hlpos κ
  obtain ⟨j'⟩ := hWκ.nonempty_iso
  let N := loopValue (Φ.obj W) (D.tpow (ofAdd κ))
  refine ⟨N, isUnitIn_loopValue hE hLE hH R hroot hev htor hpos hlpos hκ hV (by simpa using hκ')
    hloc hpull hE₀ hρ he hW hΦ, ?_⟩
  let p := colourPullback (deRhamMap (orbitPoint D b b.height κ))
  have w : deRhamMap (orbitPoint D b b.height κ) ≫ deRhamMap (framedChains k H 1).toFinal =
      𝟙 _ ≫ deRhamMap (toFinal _) := (deRhamMap_comp_eq _ _).trans (Category.id_comp _).symm
  obtain ⟨q, -, -⟩ := exists_colourPullback_square w
  let q' : p.obj ((colourPullback (deRhamMap (framedChains k H 1).toFinal)).obj N) ≅
      (colourPullback (deRhamMap (toFinal _))).obj N :=
    q.app N ≪≫ eqToIso (colourPullback_id_obj _)
  exact (isEquivalenceOnto_orbitPoint_base hH R hroot hev htor hlpos κ).nonempty_iso hB₀
    (zeroColours_tensor_left mem_avoiding_of_hom hWκ.zeroColours
      ((colourPullback (deRhamMap (toFinal _))).obj N))
        (j ≪≫ (j'.symm ⊗ᵢ q'.symm) ≪≫ Functor.Monoidal.μIso p _ _)

end SatakeTheory.MainEquivalence

end
