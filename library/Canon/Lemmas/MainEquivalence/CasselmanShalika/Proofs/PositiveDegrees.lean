import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitVanishing
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.TranslationValues
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.TrivialLoopValues

/-!
# Degrees of convolutions of the Whittaker crystal at the trivial loop

The convolution of the Whittaker crystal of `1` with intersection cohomology of non-zero weight has
at `1` cohomology in positive degrees only.

## Main results

* `SatakeTheory.MainEquivalence.one_le_of_mem_orbitDegrees`: this statement.
-/

universe w u

noncomputable section

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsSpectral HopfAlgebra
  SatakeTheory.OneLabel LanglandsStatement
open ClassicalLanglands (pushforwardDModule)
open DerivedCategory (homologyFunctor singleFunctor)
open DerivedGeometry.ClassicalPrestack (affineLine base)
open DerivedGeometry.Prestack (QCoh structureSheaf)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open Multiplicative (ofAdd)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

attribute [local instance high] ClassicalLanglands.containsZero_isQuasicoherentDModule
attribute [local instance] smooth_base smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)}
  [D.P.IsReduced] (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hH hE hLE hroot hev htor hpos hlpos in
/-- **Convolutions of the Whittaker crystal of `1`** with intersection cohomology of non-zero weight
have positive degrees at `1`. -/
theorem one_le_of_mem_orbitDegrees
    (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
      Nonempty ((E Y).obj ((singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
        hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e)) 0 W)
    {κ : X →+ ℤ} (hκ : P.IsDominant κ) {V : ρ.SatakeCategory P}
    (hV : ρ.IsIntersectionCohomologySystem P κ V) (hκ₀ : κ ≠ 0)
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : IsConvolution L V 1 Φ) {n : ℤ} (hn : n ∈ orbitDegrees P D (Φ.obj W) 0) : 1 ≤ n := by
  obtain ⟨M, ⟨i⟩, ⟨j⟩⟩ := exists_loopValue_one_iso hH R hroot hev htor hlpos he
    (fun _ _ _ h => (b.height_add h).ge) hW hΦ
  have h : n + (0 : X →+ ℤ) P.twoRho ∈
    pointDegrees (loopValue (Φ.obj W) (D.tpow (ofAdd (0 : X →+ ℤ)))) := hn
  rw [ofAdd_zero, map_one, AddMonoidHom.zero_apply, add_zero] at h
  replace h := ((pointDegrees_congr i.symm).trans (pointDegrees_obj M)) ▸ h
  by_contra! hn
  obtain ⟨l⟩ := CoarseFunctor.Joint.nonempty_chartModule_shift_iso (X := base k)
    (CommAlgCat.of k k) M n
  let H₀ := homologyFunctor (ModuleCat.{u} (differentialOperators k k)) 0
  refine h (IsZero.of_iso (isZero_homology_orbitLoop _ hH D R hroot hev htor hpos hlpos
    (fun μ hμ i hi => isZero_homology_loopPoint hE hLE hH V hμ hi)
    (isZero_homology_one hE hLE hH hE₀ hκ hV hκ₀) ?_) (l ≪≫ (H₀.shift n).mapIso j ≪≫
      (H₀.shiftIso _ n _ rfl).app _))
  lia

end SatakeTheory.MainEquivalence
