import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ConvolutionPairing
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.IrrelevantOrbits
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitPairing
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.Triangularity
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerEquivariance

/-!
# The pairing of convolutions of Whittaker crystals

The convolutions of two Whittaker crystals of `1`, for opposite characters, with objects `M` and `V`
of the Satake category pair as the convolution of the first one with `V ⊗ M` does with the second
one.  So the cohomology of this pairing is built from the products of the values of the two
convolutions.

## Main results

* `SatakeTheory.MainEquivalence.exists_isWhittakerCrystal`: Whittaker crystals exist.
* `SatakeTheory.MainEquivalence.isFilteredBy_pairing`: the cohomology of the pairing.
-/

noncomputable section

universe w u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel LanglandsStatement LanglandsSatake
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap toFinal base)
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open ClassicalLanglands (pushforwardDModule)
open Multiplicative (ofAdd)
open scoped Pointwise

namespace SatakeTheory.MainEquivalence

attribute [local instance high] ClassicalLanglands.containsZero_isQuasicoherentDModule
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [IsAlgClosed k] [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH hroot hev htor hlpos

/-- **Whittaker crystals exist.** -/
theorem exists_isWhittakerCrystal (e : sheafColours (affineLine k).deRham) (ν : X →+ ℤ) :
    ∃ W, IsWhittakerCrystal D b b.height e ν W := by
  obtain ⟨W, hW, hW'⟩ :=
    (isEquivalenceOnto_orbitPoint_base hH R hroot hev htor hlpos ν).exists_iso (b := (colourPullback
      (deRhamMap (functionMap (D.orbitCharacter b b.height ν k)))).obj e) trivial
  exact ⟨W, hW', hW⟩

variable [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hbrd : P.HasBasedRootDatum D.P b)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e e' : sheafColours (affineLine k).deRham} (he : IsCharacterSheaf e) (he' : IsCharacterSheaf e')
  (hee' : Nonempty (e ⊗ e' ≅ 𝟙_ _)) {W W' : sheafColours (framedChains k H 1).deRham}
  (hW : IsWhittakerCrystal D b b.height e 0 W) (hW' : IsWhittakerCrystal D b b.height e' 0 W')
  [MonoidalCategory (ρ.SatakeCategory P)] {V M : ρ.SatakeCategory P}
  (hVM : HasUniversalProduct L V M)
  {Φ Φ' Ψ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
  (hΦ : IsConvolution L M 1 Φ) (hΦ' : IsConvolution L V 0 Φ') (hΨ : IsConvolution L (V ⊗ M) 1 Ψ)
  {F : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (base k).deRham}
  (hF : HasKernel (𝟙 _) (deRhamMap (toFinal _)) W' F)

include hE hLE hpos hbrd he he' hee' hW hW' hVM hΦ hΦ' hΨ hF

/-- **The pairing of convolutions** is built from the products of their values. -/
theorem isFilteredBy_pairing {μ μ' : X →+ ℤ} (hμ : P.IsDominant μ)
    (hM : ρ.IsIntersectionCohomologySystem P μ' M)
    (hμ' : ∃ a c : ArcGroup k H k, D.tpow (ofAdd (-μ)) =
      ArcGroup.toLoopGroup k H k a * D.tpow (ofAdd μ') * ArcGroup.toLoopGroup k H k c) :
    IsFilteredBy {n | n - 2 * Nat.card (D.OrbitIndex b b.height (0 : X →+ ℤ)) ∈
      pointDegrees (F.obj (Ψ.obj W))} fun ν : {κ // P.IsDominant κ} =>
        orbitDegrees P D (Φ.obj W) ν.1 + orbitDegrees P D (Φ'.obj W') ν.1 := by
  have := hH.1
  have hWM := (hW.isEquivariantCrystal R hroot hev htor hlpos he hH).isConvolution hH hΦ
  have hfin : {ν | (orbitDegrees P D (Φ.obj W) ν).Nonempty}.Finite := by
    refine (b.finite_saturation μ).subset fun ν hν => b.mem_saturation_of_isDominant ?_
      ((BorelTorus.dominanceLE_iff hev hbrd hpos).1 (dominanceLE_of_nonempty hE hLE hH R hroot hev
        htor hpos hlpos hW hμ hM hΦ (by simpa using hμ') hν))
    by_contra h
    obtain ⟨n, hn⟩ := hν
    simp [orbitDegrees, pointDegrees_eq_empty_iff.2 (hWM.isZero_loopValue he h)] at hn
  obtain ⟨F', hF'⟩ := exists_hasKernel (𝟙 (framedChains k H 1).deRham)
    (isUniversallyLeftAdjointable_toFinal hH) (Φ'.obj W')
  obtain ⟨i⟩ := nonempty_pairing_iso hH hE hLE hVM hΦ hΦ' hΨ hF hF'
  let j : F'.obj (Φ.obj W) ≅ F.obj (Ψ.obj W) := i.app W
  rw [← pointDegrees_congr j]
  exact isFilteredBy_orbitDegrees hH R hroot hev htor hpos hlpos he he' hWM
    ((hW'.isEquivariantCrystal R hroot hev htor hlpos he' hH).isConvolution hH hΦ') hee' hfin hF'

end SatakeTheory.MainEquivalence

end
