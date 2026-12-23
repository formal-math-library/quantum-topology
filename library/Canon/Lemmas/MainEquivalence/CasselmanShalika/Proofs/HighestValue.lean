import Canon.Lemmas.MainEquivalence.CasselmanShalika.ExtremalTranslations
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.GroundValues
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OriginCrystals
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeSupport
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ValueDegrees
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.WhittakerValues
import Canon.Lemmas.MainEquivalence.Exchange.InverseFamilies

/-!
# Convolutions of the Whittaker crystal at the highest translation

The convolution of the Whittaker crystal of `1` with the intersection cohomology object of a
dominant weight `κ` is, at `t ^ κ`, the unit in the degree of the dimension of the orbit: the kernel
at `t ^ κ` is zero on the orbit of `1` without its origin.

## Main results

* `SatakeTheory.MainEquivalence.zeroColours_pullback_orbitPoint`: the kernel.
* `SatakeTheory.MainEquivalence.isUnitIn_loopValue`: the value.
-/

noncomputable section

universe w u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSatake LanglandsSpectral HopfAlgebra SatakeTheory.OneLabel
open ClassicalLanglands (pushforwardDModule)
open DerivedCategory (singleFunctor)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh schemeDeRham structureSheaf underlyingPullback)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor (unitObject)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

attribute [local instance low] CategoryTheory.instHasWeakSheafifyOfHasSheafify
attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory
  zariskiTopologyPoints

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}

/-- Intersection cohomology depends on the orbit only. -/
theorem isIntersectionCohomologySystem_of_mem_arcOrbit {m m' : X →+ ℤ} {V : ρ.SatakeCategory P}
    (hV : ρ.IsIntersectionCohomologySystem P m V) (h : P.grassmannianPoint m ∈ P.arcOrbit m') :
    ρ.IsIntersectionCohomologySystem P m' V := by
  obtain ⟨N, hN⟩ := hV
  obtain ⟨N', hN'⟩ := exists_hasLevel ρ (P.loopPoint m')
  refine ⟨max N N', fun n hn =>
    ⟨hasLevel_iff_isBounded.1 (hN' n ((le_max_right _ _).trans hn)), ?_⟩⟩
  have h' := (hN n ((le_max_left _ _).trans hn)).2
  have e : ρ.schubertCell P n m = ρ.schubertCell P n m' := by
    rw [MatrixRealisation.schubertCell, MatrixRealisation.schubertCell,
      MatrixRealisation.schubertVariety, MatrixRealisation.schubertVariety,
      MatrixRealisation.schubertPoints, MatrixRealisation.schubertPoints, arcOrbit_eq_of_mem P h]
  exact e ▸ h'

variable
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {κ κ' : X →+ ℤ} {V : ρ.SatakeCategory P} (hκ : P.IsDominant κ)
  (hV : ρ.IsIntersectionCohomologySystem P κ' V) {i : Fin 2}
  (hκ' : ∃ a c : ArcGroup k H k, D.tpow (ofAdd (![1, -1] i • κ)) =
    ArcGroup.toLoopGroup k H k a * D.tpow (ofAdd κ') * ArcGroup.toLoopGroup k H k c)

include hE hLE hH hroot hev htor hpos hlpos hκ hV hκ'

/-- **The kernel at the highest translation** vanishes on the orbit of `1` without its origin. -/
theorem zeroColours_pullback_orbitPoint :
    zeroColours {z : (orbitSpace D b b.height (0 : X →+ ℤ)).obj |
        Set.range (PrimeSpectrum.comap z.2.hom.toRingHom) ⊆ {originPoint k _}ᶜ}
      ((colourPullback (deRhamMap (orbitPoint D b b.height 0))).obj
        ((colourPullback (deRhamMap (groundPair (D.tpow (ofAdd κ)) i))).obj
          (satakeKernel L V))) := by
  have := hH.1
  have hm := BorelTorus.mem_arcOrbit_of_tpow_eq hev htor hκ'
  refine zeroColours_pullback_groundPair hE hLE hV hH _ _ i ?_ fun f hf hf' => hf ?_
  · refine isOpen_compl_iff.2 ((PrimeSpectrum.isClosed_singleton_iff_isMaximal _).2 ?_)
    exact Ideal.comap_isMaximal_of_surjective _ fun c => ⟨MvPolynomial.C c, by simp⟩
  · rw [D.constantLoop_tpow_zero, mul_one, ← BorelTorus.loopPoint_eq_tpow hev htor] at hf'
    have hu (a) (ha : a ∈ P.radical) := map_orbitLoop_apply_eq_zero hH htor hpos f ha
    rw [eq_aeval_zero_of_map_orbitLoop_mem hH htor R hroot hev hlpos ρ (f := f) ?_]
    · rfl
    fin_cases i
    · exact BorelTorus.mem_range_of_inv_mul_mem_closure hH hκ hu (by simpa using hm) hf'
    · exact BorelTorus.mem_range_of_neg_mul_mem_closure hH hκ hu (by simpa using hm) hf'

variable (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (underlyingPullback ((schemeDeRham k).map f.hom))).toFunctor))
  (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    Nonempty ((E Y).obj ((singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      SSet.hoObj (structureSheaf (schemePrestack Y.obj).deRham)))
  (hρ : IsSelfDual ρ) {e : sheafColours (affineLine k).deRham} (he : IsCharacterSheaf e)
  {W : sheafColours (framedChains k H 1).deRham} (hW : IsWhittakerCrystal D b b.height e 0 W)
  {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
  (hΦ : IsConvolution L V i Φ)

include hloc hpull hE₀ hρ he hW hΦ

/-- **The convolution of the Whittaker crystal of `1` at the highest translation** is the unit in
the degree of the dimension of the orbit. -/
theorem isUnitIn_loopValue :
    IsUnitIn (κ P.twoRho) (loopValue (Φ.obj W) (D.tpow (ofAdd κ))) := by
  have := hH.1
  have hm := BorelTorus.mem_arcOrbit_of_tpow_eq hev htor hκ'
  obtain ⟨κ₀, hκ₀, hκκ₀, h₀⟩ : ∃ κ₀ : X →+ ℤ, P.IsDominant κ₀ ∧ κ₀ P.twoRho = κ P.twoRho ∧
      P.grassmannianPoint (![1, -1] i • κ) ∈ P.arcOrbit κ₀ := by
    fin_cases i
    · exact ⟨κ, hκ, rfl, by simpa using P.grassmannianPoint_mem_arcOrbit κ⟩
    · obtain ⟨m, x, y, hm, h, e⟩ := exists_loopPoint_neg_eq_mul hH P hκ
      have h' : P.grassmannianPoint (-κ) ∈ P.arcOrbit m :=
        ⟨x, loopQuotientPoint_ground_eq_iff.2 ⟨y, by rw [e]; group⟩⟩
      exact ⟨m, hm, h, by simpa using h'⟩
  have hV₀ := isIntersectionCohomologySystem_of_mem_arcOrbit hV (m' := κ₀) (by
    rw [← arcOrbit_eq_of_mem P h₀, arcOrbit_eq_of_mem P hm]
    exact P.grassmannianPoint_mem_arcOrbit κ')
  obtain ⟨Ψ, ⟨η, hη⟩, hΨ⟩ := HasKernel.exists_loopValue_iso hH hΦ (D.tpow (ofAdd κ))
  obtain ⟨j⟩ := hΨ W
  let K := (colourPullback (deRhamMap (groundPair (D.tpow (ofAdd κ)) i))).obj (satakeKernel L V)
  have hM := zeroColours_avoiding_ofGround (W := (colourPullback (𝟙 _)).obj W) hH R hroot hev htor
    hlpos (ν := 0) (by
      rw [colourPullback_id_obj]
      exact hW.zeroColours)
    (zeroColours_pullback_orbitPoint hE hLE hH R hroot hev htor hpos hlpos hκ hV hκ')
  obtain ⟨j'⟩ := nonempty_iso_loopValue ρ hM (hη W)
  obtain ⟨a⟩ := hW.nonempty_loopValue_iso he
  obtain ⟨c⟩ := nonempty_loopValue_pullback_groundPair_iso L (V := V) (D.tpow (ofAdd κ)) i
  obtain ⟨d⟩ := nonempty_groundPairAt_unitObject_iso hH hE hloc hpull hE₀ hρ hLE hκ₀ hV₀
    (g := D.tpow (ofAdd κ)) (i := i) (by
      have e : ![D.tpow (ofAdd κ), (D.tpow (ofAdd κ))⁻¹] i = P.loopPoint (![1, -1] i • κ) := by
        rw [BorelTorus.loopPoint_eq_tpow hev htor]
        fin_cases i
        · simp
        · simp
      exact e ▸ h₀)
  obtain ⟨u⟩ := InfinityCat.Operators.nonempty_objColour_iso_unit
    (C := sheafTensor (ClassicalPrestack.base k).deRham)
    ((Prestack.isUnitVertex_structureSheaf _).isUnitObject (sheafTensor _).isSymmetricMonoidal)
  refine ⟨(unitObject (ClassicalPrestack.base k).deRham)⟦-(κ₀ P.twoRho)⟧, ⟨?_⟩,
    ⟨(toSheafColours _).mapIso ((shiftFunctorCompIsoId (StableHomotopy _) (-(κ₀ P.twoRho))
      (κ P.twoRho) (by rw [hκκ₀, neg_add_cancel])).app _) ≪≫ u⟩⟩
  let p := colourPullback (deRhamMap (LoopFamily.ofGround (D.tpow (ofAdd (0 : X →+ ℤ)))).point)
  have e : D.tpow (ofAdd (0 : X →+ ℤ)) = 1 := by rw [ofAdd_zero, map_one]
  exact (toSheafColours _).mapIso d.symm ≪≫ c.symm ≪≫
    eqToIso (congrArg (loopValue K) e.symm) ≪≫ (λ_ _).symm ≪≫
      ((a.symm ≪≫ p.mapIso (eqToIso (colourPullback_id_obj W).symm)) ⊗ᵢ Iso.refl _) ≪≫
        Functor.Monoidal.μIso p _ _ ≪≫ j'.symm ≪≫ j.symm

end SatakeTheory.MainEquivalence

end
