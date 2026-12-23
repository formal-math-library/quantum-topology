import Canon.Lemmas.LanglandsTheory.LoopFamilies.CellArc
import Canon.Lemmas.MainEquivalence.CasselmanShalika.PairPoints
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.ChartCohomology
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.SatakeConvolution
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.FurtherNotions.SchubertVariety.OrbitMap
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.FramedValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DeltaObjects
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeValues
import Canon.Lemmas.SatakeTheory.PointWindow.LevelExhaustion

/-!
# Satake crystals at translations

The crystal of an object of the Satake category, as a kernel on pairs of loops, has no cohomology
below `d` at the pairs of the trivial loop and a loop over a smooth domain of dimension `d` with
distinct lattices at distinct rational points.  The orbit of the lattice of `t^μ` has such a family
of dimension `⟨2ρ, μ⟩`, so the value at `t^μ` has no cohomology below this number.  The value of
intersection cohomology of non-zero weight at the trivial loop has none in degree zero either.

## Main results

* `SatakeTheory.MainEquivalence.isZero_homology_unitPair`: families of loops.
* `SatakeTheory.MainEquivalence.isZero_homology_loopPoint`: translations.
* `SatakeTheory.MainEquivalence.isZero_homology_one`: the trivial loop.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedGeometry LanglandsStatement
  LanglandsSpectral HopfAlgebra SatakeTheory.OneLabel LanglandsTheory
open ClassicalLanglands (pushforwardDModule)
open DerivedCategory (homologyFunctor)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open DerivedGeometry.Prestack (QCoh)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open LaurentSeries (mapCoeffAlgHom)
open SatakeTheory.CoarseFunctor.Joint (chartComplex isZero_homology_derivedPullback_iff
  isZero_homology_of_mem_perverseCoconnective nonempty_chartComplex_iso
  nonempty_hoPull_chartComplex_iso)

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  {A : CommAlgCat.{u} k} {v : LoopGroup k H A} {N : ℕ}

/-- Families of loops with distinct lattices at distinct rational points. -/
theorem hasFiniteRationalFibres_windowPoints (hN : OneLabel.HasLevel ρ N v)
    (hv : ∀ z z' : A →ₐ[k] k, (pointsMap k H (mapCoeffAlgHom z) v)⁻¹ *
      pointsMap k H (mapCoeffAlgHom z') v ∈ (ArcGroup.toLoopGroup k H k).range → z = z') :
    HasFiniteRationalFibres (windowPoints ρ N) ⟨A, loopPointOver hN⟩ := by
  intro b ⟨e⟩
  let a : (windowPoints ρ N).obj := ⟨A, loopPointOver hN⟩
  have h (f : (windowPoints ρ N).p.obj a ⟶ (windowPoints ρ N).p.obj b)
      (hf : ∃ φ : a ⟶ b, (windowPoints ρ N).p.map φ = f) :
      loopPointOver (hN.push (f ≫ e.hom)) = (algSpec (.of k)).map e.hom.op ≫ b.2 := by
    obtain ⟨φ, rfl⟩ := hf
    have h {B C : CommAlgCat.{u} k} (f : A ⟶ B) (e : B ⟶ C) : loopPointOver (hN.push (f ≫ e)) =
        (algSpec (.of k)).map e.op ≫ (algSpec (.of k)).map f.op ≫ loopPointOver hN := by
      rw [← map_loopPointOver, op_comp, Functor.map_comp, Category.assoc]
    exact (h _ e.hom).trans (congrArg (_ ≫ ·) φ.2)
  refine @Finite.of_subsingleton _ ⟨fun f f' => Subtype.ext ?_⟩
  obtain ⟨c, hc⟩ := (loopPointOver_eq_iff _ _).1 ((h f.1 f.2).trans (h f'.1 f'.2).symm)
  rw [DiscChange.loops_ofUnit_one, DiscChange.loops_ofUnit_one] at hc
  exact (cancel_mono e.hom).1 (CommAlgCat.hom_ext (hv _ _ ⟨c, eq_inv_mul_of_mul_eq hc⟩))

end Points

/-- The delta object has no maps to intersection cohomology of non-zero weight. -/
theorem exists_isDelta_subsingleton_hom {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {P : BorelTorus k H X} {V : ρ.SatakeCategory P} {κ : X →+ ℤ} (hκ : P.IsDominant κ)
    (hV : ρ.IsIntersectionCohomologySystem P κ V) (hκ₀ : κ ≠ 0) :
    ∃ A : ρ.SatakeCategory P, LanglandsSatake.IsDeltaAtBasePoint ρ P A ∧ Subsingleton (A ⟶ V) := by
  have h₀ : P.IsDominant 0 := fun _ _ => le_rfl
  obtain ⟨A, hA⟩ := ρ.exists_isIntersectionCohomologySystem hH P h₀
  have := ρ.simple_intersectionCohomologySystem hH P h₀ hA
  have := ρ.simple_intersectionCohomologySystem hH P hκ hV
  have : Algebra.Smooth k H := hH.1
  have : IsDomain H := isDomain_of_connectedSpace k H
  obtain ⟨-, -, -, _, -⟩ := LanglandsSatake.abelian_axioms_satakeCategory ρ P
  refine ⟨A, isDeltaAtBasePoint_of_isIntersectionCohomologySystem hH hA,
    subsingleton_of_forall_eq 0 fun f => ?_⟩
  by_contra hf
  have := isIso_of_hom_simple hf
  exact hκ₀ ((ρ.nonempty_iso_intersectionCohomologySystem_iff hH P h₀ hκ hA hV).1 ⟨asIso f⟩).symm

section Values

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

attribute [local instance] smooth_unitPair

include hE hLE in
/-- **Satake crystals at immersed families**: at a family of loops over a smooth domain of dimension
`d`, with distinct lattices at distinct rational points, there is no cohomology below `d`. -/
theorem isZero_homology_unitPair {A : CommAlgCat.{u} k} [Algebra.Smooth k A] [IsDomain A]
    {d n : ℕ} (hd : ringKrullDim A = d) (c : CoordinateSystem k A (Fin n)) {v : LoopGroup k H A}
    (hv : ∀ z z' : A →ₐ[k] k, (pointsMap k H (mapCoeffAlgHom z) v)⁻¹ *
      pointsMap k H (mapCoeffAlgHom z') v ∈ (ArcGroup.toLoopGroup k H k).range → z = z')
    (V : ρ.SatakeCategory P) {i : ℤ} (hi : i < d) :
    IsZero ((homologyFunctor _ i).obj
      ((chartComplex (unitPair v)).obj ((satakeCrystal L).obj V))) := by
  obtain ⟨N₀, hN₀⟩ := exists_hasLevel ρ v
  let N := max N₀ (LevelFunctors.start V)
  have hN : OneLabel.HasLevel ρ N v := hN₀ N (le_max_left _ _)
  have hs : LevelFunctors.start V ≤ N := le_max_right _ _
  let x : (framedLines ρ N).obj := ⟨(⟨A, fun _ => v⟩ : FramedChain k H 1), hN⟩
  let F := (restrictPointsι (framedChains k H 1) (lineLevel ρ N) lineLevel_of_hom).comp
    (framedToLoops k H 1)
  let q := (framedLinePoint ρ N).functor
  let M := (L.crystal N).obj ⟨_, LevelFunctors.mem hs⟩
  have : Algebra.Smooth k ((framedLines ρ N).p.obj x) := ‹Algebra.Smooth k A›
  have : Algebra.Smooth k ((windowPoints ρ N).p.obj (q.obj x)) := ‹Algebra.Smooth k A›
  have : Algebra.Smooth k ((loopPrestack k H (Fin 2)).p.obj (F.obj x)) := ‹Algebra.Smooth k A›
  obtain ⟨e⟩ := L.nonempty_framedLines_iso (R := k) hs
  obtain ⟨a⟩ := nonempty_hoPull_chartComplex_iso F (x := x) (𝟙 (F.obj x))
    (φ := 𝟙 A) (hφ := IsHomLift.id rfl)
  obtain ⟨b⟩ := nonempty_hoPull_chartComplex_iso q (x := x) (𝟙 (q.obj x))
    (φ := 𝟙 A) (hφ := IsHomLift.id rfl)
  have hs₁ : (𝟙 A : A ⟶ A).hom.toRingHom.Smooth := RingHom.Smooth.id _
  have hf₁ : (𝟙 A : A ⟶ A).hom.toRingHom.FaithfullyFlat :=
    .of_bijective Function.bijective_id
  have : IsDomain ((windowPoints ρ N).p.obj (q.obj x)) := ‹IsDomain A›
  have hp : M.as.as ∈ perverseCoconnective (windowPoints ρ N) := by
    change ((L.crystal N).obj _).as.as ∈ _
    rw [hLE]
    exact levelCrystal_mem_perverseCoconnective ρ P hE N _
  have hM : IsZero ((homologyFunctor _ i).obj ((chartComplex (q.obj x)).obj M)) :=
    isZero_homology_of_mem_perverseCoconnective (q.obj x)
      (hasFiniteRationalFibres_windowPoints hN hv) hd c hp hi
  exact (isZero_homology_derivedPullback_iff hs₁ hf₁ _ i).1
    (((isZero_homology_derivedPullback_iff hs₁ hf₁ _ i).2 hM).of_iso
      ((homologyFunctor _ i).mapIso (a.symm.app _ ≪≫ (chartComplex x).mapIso e ≪≫ b.app M)))

include hE hLE in
/-- **Satake crystals at translations** have no cohomology below the dimension of the orbit. -/
theorem isZero_homology_loopPoint [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (V : ρ.SatakeCategory P) {μ : X →+ ℤ} (hμ : P.IsDominant μ) {i : ℤ} (hi : i < μ P.twoRho) :
    IsZero ((homologyFunctor _ i).obj ((chartComplex
      (unitPair (R := .of k k) (P.loopPoint μ))).obj ((satakeCrystal L).obj V))) := by
  obtain ⟨d, a, hd, ha⟩ := LoopFamilies.exists_cellArc P hH hμ
  let A : CommAlgCat.{u} k := .of k (MvPolynomial (Fin d) k)
  have hA : Algebra.Smooth k (MvPolynomial (Fin d) k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k A := hA
  have : IsDomain A := inferInstanceAs (IsDomain (MvPolynomial (Fin d) k))
  let σ := DiscChange.ofUnit (constantHom k A) 1
  let v : LoopGroup k H A := ArcGroup.toLoopGroup k H A a * σ.loops H (P.loopPoint μ)
  obtain ⟨g, hg⟩ := exists_unitPair_hom σ (u := P.loopPoint μ) (v := v) (a := a) (c := 1)
    (by rw [map_one, mul_one])
  obtain ⟨e⟩ := nonempty_chartComplex_iso g
  have hg' : ((loopPrestack k H (Fin 2)).p.map g).hom.toRingHom =
      algebraMap k (MvPolynomial (Fin d) k) := congrArg (·.hom.toRingHom) hg
  have hs : (algebraMap k (MvPolynomial (Fin d) k)).Smooth := RingHom.smooth_algebraMap.2 hA
  have hf : (algebraMap k (MvPolynomial (Fin d) k)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.2 inferInstance
  refine (isZero_homology_derivedPullback_iff
    ((congrArg RingHom.Smooth hg').mpr hs) ((congrArg RingHom.FaithfullyFlat hg').mpr hf) _ i).1
      (IsZero.of_iso ?_ ((homologyFunctor _ i).mapIso (e.app _)))
  refine isZero_homology_unitPair hE hLE (d := d) ?_ (polynomialCoordinates k d) (fun z z' h => ?_)
    V (hd ▸ hi)
  · exact (MvPolynomial.ringKrullDim_of_isNoetherianRing (R := k)).trans
      (by rw [ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin])
  · have hz (z : A →ₐ[k] k) : pointsMap k H (mapCoeffAlgHom z) v =
        ArcGroup.toLoopGroup k H k (ArcGroup.map k H z a) * loopTranslation P μ k := by
      refine (map_mul _ _ _).trans (congrArg₂ (· * ·) ?_ ?_)
      · exact Points.toAlgHom_injective (congrArg (AlgHom.comp · _)
          (ofPowerSeriesAlgHom_mapAlgHom k (CommAlgCat.ofHom z)))
      · rw [FurtherNotions.SchubertVariety.loopTranslation_self]
        exact (congrArg _ (DiscChange.loops_ofUnit_one _ _)).trans
          ((map_constantLoop k H (CommAlgCat.ofHom z) (P.loopPoint μ)).trans
            (constantLoop_self k H _))
    exact ha z z' (hz z ▸ hz z' ▸ h)

include hE hLE in
/-- **Satake crystals at the trivial loop** have no cohomology in degree zero when the weight is not
zero. -/
theorem isZero_homology_one [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E Y).obj
      ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
        SSet.hoObj (Prestack.structureSheaf (schemePrestack Y.obj).deRham)))
    {V : ρ.SatakeCategory P} {κ : X →+ ℤ} (hκ : P.IsDominant κ)
    (hV : ρ.IsIntersectionCohomologySystem P κ V) (hκ₀ : κ ≠ 0) :
    IsZero ((homologyFunctor _ 0).obj ((chartComplex
      (unitPair (R := .of k k) (1 : LoopGroup k H k))).obj ((satakeCrystal L).obj V))) := by
  obtain ⟨A, hA, _⟩ := exists_isDelta_subsingleton_hom hH hκ hV hκ₀
  let w := unitPair (R := .of k k) (1 : LoopGroup k H k)
  obtain ⟨m, -⟩ := CoarseFunctor.Joint.exists_epi_smoothPoint w
  have h₀ := lineLevel_iff.1 (show lineLevel ρ 0 (⟨.of k k, fun _ => 1⟩ : FramedChain k H 1) from
    hasLevel_one 0)
  have h₁ : ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ 0 0 1 w := h₀
  have hz : ofLevel (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ 0 0 1
      (CoarseFunctor.Joint.smoothPoint w).pt := ofLevel_of_hom m h₁
  have h := (CoarseFunctor.Joint.homologyVanishes_smoothPoint_iff w
    (.ofMvPolynomial (MvPolynomial.isEmptyAlgEquiv k (Fin 0))) _ 0).1
    (homologyVanishes_satakeCrystal_zero L hLE hE hz hH hE₀ hA (B := V))
  rwa [neg_zero] at h

end Values

end SatakeTheory.MainEquivalence

end
