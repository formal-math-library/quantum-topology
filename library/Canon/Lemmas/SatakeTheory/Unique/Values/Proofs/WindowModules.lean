import Canon.Lemmas.LanglandsSatake.Convolution.LevelSchubert
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.OrbitModules
import Canon.Lemmas.SatakeTheory.Unique.OpenModules.BigFamilies
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.InvariantPoints
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.JetPoints

/-!
# The D-modules of the crystals on the chains

On the window of a level over an affine open of the curve a crystal on the chains with one step is a
complex of D-modules on the product of the open with the lattice ambient.  The chains forget the
trivialisations, so the cohomology of the complex is equivariant for jets and consists of families
of big Satake modules.

## Main results

* `SatakeTheory.OpenWindow.isBigSatakeFamily_homology`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry
  LanglandsTheory
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.SmoothCrystals (qcQuasiIso fromKFlat)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.OneLabel

namespace SatakeTheory.OpenWindow

/-- The points of an affine open of a curve with a lattice and a jet form a smooth separated scheme
of finite type. -/
theorem smoothSeparatedFiniteType_jetFamily {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    [Algebra.Smooth k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {V : X.left.Opens} (hV : IsAffineOpen V) (ρ : MatrixRealisation k H) (N : ℕ) :
    smoothSeparatedFiniteType k (jetFamily V ρ N) :=
  have : Algebra.Smooth k (CommAlgCat.of k (JetAlgebra k H (2 * N))) :=
    JetAlgebra.smooth k H (2 * N)
  smoothSeparatedFiniteType_prod (smoothSeparatedFiniteType_openCurve V hV)
    (smoothSeparatedFiniteType_ambientFamily ρ N _)

/-- Isomorphic pullbacks of two crystals stay isomorphic on further points. -/
private theorem nonempty_iso_comp {k : Type u} [Field k] [CharZero k]
    {A B C S : ClassicalPrestack k} {F : A.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {F' : A.toBasedCategory ⥤ᵇ C.toBasedCategory} {M : HoCrystals B} {M' : HoCrystals C}
    (e : (hoPullback F).obj M ≅ (hoPullback F').obj M')
    (G : S.toBasedCategory ⥤ᵇ A.toBasedCategory) :
    Nonempty ((hoPullback (G.comp F)).obj M ≅ (hoPullback (G.comp F')).obj M') := by
  rw [← hoPullback_comp, ← hoPullback_comp]
  exact ⟨(hoPullback G).mapIso e⟩

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {ρ : MatrixRealisation k H}
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [∀ X : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule X.obj)]
  {E : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule X.obj) ⥤
    HoCrystals (schemePrestack X.obj)}
  (hE : ∀ X, IsCrystalComparison X (E X))
  (hloc : ∀ X : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat X.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso X.obj).inverseImage (fromKFlat X.obj)))
  (hpull : ∀ {X Y : (smoothSeparatedFiniteType k).FullSubcategory} (f : Y ⟶ X),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y ≅
      ((fromKFlat X.obj ⋙ DerivedCategory.Q) ⋙ E X) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))

include hE hloc hpull in
/-- **The D-modules over an open of the curve of a crystal on the chains** are families of big
Satake modules. -/
theorem isBigSatakeFamily_homology (hρ : IsSelfDual ρ) {N : ℕ}
    {K : DerivedCategory (DModule (openAmbientSmooth V ρ N hV).obj)}
    (hK : withCohomology (dModulesOff (openAmbientSmooth V ρ N hV) (openCompl V ρ N)) K)
    {B : HoCrystals (localFibre hL (FactorisationOperation.identity (heckeColour.{u} 0)))}
    (e : (hoPullback (windowChains hV hs hH 𝒜 F P hL hρ N)).obj B ≅
      (hoPullback (openSchemeWindow hV hs hH 𝒜 F P hρ N).toScheme).obj
        ((E (openAmbientSmooth V ρ N hV)).obj K)) (d : ℤ) :
    IsBigSatakeFamily ρ P N (openCurve V) ((DerivedCategory.homologyFunctor
      (DModule (openAmbientSmooth V ρ N hV).obj) d).obj K).obj := by
  have : Algebra.Smooth k H := hH.1
  let Z : (smoothSeparatedFiniteType k).FullSubcategory :=
    ⟨jetFamily V ρ N, smoothSeparatedFiniteType_jetFamily hV ρ N⟩
  let a : Z ⟶ openAmbientSmooth V ρ N hV :=
    ObjectProperty.homMk (prod.map (𝟙 (openCurve V)) (ρ.ambientAction N))
  let p : Z ⟶ openAmbientSmooth V ρ N hV := ObjectProperty.homMk
    (prod.map (𝟙 (openCurve V)) (ρ.ambientProjection N (JetAlgebra k H (2 * N))))
  have : Smooth a.hom.left := LanglandsSatake.prop_prod_map_left @Smooth _ _
    (inferInstanceAs (Smooth (𝟙 _))) (ρ.smooth_ambientAction N)
  have : Smooth p.hom.left := LanglandsSatake.prop_prod_map_left @Smooth _ _
    (inferInstanceAs (Smooth (𝟙 _))) (ρ.smooth_ambientProjection N)
  obtain ⟨S, w, A, A', hff, hw, hA, hA', hAA'⟩ := exists_jetPoints hV hs hH 𝒜 F P hL hρ N
  obtain ⟨i⟩ := nonempty_iso_comp e.symm A
  obtain ⟨j⟩ := nonempty_iso_comp e.symm A'
  rw [hA, hAA'] at i
  rw [hA'] at j
  obtain ⟨T, -, hT⟩ := LanglandsSatake.closure_boundedPoints_eq_biUnion hH P ρ (le_refl N)
  refine ⟨((DerivedCategory.homologyFunctor _ d).obj K).property, ⟨T, fun W hW O hO => ?_⟩,
    isInvariantAlong_of_points hE hloc hpull (a := a) (p := p) (preimage_openCompl hH P X V)
      (fun b c _ => hff b c) hw hK (i ≪≫ j.symm) d⟩
  exact dModulesOff_iff_isZeroOn.1 (hK d) O fun z hz => (mem_openCompl V).2 fun h =>
    Set.disjoint_left.1 hW (hO hz) (hT.subset (closure_mono (Set.image_mono fun _ h => h.1) h))

end SatakeTheory.OpenWindow

end
