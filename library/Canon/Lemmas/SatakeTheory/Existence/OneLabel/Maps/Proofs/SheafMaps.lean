import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.SatakeSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Maps.Proofs.ChainMaps

/-!
# Maps of half-twisted sheaves of systems

The functor from systems of D-modules on the lattice ambients to half-twisted sheaves over one step
is fully faithful over the identity.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.5.

## Main results

* `SatakeTheory.existsUnique_stepSheaf_map`: maps over the identity of one step.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry InfinityCat LanglandsTheory
open LanglandsTheory.CrystalPoint (smooth_of_fullSubcategory isSeparated_of_fullSubcategory)
open LanglandsTheory.UnitAssociative (steps)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open SatakeTheory.OneLabel

namespace SatakeTheory

/-- Maps over the identity of a functor to a fibre, when a second functor on the fibre is fully
faithful and sees all maps. -/
theorem existsUnique_map_of_isFibreModel {A B C D S T : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [Category* S] [Category* T] {p : T ⥤ S} {s : S}
    {J : C ⥤ T} (hJ : p.IsFibreModel s J) {U : A ⥤ B} {R : B ⥤ C} {V : B ⥤ T} (hV : V = R ⋙ J)
    {G : C ⥤ D} (hG : G.FullyFaithful) {Q : B ⥤ D} (e : R ⋙ G ≅ Q) {W : A ⥤ D} (hW : W = U ⋙ Q)
    {a b : A} (h : Function.Bijective (W.map : (a ⟶ b) → _)) (g : (U ⋙ V).obj a ⟶ (U ⋙ V).obj b)
    (hg : p.IsHomLift (𝟙 s) g) : ∃! f : a ⟶ b, (U ⋙ V).map f = g := by
  subst hV hW
  have hb := bijective_map_of_comp (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft U e)
    (hG.map_bijective _ _) h
  obtain ⟨g, rfl⟩ := hJ.exists_map_eq g hg
  obtain ⟨f, rfl⟩ := hb.2 g
  exact ⟨f, rfl, fun f' h' => hb.1 (hJ.map_injective h')⟩

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : IsReductive k H) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (𝒜 : HalfFormAtlas X) (F : AdjointForm k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  [SSet.InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))]
  {σ : MatrixRealisation k H} (hσ : IsSelfDual σ)
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (CrystalPoint.schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((Prestack.schemeDeRham k).map f.hom))).toFunctor))
  {hP : ∀ N M, σ.IsSatakeModule P N M →
    σ.IsSatakeModule P (N + 1) ((pushforwardDModule (σ.ambientInclusion N k)).obj M)}
  (L : LatticeCrystals σ hP) (hLE : L.crystal = levelCrystal σ P E)

include hσ hE hloc hpull hLE

/-- **Maps of the half-twisted sheaves of systems** over the identity are those of the systems. -/
theorem existsUnique_stepSheaf_map
    {A B : (eventually k (fun N => pushforwardDModule (σ.ambientInclusion N k))
      (σ.IsSatakeModule P)).FullSubcategory}
    (g : (L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙
      stepSheaf hH 𝒜 F hL).obj A ⟶ (L.toCrystals (BasedFunctor.id
        (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙ stepSheaf hH 𝒜 F hL).obj B)
    (hg : (indexFunctor (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))).IsHomLift (𝟙 (steps 1)) g) :
    ∃! f : A ⟶ B, (L.toCrystals (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k ⋙
      stepSheaf hH 𝒜 F hL).map f = g := by
  have h : ∀ s : Fin 1, s = 0 := fun s => Subsingleton.elim s 0
  let G := StableHomotopy.map (isStableCategory_fibreQCat _ _ (steps 1))
    (Prestack.isStableCategory_qcoh _) (LocalHecke.colourCrystal hL hH (steps 1) (0 : Fin 1))
  have : G.IsEquivalence := StableHomotopy.isEquivalence_map
    (LocalHecke.isEquivalence_colourCrystal hL hH h)
  obtain ⟨e⟩ := nonempty_loopSheaf_colourCrystal_iso hH 𝒜 F hL (Y := steps 1) (r := (0 : Fin 1)) h
    rfl
  exact existsUnique_map_of_isFibreModel (isFibreModel_fibreHo (steps 1))
    (V := stepSheaf hH 𝒜 F hL) rfl (Functor.FullyFaithful.ofFullyFaithful G) e
    (W := systemCrystals hH P 𝒜 F hL L) rfl
    (bijective_map_systemCrystals hH 𝒜 F P hL hσ hE hloc hpull L hLE A B) g hg

end SatakeTheory

end
