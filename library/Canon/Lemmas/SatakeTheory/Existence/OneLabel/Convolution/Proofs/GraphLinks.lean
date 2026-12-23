import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ComponentProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.CrystalRoofs
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphToLattice
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalProducts

/-!
# Crystals of the Satake category on loops and on graphs

The crystal of an object of the Satake category on loops and that of the lift of its member to
graphs agree on the zigzag that joins loops with their graphs.  Both keep multiplication by scalars.

## Main results

* `SatakeTheory.OneLabel.graphCrystal_map_smul`, `SatakeTheory.OneLabel.satakeCrystal_map_smul`:
  multiplication by scalars.
* `SatakeTheory.OneLabel.exists_graphLink`: the sheaves agree.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.Prestack (schemeDeRham)
open DerivedGeometry.SmoothCrystals (fromKFlat qcQuasiIso)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)
open LanglandsSpectral (sheafColours toSheafColours colourPullback)

namespace SatakeTheory.OneLabel

/-- Multiples of identities under a composite of three functors. -/
theorem comp_map_smul {R A B C D : Type*} [Semiring R] [Category* A] [Category* B] [Category* C]
    [Category* D] [Preadditive A] [Linear R A] [Preadditive B] [Linear R B] [Preadditive C]
    [Linear R C] {F : A ⥤ B} {G : B ⥤ C} {K : C ⥤ D} [G.Additive] [G.Linear R] {c : R} {M : A}
    (h : F.map (c • 𝟙 M) = c • 𝟙 (F.obj M)) {z : ∀ N : D, N ⟶ N}
    (hz : ∀ N, K.map (c • 𝟙 N) = z (K.obj N)) {S : A ⥤ D} (e : S = F ⋙ G ⋙ K) :
    S.map (c • 𝟙 M) = z (S.obj M) := by
  subst e
  rw [Functor.comp_map, h, Functor.comp_map, G.map_smul, G.map_id, hz]
  rfl

/-- Multiples of identities under the restriction of a linear functor to full subcategories. -/
theorem lift_map_smul {R A B : Type*} [Semiring R] [Category* A] [Category* B] [Preadditive A]
    [Linear R A] [Preadditive B] [Linear R B] {P : ObjectProperty A} {Q : ObjectProperty B}
    {F : A ⥤ B} [F.Linear R] {h : ∀ M : P.FullSubcategory, Q (F.obj M.obj)}
    {S : P.FullSubcategory ⥤ Q.FullSubcategory} (e : S = Q.lift (P.ι ⋙ F) h) (c : R)
    (M : P.FullSubcategory) : S.map (c • 𝟙 M) = c • 𝟙 (S.obj M) := by
  subst e
  exact ObjectProperty.hom_ext _ ((F.map_smul c (𝟙 M.obj)).trans
    (congrArg (c • ·) (F.map_id M.obj)))

/-- Functors that agree on a subcategory agree on its objects. -/
theorem nonempty_obj_iso_of_eq {A B C C' D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* C'] [Category* D] {I : A ⥤ B} {F : B ⥤ C} {F' : B ⥤ C'} {G : C ⥤ D} {G' : C' ⥤ D}
    (h : Nonempty (I ⋙ F ⋙ G ≅ I ⋙ F' ⋙ G')) {M : A} {N : B} (e : N = I.obj M) :
    Nonempty (G.obj (F.obj N) ≅ G'.obj (F'.obj N)) := by
  subst e
  exact h.map fun i => i.app M

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}

/-- The crystals of the lifts of Satake modules keep multiplication by scalars. -/
theorem graphCrystal_map_smul
    (hk : ∀ Y K (c : k), (E Y).map (c • 𝟙 K) = sectionScalar ((E Y).obj K) c) {a b : ℕ}
    (M : (ρ.IsSatakeModule P b).FullSubcategory) (c : k) :
    (graphCrystal ρ P E a b).map (c • 𝟙 M) = sectionScalar _ c := by
  have := smooth_graphLattice ρ a b
  have := MatrixRealisation.smooth_latticeAmbient ρ b
  have := linear_graphLift ρ a b
  have h := lift_map_smul (rfl : satakeLift ρ P a b = _) c M
  exact comp_map_smul
    (G := DerivedCategory.singleFunctor (DModule (graphSmooth ρ a b).obj) (graphDegree ρ a b))
    (K := E (graphSmooth ρ a b)) h (z := fun N => sectionScalar N c)
    (fun N => hk (graphSmooth ρ a b) N c) rfl

variable [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hρ : IsSelfDual ρ) (hE : ∀ Y, IsCrystalComparison Y (E Y))
  (hloc : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    (fromKFlat Y.obj ⋙ DerivedCategory.Q).IsLocalization
      ((qcQuasiIso Y.obj).inverseImage (fromKFlat Y.obj)))
  (hpull : ∀ {Y Z : (smoothSeparatedFiniteType k).FullSubcategory} (f : Z ⟶ Y),
    Nonempty (transferKFlat f.hom ⋙ (fromKFlat Z.obj ⋙ DerivedCategory.Q) ⋙ E Z ≅
      ((fromKFlat Y.obj ⋙ DerivedCategory.Q) ⋙ E Y) ⋙
        (SSet.hoFunctor.map (Prestack.underlyingPullback
          ((schemeDeRham k).map f.hom))).toFunctor))
  (hk : ∀ Y K (c : k), (E Y).map (c • 𝟙 K) = sectionScalar ((E Y).obj K) c)
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E)

omit [ConnectedSpace (PrimeSpectrum H)] in
include hk hLE in
/-- The crystals of objects on loops keep multiplication by scalars. -/
theorem satakeCrystal_map_smul (A : ρ.SatakeCategory P) (r : k) :
    (satakeCrystal L).map (r • 𝟙 A) = (crystalScalar _ r).app _ :=
  L.toCrystals_map_smul _ 0 1 (fun n M => hLE ▸ levelCrystal_map_smul ρ P hk n M r) A

include hH hρ hE hloc hpull hk hLE

/-- **The sheaves of an object on loops and on graphs agree** on the zigzag between them. -/
theorem exists_graphLink (A : ρ.SatakeCategory P) {a b : ℕ} (h : a + satakeLevel ρ P A ≤ b)
    (hA : LevelFunctors.start A ≤ b) :
    ∃ Y : (edgeZigzag ρ a b).Link colourPullback ((satakeCrystal L ⋙ toSheafColours _).obj A)
        (satakeValue P E A h),
      ∀ r : k, Nonempty (Y.Map Y ((satakeCrystal L ⋙ toSheafColours _).map (r • 𝟙 A))
        (satakeScalar P E A h r)) := by
  have hab := (Nat.le_add_right _ _).trans h
  obtain ⟨e⟩ : Nonempty ((crystalPullback (ClassicalPrestack.restrictPointsι _ (inGraphLocus ρ a b)
      inGraphLocus_of_hom)).obj ((graphCrystal ρ P E a b).obj (member A hA)) ≅
        (crystalPullback (rangeLattice ρ a b)).obj ((L.crystal b).obj (member A hA))) := by
    rw [hLE]
    exact nonempty_obj_iso_of_eq (nonempty_graphCrystal_iso P hH hρ hab hE hloc hpull)
      (M := ⟨_, windowModules_member hab (Nat.le_sub_of_add_le' h)⟩) rfl
  refine ⟨edgeLink L e, fun r => ?_⟩
  have h' : (graphCrystal ρ P E a b).map (r • 𝟙 (levelMember A h)) = (crystalScalar _ r).app _ :=
    graphCrystal_map_smul hk _ r
  rw [satakeScalar, Functor.comp_map, satakeCrystal_map_smul hk hLE, h']
  exact ⟨edgeLinkScalar L e r⟩

end SatakeTheory.OneLabel

end
