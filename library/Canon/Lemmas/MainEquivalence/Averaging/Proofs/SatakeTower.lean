import Canon.Lemmas.MainEquivalence.Averaging.Proofs.SatakeCrystals
import Canon.Lemmas.MainEquivalence.TStructure.CohomologyTower
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.ExactEquivalence
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.CompactMaps
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SatakeProducts

/-!
# The tower of a bounded complex of Satake modules

The crystal on the affine Grassmannian of a bounded complex whose cohomology consists of Satake
modules is built from shifted crystals of objects of the Satake category, which start with a nonzero
object in the lowest degree.

## Main results

* `SatakeTheory.MainEquivalence.exists_crystalTower`: the crystals of a bounded complex.
* `SatakeTheory.MainEquivalence.exists_satakeTower`: complexes of Satake modules.
-/

noncomputable section

universe w u

open CategoryTheory Limits DerivedGeometry HopfAlgebra LanglandsTheory LanglandsStatement
  Pretriangulated SatakeTheory.OneLabel
open ClassicalLanglands (pushforwardDModule)
open DerivedCategory (homologyFunctor singleFunctor singleFunctors)
open DerivedCategory.TStructure (t)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

section

variable {k : Type u} [Field k] [CharZero k]
  {Y : (smoothSeparatedFiniteType k).FullSubcategory} [HasDerivedCategory.{w} (DModule Y.obj)]
  {E : DerivedCategory (DModule Y.obj) ⥤
    StableHomotopy (isStableCategory_qcoh (schemePrestack Y.obj).deRham)}
  (hE : IsCrystalComparison Y E)

include hE

/-- The comparison with crystals keeps shifts. -/
theorem nonempty_shift_iso_of_isCrystalComparison (K : DerivedCategory (DModule Y.obj)) (n : ℤ) :
    Nonempty ((E.obj K)⟦n⟧ ≅ E.obj (K⟦n⟧)) :=
  StableHomotopy.nonempty_shift_iso (isStableCategory_qcoh _)
    (hE.isShift (K := K) (K' := K⟦n⟧) (Iso.refl _) (F := (E.obj K).as.as) (Iso.refl _)
      (F' := (E.obj (K⟦n⟧)).as.as) (Iso.refl _))

/-- A triangle of complexes that starts with a module gives one of crystals. -/
theorem exists_distTriang_crystal {M : DModule Y.obj} {A B : DerivedCategory (DModule Y.obj)}
    {b c d m : ℤ} (hc : c + b = d) {f : (singleFunctor _ b).obj M ⟶ A} {g : A ⟶ B} {h : B ⟶ _}
    (hf : Triangle.mk f g h ∈ distTriang _) (hm : b - 1 < m) (hB : t.IsGE B m) :
    ∃ (f : (E.obj ((singleFunctor _ d).obj M))⟦c⟧ ⟶ E.obj A) (g : E.obj A ⟶ E.obj B) (h : _),
      Triangle.mk f g h ∈ distTriang _ := by
  have : E.IsEquivalence := hE.isEquivalence
  have h₁ := t.isLE_shift ((singleFunctor _ b).obj M) b 1 (b - 1) (by ring)
  obtain ⟨δ, hδ⟩ := CoarseFunctor.exists_distinguished_map_of_isEquivalence E hf fun f =>
    t.zero_of_isLE_of_isGE f (b - 1) m hm h₁ hB
  obtain ⟨e⟩ := nonempty_shift_iso_of_isCrystalComparison hE ((singleFunctor _ d).obj M) c
  exact exists_distTriang_of_isos
    ((e ≪≫ E.mapIso (((singleFunctors _).shiftIso c b d hc).app M)).symm) (Iso.refl _) (Iso.refl _)
      ⟨_, _, δ, hδ⟩

/-- **The crystals of a bounded complex** are built from the shifted crystals of its cohomology. -/
theorem exists_crystalTower {R : DerivedCategory (DModule Y.obj)} (hb : t.bounded R)
    (h0 : ¬ IsZero R) (d : ℤ) :
    ∃ (T : ℕ → StableHomotopy (isStableCategory_qcoh (schemePrestack Y.obj).deRham)) (n : ℕ)
      (a : ℤ), T 0 = E.obj R ∧ IsZero (T (n + 1)) ∧
        ¬ IsZero (E.obj ((singleFunctor _ d).obj ((homologyFunctor _ a).obj R))) ∧ ∀ i : ℕ,
          ∃ (f : (E.obj ((singleFunctor _ d).obj ((homologyFunctor _ (a + i)).obj R)))⟦d - a - i⟧ ⟶
            T i) (g : T i ⟶ T (i + 1)) (h : _), Triangle.mk f g h ∈ distTriang _ := by
  have : E.IsEquivalence := hE.isEquivalence
  obtain ⟨T, n, a, hT₀, hn, ha, hT⟩ := DerivedCategory.exists_tower hb h0
  refine ⟨fun i => E.obj (T i), n, a, congrArg E.obj hT₀, E.map_isZero hn, fun h => ha
    ((h.of_full_of_faithful_of_isZero _ _).of_full_of_faithful_of_isZero _ _), fun i => ?_⟩
  obtain ⟨-, f, g, h, hf⟩ := hT i
  exact exists_distTriang_crystal hE (by ring) hf (by lia) (hT (i + 1)).1

end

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
  (hLE : L.crystal = levelCrystal ρ P E)

include hH hE hLE in
/-- **The tower of a bounded complex of Satake modules**, as crystals on the affine Grassmannian. -/
theorem exists_satakeTower {N : ℕ} {R : DerivedCategory (DModule (ambientSmooth ρ N).obj)}
    (hb : t.bounded R) (hR : ∀ i, ρ.IsSatakeModule P N ((homologyFunctor _ i).obj R).obj)
    (h0 : ¬ IsZero R) :
    ∃ (V : ℕ → ρ.SatakeCategory P)
      (S : ℕ → StableHomotopy (isStableCategory_qcoh (framedChains k H 1).deRham)) (n : ℕ) (c : ℤ),
      ZeroOver {x | (framedToLoops k H 1).obj x ∈ Kashiwara.avoiding _ {Q | ofLevel
        (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1 Q}} (S 0) ∧
      Nonempty ((crystalPullback (restrictPointsι (framedChains k H 1) (lineLevel ρ N)
        lineLevel_of_hom)).obj (S 0) ≅
          (crystalPullback (framedLinePoint ρ N).functor).obj ((E (ambientSmooth ρ N)).obj R)) ∧
      IsZero (S (n + 1)) ∧ ¬ IsZero (V 0) ∧
      ∀ i : ℕ, ∃ (f : ((grassmannianCrystal L).obj (V i))⟦c - i⟧ ⟶ S i) (g : S i ⟶ S (i + 1))
        (h : _), Triangle.mk f g h ∈ distTriang _ := by
  obtain ⟨T, n, a, hT₀, hn, ha, hT⟩ :=
    exists_crystalTower (hE (ambientSmooth ρ N)) hb h0 (levelDegree ρ N)
  choose V hV e hV₀ using fun i : ℕ => exists_grassmannianCrystal_iso hH
    (additive_grassmannianCrystal (fun Y => (hE Y).isEquivalence) hLE)
      (zeroOver_crystal hE hLE ⟨_, hR (a + i)⟩)
  choose S hS j using fun i => (isLocusCover_lines (ρ := ρ) (N := N)).exists_crystalPullback_iso
    ((crystalPullback (framedLinePoint ρ N).functor).obj (T i))
  have hs (i : ℤ) : satakeModule ⟨((homologyFunctor _ i).obj R).obj, hR i⟩ =
    (homologyFunctor _ i).obj R := rfl
  refine ⟨V, S, n, levelDegree ρ N - a, hS 0, hT₀ ▸ j 0, ?_, fun h => ?_, fun i => ?_⟩
  · exact isLocusCover_lines.isZero_of_iso (Ψ := (framedLinePoint ρ N).functor) (hS _) (j _) hn
  · have h := hV₀ 0 h
    rw [crystal_obj_eq hLE, hs, Int.natCast_zero, Int.add_zero] at h
    exact ha h
  · refine isLocusCover_lines.exists_distTriang (Ψ := (framedLinePoint ρ N).functor)
      (fun f => mem_avoiding_of_hom ((framedToLoops k H 1).map f)) (hV i) (hS i) (hS (i + 1)) (e i)
        (j i) (j (i + 1)) ?_
    rw [crystal_obj_eq hLE, hs]
    exact hT i

end SatakeTheory.MainEquivalence

end
