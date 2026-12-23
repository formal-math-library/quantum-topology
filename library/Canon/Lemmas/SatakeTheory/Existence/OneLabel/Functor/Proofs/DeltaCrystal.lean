import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.PushforwardStructure
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedRestrictionParts
import Canon.Lemmas.LanglandsStatement.AmbientLevelZero
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.UnitCrystal
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.LatticeModules

/-!
# The crystal of the delta module

The delta module at the base point is the direct image of the functions on the lattice ambient of
level zero, which is a point.  So its crystal on pairs of loops vanishes off the arcs and is the
structure sheaf there.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.1.

## Main results

* `SatakeTheory.OneLabel.exists_iso_imageAt_structureModule`: the members of the delta module.
* `SatakeTheory.OneLabel.isUnitCrystal_toCrystals`: its crystal.
-/

noncomputable section

universe u v w x

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry LanglandsTheory
open ClassicalLanglands (pushforwardDModule nonempty_iso_pushforwardDModule_structureModule)
open LanglandsTheory.CrystalPoint (schemePrestack smooth_of_fullSubcategory
  isSeparated_of_fullSubcategory)

namespace SatakeTheory.OneLabel

section Towers

variable {C : ℕ → Type w} [∀ n, Category.{x} (C n)] {F : ∀ n, C n ⥤ C (n + 1)}

/-- Objects of the lowest level with isomorphic images are isomorphic. -/
theorem nonempty_iso_of_imageAt [∀ n, (F n).Full] [∀ n, (F n).Faithful] {M N : C 0} {n : ℕ}
    (e : imageAt F M n ≅ imageAt F N n) : Nonempty (M ≅ N) := by
  induction n with
  | zero => exact ⟨e⟩
  | succ n ih => exact ih ((F n).preimageIso e)

/-- The members of a system that is stable from the lowest level on. -/
theorem nonempty_obj_iso_imageAt {R : Type v} [CommRing R] [∀ n, Preadditive (C n)]
    [∀ n, Linear R (C n)] [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {A : StableSystemCat R F}
    (hA : StableSystem.start A = 0) (n : ℕ) :
    Nonempty (StableSystem.obj A n ≅ imageAt F (StableSystem.obj A 0) n) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih => exact ⟨(StableSystem.iso A n (hA.trans_le n.zero_le)).symm ≪≫ (F n).mapIso ih.some⟩

end Towers

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  LanglandsSatake.smooth_rationalPoint

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

omit [CharZero k] in
/-- The base point is a section of the ambients. -/
theorem isIso_loopPoint_left_comp (n : ℕ) :
    IsIso ((ρ.loopPoint (K := k) n 1).left ≫ (ρ.latticeAmbient n k).hom) := by
  rw [Over.w]
  change IsIso (Spec.map (CommRingCat.ofHom (algebraMap k k)))
  rw [Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  infer_instance

/-- The images of the functions on the base point. -/
theorem nonempty_pushforward_loopPoint_iso (n : ℕ) :
    Nonempty ((pushforwardDModule (ρ.loopPoint (K := k) n 1)).obj
      (structureModule (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))) ≅
        imageAt (fun n => pushforwardDModule (ρ.ambientInclusion n k))
          (structureModule (ρ.latticeAmbient 0 k)) n) := by
  induction n with
  | zero =>
    have := ρ.isIso_latticeAmbient_zero_hom k
    have := isIso_loopPoint_left_comp ρ 0
    have : IsIso (ρ.loopPoint (K := k) 0 1).left :=
      IsIso.of_isIso_comp_right _ (ρ.latticeAmbient 0 k).hom
    exact nonempty_iso_pushforwardDModule_structureModule _ (Scheme.Hom.opensRange_of_isIso _)
  | succ n ih =>
    have := isIso_loopPoint_left_comp ρ n
    have : IsClosedImmersion (ρ.loopPoint (K := k) n 1).left :=
      IsClosedImmersion.of_comp _ (ρ.latticeAmbient n k).hom
    have := ρ.isClosedImmersion_ambientInclusion n k
    obtain ⟨c⟩ := LanglandsSatake.nonempty_pushforwardDModule_comp_iso (ρ.loopPoint (K := k) n 1)
      (ρ.ambientInclusion n k)
    rw [ρ.loopPoint_ambientInclusion n (LanglandsSatake.isBounded_one ρ n)] at c
    exact ⟨(c.app _).symm ≪≫ (pushforwardDModule (ρ.ambientInclusion n k)).mapIso ih.some⟩

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}

/-- **The delta module comes from the functions on the ambient of level zero.** -/
theorem exists_iso_imageAt_structureModule (hG : IsReductive k H) {A : ρ.SatakeCategory P}
    (hA : LanglandsSatake.IsDeltaAtBasePoint ρ P A) :
    ∃ M, ρ.IsSatakeModule P 0 M ∧ Nonempty (M ≅ structureModule (ρ.latticeAmbient 0 k)) ∧
      ∃ n, LevelFunctors.start (R := k) (P := ρ.IsSatakeModule P) A ≤ n ∧
        Nonempty (StableSystem.obj A.obj n ≅
          imageAt (fun n => pushforwardDModule (ρ.ambientInclusion n k)) M n) := by
  have (n : ℕ) := ρ.isClosedImmersion_ambientInclusion n k
  have (n : ℕ) := LanglandsSatake.full_pushforwardDModule (ρ.ambientInclusion n k)
  have (n : ℕ) := LanglandsSatake.faithful_pushforwardDModule (ρ.ambientInclusion n k)
  obtain ⟨B, hB, hB₀, m, hm⟩ := LanglandsSatake.exists_delta_satakeLevel_zero ρ P hG
  obtain ⟨l, hl⟩ := hA
  refine ⟨StableSystem.obj B.obj 0, ((LanglandsSatake.hasSatakeLevel_satakeLevel ρ P B).2 0
    hB.le).1, ?_, ?_⟩
  · exact nonempty_iso_of_imageAt (n := m) ((nonempty_obj_iso_imageAt hB₀ m).some.symm ≪≫
      (hm m le_rfl).some ≪≫ (nonempty_pushforward_loopPoint_iso ρ m).some)
  · let n := max (max l m) (LevelFunctors.start (R := k) (P := ρ.IsSatakeModule P) A)
    exact ⟨n, le_max_right _ _, ⟨(hl n ((le_max_left _ _).trans (le_max_left _ _))).some ≪≫
      (hm n ((le_max_right _ _).trans (le_max_left _ _))).some.symm ≪≫
        (nonempty_obj_iso_imageAt hB₀ n).some⟩⟩

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {ρ} [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory,
    HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}

variable (hE₀ : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, Nonempty ((E Y).obj
    ((DerivedCategory.singleFunctor _ 0).obj (DModule.structureSheaf Y.obj)) ≅
      SSet.hoObj (Prestack.structureSheaf (schemePrestack Y.obj).deRham)))

include hE₀

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- The crystal of the functions on the ambient of level zero. -/
theorem nonempty_levelCrystal_zero_iso {M} (hM : ρ.IsSatakeModule P 0 M)
    (e : M ≅ structureModule (ρ.latticeAmbient 0 k)) :
    Nonempty ((levelCrystal ρ P E 0).obj ⟨M, hM⟩ ≅
      SSet.hoObj (Prestack.structureSheaf (windowPoints ρ 0).deRham)) := by
  obtain ⟨f⟩ := hE₀ (ambientSmooth ρ 0)
  have h₀ : (levelDegree ρ 0 : ℤ) = 0 := by simp [levelDegree]
  rw [levelCrystal_eq, h₀]
  let e₀ : (ObjectProperty.ιOfLE (isSatakeModule_le ρ P 0)).obj ⟨M, hM⟩ ≅
      DModule.structureSheaf (ambientSmooth ρ 0).obj := ObjectProperty.isoMk _ e
  exact ⟨(DerivedCategory.singleFunctor (DModule (ambientSmooth ρ 0).obj) 0 ⋙
    E (ambientSmooth ρ 0)).mapIso e₀ ≪≫ f⟩

/-- **The crystal of the delta module** vanishes off the arcs and is the structure sheaf there. -/
theorem isUnitCrystal_toCrystals (hG : IsReductive k H)
    {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
    (L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
      (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP)
    (hL : L.crystal = levelCrystal ρ P E) {A : ρ.SatakeCategory P}
    (hA : LanglandsSatake.IsDeltaAtBasePoint ρ P A) {I : Type} (i j : I) :
    IsUnitCrystal ρ i j ((L.toCrystals (BasedFunctor.id
      (loopPrestack k H I).toBasedCategory) i j k).obj A) := by
  obtain ⟨M, hM, ⟨e⟩, n, h, ⟨e'⟩⟩ := exists_iso_imageAt_structureModule ρ hG hA
  exact L.isUnitCrystal i j hM h e' (hL ▸ nonempty_levelCrystal_zero_iso hE₀ hM e)

end SatakeTheory.OneLabel
