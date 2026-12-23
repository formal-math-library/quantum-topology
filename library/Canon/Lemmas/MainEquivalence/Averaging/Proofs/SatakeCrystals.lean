import Canon.Lemmas.LanglandsSatake.Level.Spreading
import Canon.Lemmas.MainEquivalence.RaisedValues.Proofs.GrassmannianCrystals
import Canon.Lemmas.MainEquivalence.TStructure.Proofs.CoverTriangles
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.FramedValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.SupportCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.UnitValue

/-!
# Satake modules as crystals on the affine Grassmannian

Every Satake module is a member of an object of the Satake category.  The crystal of this object on
the affine Grassmannian is that of the module on the lattices of the level, and vanishes elsewhere.

## Main results

* `SatakeTheory.OneLabel.LevelFunctors.nonempty_onSystems_iso_member`
* `SatakeTheory.OneLabel.exists_grassmannianCrystal_iso`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory Limits DerivedGeometry LanglandsStatement LanglandsSatake HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (restrictPointsι)

namespace SatakeTheory.OneLabel

/-- **The value at a stable system** is the value at each member from which on the system is stable
with the properties. -/
theorem LevelFunctors.nonempty_onSystems_iso_member {R : Type w} [CommRing R] {C : ℕ → Type u}
    [∀ n, Category.{v} (C n)] [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)]
    {F : ∀ n, C n ⥤ C (n + 1)} [∀ n, (F n).Additive] [∀ n, (F n).Linear R]
    {P : ∀ n, ObjectProperty (C n)} {𝒟 : Type u'} [Category.{v'} 𝒟] (E : LevelFunctors F P 𝒟)
    (A : (eventually R F P).FullSubcategory) {N : ℕ} (hN : StableSystem.start A.obj ≤ N)
    (hP : ∀ n, N ≤ n → P n (StableSystem.obj A.obj n)) :
    Nonempty (E.onSystems.obj A ≅ (E.functor N).obj ⟨_, hP N le_rfl⟩) := by
  have key (n : ℕ) (hn : N ≤ n) :
      Nonempty ((E.functor n).obj ⟨_, hP n hn⟩ ≅ (E.functor N).obj ⟨_, hP N le_rfl⟩) := by
    induction n, hn using Nat.le_induction with
    | base => exact ⟨Iso.refl _⟩
    | succ n hn ih =>
      exact ih.map (E.iso n (M := ⟨_, hP n hn⟩) (M' := ⟨_, hP (n + 1) (hn.trans n.le_succ)⟩)
        (StableSystem.iso A.obj n (hN.trans hn))).symm.trans
  exact (key (max N (start A)) (le_max_left _ _)).map (E.compare A _ (le_max_right _ _)).trans

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}

attribute [local instance] additiveCrystals in
/-- **Satake modules as crystals** on the affine Grassmannian. -/
theorem exists_grassmannianCrystal_iso (hH : IsReductive k H)
    (hL : (grassmannianCrystal L).Additive) {N : ℕ} {M : (ρ.IsSatakeModule P N).FullSubcategory}
    (hM : ZeroOver {x | ClosedSupport.pointRange x ⊆ (latticeLocus ρ N N).compl}
      ((L.crystal N).obj M)) :
    ∃ V : ρ.SatakeCategory P,
      ZeroOver {x | (framedToLoops k H 1).obj x ∈ LanglandsTheory.Kashiwara.avoiding _ {Q | ofLevel
        (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) ρ N 0 1 Q}}
          ((grassmannianCrystal L).obj V) ∧
      Nonempty ((crystalPullback (restrictPointsι (framedChains k H 1) (lineLevel ρ N)
        lineLevel_of_hom)).obj ((grassmannianCrystal L).obj V) ≅
          (crystalPullback (framedLinePoint ρ N).functor).obj ((L.crystal N).obj M)) ∧
      (IsZero V → IsZero ((L.crystal N).obj M)) := by
  obtain ⟨V, ⟨e⟩, h₀, hV⟩ := exists_satakeCategory_of_module ρ hH M.property
  obtain ⟨i⟩ := (L.levelFunctors (BasedFunctor.id (loopPrestack k H (Fin 2)).toBasedCategory) 0
    1).nonempty_onSystems_iso_member V h₀ hV
  have j := L.nonempty_spread_framedLines_iso N
  rw [crystalPullback_comp] at j
  obtain ⟨j⟩ := j
  let f := (crystalPullback (restrictPointsι (framedChains k H 1) (lineLevel ρ N)
    lineLevel_of_hom)).mapIso ((crystalPullback (framedToLoops k H 1)).mapIso i) ≪≫ j.app _ ≪≫
      (crystalPullback _).mapIso ((L.crystal N).mapIso ((ρ.IsSatakeModule P N).isoMk e))
  exact ⟨V, zeroOver_crystalPullback (fun _ hx => hx) ((mem_zeroCrystals_iff.1
    ((L.spread _ 0 1 N).property _)).of_iso i.symm), ⟨f⟩, fun hV₀ =>
      (isLocusCover_framedLinePoint hH P).isZero_of_iso hM ⟨f.symm⟩
        ((grassmannianCrystal L).map_isZero hV₀)⟩

end SatakeTheory.OneLabel

end
