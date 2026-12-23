import Canon.Lemmas.MainEquivalence.Exchange.Proofs.LatticeWindow
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.PairMembers

/-!
# Bounds of the crystals of the Satake category

The crystal of an object of the Satake category on chains of two bundles is, on the affine
Grassmannian, that of a D-module in one degree. So its bound there is zero, and it has a lower bound
only if the object is zero.

## Main results

* `SatakeTheory.MainEquivalence.hasFramedBound_pairCrystal`
* `SatakeTheory.MainEquivalence.isZero_of_hasFramedBound`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry LanglandsStatement LanglandsSatake
  HopfAlgebra
open ClassicalLanglands (pushforwardDModule)
open LanglandsTheory.CrystalPoint (isSeparated_of_fullSubcategory schemePrestack
  smooth_of_fullSubcategory)
open SatakeTheory.OneLabel

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_of_fullSubcategory isSeparated_of_fullSubcategory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
  {E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
    SSet.hoFunctor.obj (Prestack.QCoh (schemePrestack Y.obj).deRham : SSet.{u + 1})}
  (hE : ∀ Y, IsCrystalComparison Y (E Y))
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  (hLE : L.crystal = levelCrystal ρ P E) (hρ : IsSelfDual ρ)

include hH hE hLE hρ

/-- **The bound of a crystal of the Satake category** is zero. -/
theorem hasFramedBound_pairCrystal (V : ρ.SatakeCategory P) :
    HasFramedBound 0 ((pairCrystal L).obj V) := by
  obtain ⟨n, hV, hS⟩ : ∃ n, StableSystem.start V.obj ≤ n ∧
      ∀ m, n ≤ m → ρ.IsSatakeModule P m (StableSystem.obj V.obj m) :=
    V.property.elim fun b hb =>
      ⟨max _ b, le_max_left _ _, fun m hm => hb m ((le_max_right _ _).trans hm)⟩
  have hW := isCrystalWindow_framedLines hH hE hρ P n
  obtain ⟨e⟩ := nonempty_pairCrystal_iso hV hS hLE
  refine hW.hasChartBound (zeroOver_crystalPullback (fun _ hx => hx) (zeroOver_pairCrystal hV hS))
    (withCohomology_satakeModule hLE hE _) e ?_
  rw [sub_zero]
  infer_instance

/-- Only the crystal of zero has a lower bound. -/
theorem isZero_of_hasFramedBound {V : ρ.SatakeCategory P}
    (h : HasFramedBound (-1) ((pairCrystal L).obj V)) : IsZero V := by
  obtain ⟨b, hb⟩ := V.property
  have key (n : ℕ) (hn : max (StableSystem.start V.obj) b ≤ n) :
      IsZero (StableSystem.obj V.obj n) := by
    have hS (m : ℕ) (hm : n ≤ m) := hb m ((le_max_right _ _).trans (hn.trans hm))
    have hV := (le_max_left _ _).trans hn
    have hW := isCrystalWindow_framedLines hH hE hρ P n
    obtain ⟨e⟩ := nonempty_pairCrystal_iso hV hS hLE
    have hn := (DerivedCategory.isGE_iff _ _).1 (hW.isGE (hW.le_negated _
      (zeroOver_crystalPullback (fun _ hx => hx) (zeroOver_pairCrystal hV hS)))
      (withCohomology_satakeModule hLE hE _) e h) (levelDegree ρ n) (by lia)
    exact (isQuasicoherentDModule _).ι.map_isZero (hn.of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ (levelDegree ρ n)).symm.app _))
  refine (IsZero.iff_id_eq_zero V).2 (ObjectProperty.hom_ext _ ?_)
  exact (StableSystemCat.germ_hom_eq_zero_iff (R := k) (A := V.obj) (B := V.obj)
    (f := ⟨fun _ => 𝟙 _, 0, fun _ _ _ _ => by simp⟩)).2
      ⟨_, fun n hn => (IsZero.iff_id_eq_zero _).1 (key n hn)⟩

end SatakeTheory.MainEquivalence

end
